//! The request proof: made for every request, it opens `C` and checks one compiled policy.

use ark_bn254::Fr;
use ark_ff::{AdditiveGroup, One, Zero};
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::{
    gr1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError, Variable},
    lc,
};
use zkopa_ir::{Backend, FieldType, Node, Policy, Slot, interpret};
use zkopa_kernel::{REQUEST_FIXED_INPUTS, encode_bytes, request_input_len};

use crate::{
    Error, U64_BITS,
    gadgets::{
        self,
        bits::{bits_hint, decompose, range},
        compare::{le, le_hint},
        member::{member, member_hint},
        merkle::open,
        rem::rem_hint,
        zero::{eq, eq_hint},
    },
    input,
    issuer::commitment_var,
    tree::STATE_DEPTH,
    witness,
};

/// What the prover knows about one lookup: the value at the key, `None` when the key holds
/// none, and the key's siblings in the table's tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub value: Option<u64>,
    pub siblings: [Fr; STATE_DEPTH],
}

impl Opening {
    /// The opening setup builds the circuit with; its values do not matter.
    pub(crate) const BLANK: Self = Self {
        value: None,
        siblings: [Fr::ZERO; STATE_DEPTH],
    };
}

/// Proves that the attributes committed to in `C` satisfy `policy` for the request's `input`.
///
/// The public inputs are the kernel's request inputs (`zkopa_kernel::request_inputs`): `C`,
/// audience, decision path, ts, nonce, root epoch, one root per state table, the presence mask
/// of the `input` fields, then the fields in layout order. The audience, path, ts, nonce and root epoch appear in no
/// constraint; they are public only to bind the proof.
#[derive(Clone, Copy, Debug)]
pub struct RequestCircuit<'a> {
    policy: &'a Policy,
    public: &'a [Fr],
    attributes: &'a [u64],
    blinding: Fr,
    openings: &'a [Opening],
}

/// How many lookup nodes `policy` has, and so how many openings its circuit takes.
pub fn lookups(policy: &Policy) -> usize {
    policy
        .nodes()
        .iter()
        .filter(|node| matches!(node, Node::Lookup(..)))
        .count()
}

impl<'a> RequestCircuit<'a> {
    /// `public` is what `zkopa_kernel::request_inputs` returns for the request; `attributes`
    /// follow the schema and open `C` with `blinding`; `openings` has one entry per lookup
    /// node, in node order.
    pub fn new(
        policy: &'a Policy,
        public: &'a [Fr],
        attributes: &'a [u64],
        blinding: Fr,
        openings: &'a [Opening],
    ) -> Result<Self, Error> {
        if public.len() != request_input_len(policy.tables().len(), policy.inputs().len()) {
            return Err(Error::InputMismatch);
        }
        if openings.len() != lookups(policy) {
            return Err(Error::InputMismatch);
        }
        if attributes.len() != policy.attributes() as usize {
            return Err(Error::Schema {
                expected: policy.attributes() as usize,
                actual: attributes.len(),
            });
        }
        Ok(Self {
            policy,
            public,
            attributes,
            blinding,
            openings,
        })
    }
}

impl ConstraintSynthesizer<Fr> for RequestCircuit<'_> {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        let public = self
            .public
            .iter()
            .map(|&value| input(&cs, value))
            .collect::<Result<Vec<_>, _>>()?;
        let (fixed, rest) = public.split_at(REQUEST_FIXED_INPUTS);
        let (roots, rest) = rest.split_at(self.policy.tables().len());
        let (mask, fields) = rest.split_first().expect("`new` checked the input count");
        // The mask's bits say which fields were supplied. Decomposing it also checks that it
        // has no bit beyond the layout.
        let n = fields.len();
        let present = decompose(mask, n, || Ok(bits_hint(mask.value()?, n)))?;
        let attributes = self
            .attributes
            .iter()
            .map(|&value| witness(&cs, value))
            .collect::<Result<Vec<_>, _>>()?;
        let blinding = witness(&cs, self.blinding)?;
        commitment_var(&attributes, &blinding)?.enforce_equal(&fixed[0])?;

        let mut backend = R1cs {
            cs: cs.clone(),
            fields,
            present: &present,
            roots,
            attributes: &attributes,
            openings: self.openings.iter(),
        };
        match interpret(self.policy, &mut backend)? {
            // `enforce_equal` adds nothing for two constants, so a constant false root needs a
            // constraint no assignment satisfies: 0 · 0 = 1.
            FpVar::Constant(root) if root.is_zero() => {
                cs.enforce_r1cs_constraint(|| lc!(), || lc!(), || Variable::One.into())
            }
            root => root.enforce_equal(&FpVar::one()),
        }
    }
}

/// Builds each node's constraints with the gadgets. A boolean is a field element known to be
/// 0 or 1: the inputs are (the kernel encodes `bool` as 0/1), and every operation keeps it so.
/// That makes `not` free and `and`, `or` and boolean equality one product each.
struct R1cs<'c> {
    cs: ConstraintSystemRef<Fr>,
    /// The `input` fields, below 2^64 or 0/1 because the kernel encodes them so, and 0 when
    /// not supplied.
    fields: &'c [FpVar<Fr>],
    /// Whether each field was supplied, from the presence mask.
    present: &'c [Boolean<Fr>],
    /// The signed root of each state table the policy reads.
    roots: &'c [FpVar<Fr>],
    attributes: &'c [FpVar<Fr>],
    openings: std::slice::Iter<'c, Opening>,
}

impl Backend for R1cs<'_> {
    type Int = FpVar<Fr>;
    type Bool = FpVar<Fr>;
    type Bytes = FpVar<Fr>;
    type Error = SynthesisError;

    fn int(&mut self, value: u64) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(FpVar::Constant(Fr::from(value)))
    }

    fn bool(&mut self, value: bool) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(FpVar::Constant(Fr::from(value)))
    }

    fn bytes(&mut self, value: &[u8]) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(FpVar::Constant(encode_bytes(value)))
    }

    fn input(&mut self, index: u32, ty: FieldType) -> Result<Slot<Self>, SynthesisError> {
        let field = self.fields[index as usize].clone();
        Ok(match ty {
            FieldType::U64 => Slot::Int(field),
            FieldType::Bool => Slot::Bool(field),
            FieldType::Bytes => Slot::Bytes(field),
        })
    }

    fn input_defined(&mut self, index: u32) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(self.present[index as usize].clone().into())
    }

    fn attribute(&mut self, index: u32) -> Result<FpVar<Fr>, SynthesisError> {
        // Nodes are shared, so each attribute is read, and range-checked, at most once.
        let attribute = self.attributes[index as usize].clone();
        range(&attribute, U64_BITS)?;
        Ok(attribute)
    }

    fn add(&mut self, a: &FpVar<Fr>, b: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(a + b)
    }

    fn mul_const(&mut self, a: &FpVar<Fr>, c: u64) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(a * Fr::from(c))
    }

    fn rem(&mut self, a: &FpVar<Fr>, bits: u32, c: u64) -> Result<FpVar<Fr>, SynthesisError> {
        gadgets::rem::rem(a, bits as usize, c, || Ok(rem_hint(a.value()?, c)))
    }

    fn le(
        &mut self,
        a: &FpVar<Fr>,
        b: &FpVar<Fr>,
        bits: u32,
        strict: bool,
    ) -> Result<FpVar<Fr>, SynthesisError> {
        let bits = bits as usize;
        le(a, b, bits, strict, || {
            Ok(le_hint(a.value()?, b.value()?, bits, strict))
        })
        .map(Into::into)
    }

    fn eq_int(&mut self, a: &FpVar<Fr>, b: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
        // Integers below 2^128 are equal as integers exactly when they are equal in the field.
        eq(a, b, || Ok(eq_hint(a.value()?, b.value()?))).map(Into::into)
    }

    fn eq_bool(&mut self, a: &FpVar<Fr>, b: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
        // 1 - a - b + 2ab is 1 exactly when two bits agree.
        Ok((a * b).double()? - a - b + Fr::one())
    }

    fn eq_bytes(&mut self, a: &FpVar<Fr>, b: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
        // Two 248-bit hashes are equal as integers exactly when they are equal in the field.
        self.eq_int(a, b)
    }

    fn and(&mut self, a: &FpVar<Fr>, b: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(a * b)
    }

    fn or(&mut self, a: &FpVar<Fr>, b: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(a + b - a * b)
    }

    fn not(&mut self, a: &FpVar<Fr>) -> Result<FpVar<Fr>, SynthesisError> {
        Ok(FpVar::one() - a)
    }

    fn member(&mut self, a: &FpVar<Fr>, set: &[u64]) -> Result<FpVar<Fr>, SynthesisError> {
        member(a, set, || Ok(member_hint(a.value()?, set))).map(Into::into)
    }

    fn lookup(
        &mut self,
        table: u32,
        key: &FpVar<Fr>,
    ) -> Result<(FpVar<Fr>, FpVar<Fr>), SynthesisError> {
        let opening = self
            .openings
            .next()
            .expect("`new` checked one opening per lookup");
        let value = witness(&self.cs, opening.value.unwrap_or(0))?;
        range(&value, U64_BITS)?;
        let holds = Boolean::new_witness(self.cs.clone(), || Ok(opening.value.is_some()))?;
        let siblings = opening
            .siblings
            .iter()
            .map(|&sibling| witness(&self.cs, sibling))
            .collect::<Result<Vec<_>, _>>()?;
        open(key, &value, &holds, &siblings, &self.roots[table as usize])?;
        Ok((value, holds.into()))
    }
}
