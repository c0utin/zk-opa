//! The reference evaluator: what a sound circuit for the policy must compute.

use crate::{
    Error, FieldType, Policy,
    backend::{Backend, Slot, interpret},
};

/// A public input value, in layout order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value<'a> {
    U64(u64),
    Bool(bool),
    Bytes(&'a [u8]),
}

impl Policy {
    /// Evaluates the policy with every input supplied and every state table empty. See
    /// [`Policy::eval_with`].
    pub fn eval(&self, inputs: &[Value<'_>], attributes: &[u64]) -> Result<bool, Error> {
        let inputs: Vec<_> = inputs.iter().copied().map(Some).collect();
        self.eval_with(&inputs, attributes, |_, _| None)
    }

    /// Evaluates the policy in the clear with exact integer arithmetic.
    ///
    /// `inputs` follow [`Policy::inputs`], `None` for an input the handler did not supply, and
    /// `attributes` follow the schema. `state` returns the value at a key of a table, by index
    /// into [`Policy::tables`], or `None` when the key holds none. Every lookup is made, in node
    /// order, even under a branch the decision does not depend on, because the circuit opens
    /// every one.
    pub fn eval_with(
        &self,
        inputs: &[Option<Value<'_>>],
        attributes: &[u64],
        state: impl FnMut(u32, u64) -> Option<u64>,
    ) -> Result<bool, Error> {
        if inputs.len() != self.inputs.len() {
            return Err(Error::InputCount {
                expected: self.inputs.len(),
                got: inputs.len(),
            });
        }
        if attributes.len() != self.attributes as usize {
            return Err(Error::AttributeCount {
                expected: self.attributes as usize,
                got: attributes.len(),
            });
        }
        let misfit = self.inputs.iter().zip(inputs).find(|&(field, value)| {
            !matches!(
                (field.ty, value),
                (_, None)
                    | (FieldType::U64, Some(Value::U64(_)))
                    | (FieldType::Bool, Some(Value::Bool(_)))
                    | (FieldType::Bytes, Some(Value::Bytes(_)))
            )
        });
        if let Some((field, _)) = misfit {
            // The error owns the name; this is the cold path.
            return Err(Error::InputType(field.name.clone()));
        }
        interpret(
            self,
            &mut Clear {
                inputs,
                attributes,
                state,
            },
        )
    }
}

/// Plain values. The type check bounds every integer node by `MAX_BITS` = 128, so `u128` is
/// exact.
struct Clear<'a, S> {
    inputs: &'a [Option<Value<'a>>],
    attributes: &'a [u64],
    state: S,
}

impl<S: FnMut(u32, u64) -> Option<u64>> Backend for Clear<'_, S> {
    type Int = u128;
    type Bool = bool;
    type Bytes = Vec<u8>;
    type Error = Error;

    fn int(&mut self, value: u64) -> Result<u128, Error> {
        Ok(value.into())
    }

    fn bool(&mut self, value: bool) -> Result<bool, Error> {
        Ok(value)
    }

    fn bytes(&mut self, value: &[u8]) -> Result<Vec<u8>, Error> {
        Ok(value.to_vec())
    }

    fn input(&mut self, index: u32, ty: FieldType) -> Result<Slot<Self>, Error> {
        // `eval_with` checked that every supplied input has its field's type.
        Ok(match (self.inputs[index as usize], ty) {
            (Some(Value::U64(v)), _) => Slot::Int(v.into()),
            (Some(Value::Bool(v)), _) => Slot::Bool(v),
            (Some(Value::Bytes(v)), _) => Slot::Bytes(v.to_vec()),
            (None, FieldType::U64) => Slot::Int(0),
            (None, FieldType::Bool) => Slot::Bool(false),
            (None, FieldType::Bytes) => Slot::Bytes(Vec::new()),
        })
    }

    fn input_defined(&mut self, index: u32) -> Result<bool, Error> {
        Ok(self.inputs[index as usize].is_some())
    }

    fn attribute(&mut self, index: u32) -> Result<u128, Error> {
        Ok(self.attributes[index as usize].into())
    }

    fn add(&mut self, a: &u128, b: &u128) -> Result<u128, Error> {
        Ok(a + b)
    }

    fn mul_const(&mut self, a: &u128, c: u64) -> Result<u128, Error> {
        Ok(a * u128::from(c))
    }

    fn rem(&mut self, a: &u128, _: u32, c: u64) -> Result<u128, Error> {
        Ok(a % u128::from(c))
    }

    fn le(&mut self, a: &u128, b: &u128, _: u32, strict: bool) -> Result<bool, Error> {
        Ok(if strict { a < b } else { a <= b })
    }

    fn eq_int(&mut self, a: &u128, b: &u128) -> Result<bool, Error> {
        Ok(a == b)
    }

    fn eq_bool(&mut self, a: &bool, b: &bool) -> Result<bool, Error> {
        Ok(a == b)
    }

    fn eq_bytes(&mut self, a: &Vec<u8>, b: &Vec<u8>) -> Result<bool, Error> {
        Ok(a == b)
    }

    fn and(&mut self, a: &bool, b: &bool) -> Result<bool, Error> {
        Ok(*a && *b)
    }

    fn or(&mut self, a: &bool, b: &bool) -> Result<bool, Error> {
        Ok(*a || *b)
    }

    fn not(&mut self, a: &bool) -> Result<bool, Error> {
        Ok(!a)
    }

    fn member(&mut self, a: &u128, set: &[u64]) -> Result<bool, Error> {
        Ok(u64::try_from(*a).is_ok_and(|v| set.binary_search(&v).is_ok()))
    }

    fn lookup(&mut self, table: u32, key: &u128) -> Result<(u128, bool), Error> {
        // The type check bounds the key by 64 bits.
        let value = (self.state)(table, *key as u64);
        Ok((value.unwrap_or(0).into(), value.is_some()))
    }
}
