//! How the handler's `input` and the token's claims become public inputs.
//!
//! The encoding is injective: the type of each position comes from the layout, never from the
//! value, `u64` and `bool` map to the integer itself, and `bytes` map to a 248-bit hash.

use ark_bn254::Fr;
use ark_ff::{AdditiveGroup, PrimeField};
use sha2::{Digest, Sha256};

use crate::{
    token::Claims,
    wire::{DecodeError, FIELD_LEN},
};

/// The number of public inputs of every login proof.
pub const LOGIN_INPUTS: usize = 6;

/// The number of public inputs every request proof starts with.
pub const REQUEST_FIXED_INPUTS: usize = 6;

/// The most fields a layout may have: the presence mask holds one bit per field and must stay
/// below `2^248`, like every other encoded value.
pub const MAX_FIELDS: usize = 248;

/// The number of public inputs of a request proof for a policy that reads `tables` state tables
/// and has `fields` fields: the fixed ones, the table roots, the presence mask, the fields.
pub fn request_input_len(tables: usize, fields: usize) -> usize {
    REQUEST_FIXED_INPUTS + tables + 1 + fields
}

/// The type of one `input` field. The discriminant is its tag in a bundle.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    U64 = 1,
    Bool = 2,
    Bytes = 3,
}

impl Type {
    const ALL: [Self; 3] = [Self::U64, Self::Bool, Self::Bytes];
}

impl TryFrom<u8> for Type {
    type Error = DecodeError;

    fn try_from(tag: u8) -> Result<Self, DecodeError> {
        Self::ALL
            .into_iter()
            .find(|ty| *ty as u8 == tag)
            .ok_or(DecodeError::Invalid)
    }
}

/// One value the handler puts in `input`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value<'a> {
    U64(u64),
    Bool(bool),
    Bytes(&'a [u8]),
}

impl Value<'_> {
    pub fn ty(self) -> Type {
        match self {
            Value::U64(_) => Type::U64,
            Value::Bool(_) => Type::Bool,
            Value::Bytes(_) => Type::Bytes,
        }
    }

    /// The public input this value becomes.
    pub fn encode(self) -> Fr {
        match self {
            Value::U64(value) => Fr::from(value),
            Value::Bool(value) => Fr::from(u64::from(value)),
            Value::Bytes(bytes) => encode_bytes(bytes),
        }
    }
}

/// One named, typed field of a policy's input layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub ty: Type,
}

/// The issuer's BabyJubJub public key, as its two affine coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Issuer {
    pub x: Fr,
    pub y: Fr,
}

/// Why an `input` does not match a policy's layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("the input does not match the policy's layout")]
pub struct InputMismatch;

/// How many digest bytes `encode_bytes` keeps: one byte short of a field element, so the value
/// is below `2^248` and the modulus.
const ENCODED_BYTES_LEN: usize = FIELD_LEN - 1;

/// The first [`ENCODED_BYTES_LEN`] bytes of the SHA-256 digest, read as a little-endian integer.
/// Below `2^248`, so it is always a canonical field element and never reduced.
pub fn encode_bytes(bytes: &[u8]) -> Fr {
    Fr::from_le_bytes_mod_order(&Sha256::digest(bytes)[..ENCODED_BYTES_LEN])
}

/// The login proof's public inputs: issuer x, issuer y, the revocation root of the login epoch,
/// the login epoch, `C`, `T`.
pub fn login_inputs(issuer: Issuer, revocation_root: Fr, claims: &Claims) -> [Fr; LOGIN_INPUTS] {
    [
        issuer.x,
        issuer.y,
        revocation_root,
        Fr::from(claims.login_epoch),
        claims.commitment,
        claims.tag,
    ]
}

/// The request proof's public inputs: `C`, audience, decision path, ts, nonce, root epoch, the
/// root of each state table the policy reads at the root epoch, the presence mask, then the
/// `input` fields in layout order.
///
/// A layout field may be left out of `input`, as a Rego `input` may lack a key: the mask has
/// bit `i` set when field `i` is supplied, and a missing field encodes as 0. A supplied field
/// must have its type and appear once, and a name outside the layout is a mismatch.
pub fn request_inputs(
    claims: &Claims,
    audience: &str,
    policy: &str,
    state_roots: &[Fr],
    layout: &[Field],
    input: &[(&str, Value<'_>)],
) -> Result<Vec<Fr>, InputMismatch> {
    let fields = encode_fields(layout, input)?;
    Ok(request_inputs_encoded(
        claims,
        encode_bytes(audience.as_bytes()),
        encode_bytes(policy.as_bytes()),
        state_roots,
        &fields,
    ))
}

/// The `input` fields encoded: the presence mask, then each field in layout order.
pub(crate) struct Fields {
    mask: Fr,
    values: Vec<Fr>,
}

pub(crate) fn encode_fields(
    layout: &[Field],
    input: &[(&str, Value<'_>)],
) -> Result<Fields, InputMismatch> {
    // Layout names are distinct (checked when the bundle is decoded), so an entry that names no
    // layout field, or the same one as another entry, is the only way to be extra.
    let known = |(name, _): &&(&str, Value<'_>)| layout.iter().any(|f| f.name == *name);
    let distinct = input
        .iter()
        .enumerate()
        .all(|(i, (name, _))| input[..i].iter().all(|(other, _)| other != name));
    if !(input.iter().all(|entry| known(&entry)) && distinct) {
        return Err(InputMismatch);
    }
    let mut mask = Fr::from(0u64);
    let mut bit = Fr::from(1u64);
    let values = layout
        .iter()
        .map(|field| {
            let value = match input.iter().find(|(name, _)| *name == field.name) {
                Some((_, value)) if value.ty() != field.ty => return Err(InputMismatch),
                Some((_, value)) => {
                    mask += bit;
                    value.encode()
                }
                None => Fr::from(0u64),
            };
            bit.double_in_place();
            Ok(value)
        })
        .collect::<Result<_, _>>()?;
    Ok(Fields { mask, values })
}

/// `request_inputs` with the audience and decision path already encoded, so the verifier hashes
/// them once at load instead of on every request, and the fields already checked.
pub(crate) fn request_inputs_encoded(
    claims: &Claims,
    audience: Fr,
    policy: Fr,
    state_roots: &[Fr],
    fields: &Fields,
) -> Vec<Fr> {
    let mut inputs = Vec::with_capacity(request_input_len(state_roots.len(), fields.values.len()));
    inputs.extend([
        claims.commitment,
        audience,
        policy,
        Fr::from(claims.ts),
        claims.nonce,
        Fr::from(claims.root_epoch),
    ]);
    inputs.extend_from_slice(state_roots);
    inputs.push(fields.mask);
    inputs.extend_from_slice(&fields.values);
    inputs
}
