//! Opening a state table's tree at a key. Tied to BN254 through the Poseidon hash.

use ark_bn254::Fr;
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::gr1cs::SynthesisError;

use super::bits::{bits_hint, decompose};
use crate::{
    hash::{Domain, hash_var},
    tree::{STATE_DEPTH, root_var},
};

/// Enforces that the leaf at `key`, a 64-bit integer, of the tree with `root` is the leaf of
/// `value` when `holds`, and the empty leaf 0 otherwise, given the key's siblings from the leaf
/// up. When the key holds nothing, `value` must be 0.
///
/// The key's bits are the path, and they are unique (see [`decompose`]), so a key has exactly
/// one leaf. A held value's leaf is a hash, which is 0 only for a preimage of 0, so the prover
/// cannot call a held key empty or an empty key held. The siblings are free witnesses; another
/// set reaching the same root is a collision of the hash.
pub fn open(
    key: &FpVar<Fr>,
    value: &FpVar<Fr>,
    holds: &Boolean<Fr>,
    siblings: &[FpVar<Fr>],
    root: &FpVar<Fr>,
) -> Result<(), SynthesisError> {
    let path = decompose(key, STATE_DEPTH, || {
        Ok(bits_hint(key.value()?, STATE_DEPTH))
    })?;
    let held = hash_var(Domain::StateLeaf, &[value])?;
    let leaf = holds.select(&held, &FpVar::zero())?;
    // An empty key reads as 0.
    holds
        .select(&FpVar::zero(), value)?
        .enforce_equal(&FpVar::zero())?;
    root_var(leaf, &path, siblings)?.enforce_equal(root)
}
