//! Integer comparison: `a < b` or `a <= b`.

use ark_ff::PrimeField;
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::gr1cs::SynthesisError;

use super::bits::{bits_hint, decompose};

/// `2^bits - strict`: added to `b - a`, it makes the gap non-negative.
fn offset<F: PrimeField>(bits: usize, strict: bool) -> F {
    F::from(2u64).pow([bits as u64]) - F::from(strict)
}

/// The honest hint for [`le`]: the decomposition of the gap.
pub fn le_hint<F: PrimeField>(a: F, b: F, bits: usize, strict: bool) -> Vec<bool> {
    bits_hint(b - a + offset::<F>(bits, strict), bits + 1)
}

/// `a < b` when `strict`, else `a <= b`, for `a` and `b` below `2^bits`; the caller
/// guarantees the bounds.
///
/// The gap `b - a - strict + 2^bits` lies in `[0, 2^(bits + 1))` and does not wrap, and its
/// bit `bits` is set exactly when `b - a - strict >= 0`. Decomposing it into `bits + 1` bits is
/// also the range check that pins it down, so the only free witnesses are those bits, and they
/// are unique (see [`decompose`]).
pub fn le<F: PrimeField>(
    a: &FpVar<F>,
    b: &FpVar<F>,
    bits: usize,
    strict: bool,
    hint: impl FnOnce() -> Result<Vec<bool>, SynthesisError>,
) -> Result<Boolean<F>, SynthesisError> {
    let gap = b - a + offset::<F>(bits, strict);
    let mut gap = decompose(&gap, bits + 1, hint)?;
    Ok(gap.swap_remove(bits))
}
