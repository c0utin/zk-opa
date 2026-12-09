//! Whether a value is zero, and so equality.

use ark_ff::{Field, PrimeField};
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::gr1cs::SynthesisError;

use super::{hinted, value};

/// The honest hint for [`is_zero`]: the output, and the inverse of `x`, or 0 when it has none.
pub fn is_zero_hint<F: Field>(x: F) -> (bool, F) {
    (x.is_zero(), x.inverse().unwrap_or_default())
}

/// Whether `x` is 0.
///
/// `x·out = 0` makes `out` 0 when `x` is not, and then `x·inv = 1 - out` has the one solution
/// `inv = x⁻¹`. When `x` is 0, `0 = 1 - out` makes `out` 1. So the output is right for every
/// hint that satisfies the constraints.
pub fn is_zero<F: PrimeField>(
    x: &FpVar<F>,
    hint: impl FnOnce() -> Result<(bool, F), SynthesisError>,
) -> Result<Boolean<F>, SynthesisError> {
    if let FpVar::Constant(c) = x {
        return Ok(Boolean::constant(c.is_zero()));
    }
    let cs = x.cs();
    let values = hinted(&cs, hint)?;
    let out = Boolean::new_witness(cs.clone(), || value(&values, |&(out, _)| out))?;
    let inv = FpVar::new_witness(cs, || value(&values, |&(_, inv)| inv))?;
    let out_fp = FpVar::from(out.clone());
    x.mul_equals(&inv, &(FpVar::one() - &out_fp))?;
    x.mul_equals(&out_fp, &FpVar::zero())?;
    Ok(out)
}

/// The honest hint for [`eq`].
pub fn eq_hint<F: Field>(a: F, b: F) -> (bool, F) {
    is_zero_hint(a - b)
}

/// Whether `a = b` in the field. For integers below the modulus that is equality of integers.
pub fn eq<F: PrimeField>(
    a: &FpVar<F>,
    b: &FpVar<F>,
    hint: impl FnOnce() -> Result<(bool, F), SynthesisError>,
) -> Result<Boolean<F>, SynthesisError> {
    is_zero(&(a - b), hint)
}
