//! Membership of an integer in a constant set.

use ark_ff::PrimeField;
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::gr1cs::SynthesisError;

use super::zero::{is_zero, is_zero_hint};

fn product<F: PrimeField>(a: F, set: &[u64]) -> F {
    set.iter().map(|&member| a - F::from(member)).product()
}

/// The honest hint for [`member`].
pub fn member_hint<F: PrimeField>(a: F, set: &[u64]) -> (bool, F) {
    is_zero_hint(product(a, set))
}

/// Whether `a`, an integer below `2^128`, is in `set`.
///
/// The product of `a - s` over the set is 0 exactly when one factor is. Each factor is a
/// difference of integers below `2^128`, which is 0 in a field of more than 129 bits only when
/// the integers are equal. The products are determined by `a`, so the only free witnesses are
/// those of [`is_zero`].
pub fn member<F: PrimeField>(
    a: &FpVar<F>,
    set: &[u64],
    hint: impl FnOnce() -> Result<(bool, F), SynthesisError>,
) -> Result<Boolean<F>, SynthesisError> {
    assert!(
        F::MODULUS_BIT_SIZE > 129,
        "differences of 128-bit integers wrap"
    );
    let product = set.iter().fold(FpVar::one(), |product, &member| {
        product * (a - F::from(member))
    });
    is_zero(&product, hint)
}
