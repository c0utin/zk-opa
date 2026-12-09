//! Integer remainder by a positive constant.

use ark_ff::{BigInteger, PrimeField};
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::gr1cs::SynthesisError;

use super::{
    bits::range,
    compare::{le, le_hint},
    hinted, value,
};

/// `a` as an integer, if it is below `2^128`.
fn to_u128<F: PrimeField>(a: F) -> Option<u128> {
    let bits = a.into_bigint().to_bits_le();
    if bits[128.min(bits.len())..].iter().any(|&bit| bit) {
        return None;
    }
    Some(
        bits.iter()
            .rev()
            .fold(0, |acc, &bit| (acc << 1) | u128::from(bit)),
    )
}

/// The honest hint for [`rem`]: the quotient and the remainder. For a value no integer split
/// exists for, it returns zeros, which do not satisfy the constraints.
pub fn rem_hint<F: PrimeField>(a: F, c: u64) -> (F, F) {
    let c = u128::from(c);
    to_u128(a).map_or((F::zero(), F::zero()), |a| (F::from(a / c), F::from(a % c)))
}

fn bit_len(value: u64) -> usize {
    (u64::BITS - value.leading_zeros()) as usize
}

/// `a % c`, for `a` below `2^bits` and `c > 0`.
///
/// The prover supplies `q` and `r`; the constraints are `a = q·c + r`, `q < 2^bits` and
/// `r < c`. Over the integers that split is unique, and `q·c + r < 2^(bits + 64)` does not
/// wrap in a field of more than `bits + 65` bits, so it is also the only split in the field.
pub fn rem<F: PrimeField>(
    a: &FpVar<F>,
    bits: usize,
    c: u64,
    hint: impl FnOnce() -> Result<(F, F), SynthesisError>,
) -> Result<FpVar<F>, SynthesisError> {
    assert!(c > 0, "a remainder by 0");
    assert!(
        bits + 65 < F::MODULUS_BIT_SIZE as usize,
        "q·c + r wraps a {}-bit field",
        F::MODULUS_BIT_SIZE
    );
    if let FpVar::Constant(a) = a {
        return Ok(FpVar::Constant(rem_hint(*a, c).1));
    }
    let cs = a.cs();
    let values = hinted(&cs, hint)?;
    let q = FpVar::new_witness(cs.clone(), || value(&values, |&(q, _)| q))?;
    let r = FpVar::new_witness(cs, || value(&values, |&(_, r)| r))?;
    range(&q, bits)?;
    let r_bits = bit_len(c - 1);
    range(&r, r_bits)?;
    let max = F::from(c - 1);
    le(&r, &FpVar::Constant(max), r_bits, false, || {
        Ok(le_hint(r.value()?, max, r_bits, false))
    })?
    .enforce_equal(&Boolean::TRUE)?;
    (&q * F::from(c) + &r).enforce_equal(a)?;
    Ok(r)
}
