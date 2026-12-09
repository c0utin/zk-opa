//! Bit decomposition, which is also the range check: `x < 2^n`.

use ark_ff::{BigInteger, PrimeField};
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::gr1cs::SynthesisError;

use super::{hinted, value};

/// The honest hint for [`decompose`]: the low `n` bits of `x` as an integer, little-endian.
pub fn bits_hint<F: PrimeField>(x: F, n: usize) -> Vec<bool> {
    let mut bits = x.into_bigint().to_bits_le();
    bits.resize(n.max(bits.len()), false);
    bits.truncate(n);
    bits
}

/// The bits of `x`, little-endian, enforcing `x = Σ bitᵢ·2ⁱ` with every bit boolean, and so
/// `x < 2^n`.
///
/// Sound for `n` below the field's bit size: every sum of `n` bits is then below the modulus,
/// so the field element `x` has at most one decomposition, and none when `x ≥ 2^n`.
pub fn decompose<F: PrimeField>(
    x: &FpVar<F>,
    n: usize,
    hint: impl FnOnce() -> Result<Vec<bool>, SynthesisError>,
) -> Result<Vec<Boolean<F>>, SynthesisError> {
    assert!(
        n < F::MODULUS_BIT_SIZE as usize,
        "{n} bits are not unique in a {}-bit field",
        F::MODULUS_BIT_SIZE
    );
    if let FpVar::Constant(c) = x {
        let bits = bits_hint(*c, n);
        if F::from_bigint(F::BigInt::from_bits_le(&bits)) != Some(*c) {
            return Err(SynthesisError::Unsatisfiable);
        }
        return Ok(bits.into_iter().map(Boolean::constant).collect());
    }
    let cs = x.cs();
    let values = hinted(&cs, hint)?.filter(|bits| bits.len() == n);
    let bits = (0..n)
        .map(|i| Boolean::new_witness(cs.clone(), || value(&values, |bits| bits[i])))
        .collect::<Result<Vec<_>, _>>()?;
    Boolean::le_bits_to_fp(&bits)?.enforce_equal(x)?;
    Ok(bits)
}

/// Enforces `x < 2^n`, with the honest decomposition.
pub fn range<F: PrimeField>(x: &FpVar<F>, n: usize) -> Result<(), SynthesisError> {
    decompose(x, n, || Ok(bits_hint(x.value()?, n))).map(drop)
}
