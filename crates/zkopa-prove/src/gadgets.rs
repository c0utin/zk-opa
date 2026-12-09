//! The constraint gadgets circuits are built from: one module per operation that needs more
//! than additions and products.
//!
//! A gadget does not compute the values the prover is free to choose, its witnesses: it takes
//! them from a `hint` closure. A circuit passes the honest hint, the `*_hint` function next to
//! each gadget. The soundness tests pass every other hint and check that none satisfies the
//! constraints with a wrong output. The hint is called only when proving, never during setup.
//!
//! Gadgets are generic over the field, and each asserts that the field is wide enough for its
//! arithmetic not to wrap. Only [`merkle`] is tied to BN254, through its Poseidon hash.

pub mod bits;
pub mod compare;
pub mod member;
pub mod merkle;
pub mod rem;
pub mod zero;

use ark_ff::PrimeField;
use ark_relations::gr1cs::{ConstraintSystemRef, SynthesisError};

/// The hint's values when proving, `None` during setup, when no values exist.
fn hinted<F: PrimeField, T>(
    cs: &ConstraintSystemRef<F>,
    hint: impl FnOnce() -> Result<T, SynthesisError>,
) -> Result<Option<T>, SynthesisError> {
    if cs.is_in_setup_mode() {
        Ok(None)
    } else {
        hint().map(Some)
    }
}

/// The witness value at `get` of the hint, or the error setup expects when there is none.
fn value<T, U>(values: &Option<T>, get: impl FnOnce(&T) -> U) -> Result<U, SynthesisError> {
    values
        .as_ref()
        .map(get)
        .ok_or(SynthesisError::AssignmentMissing)
}
