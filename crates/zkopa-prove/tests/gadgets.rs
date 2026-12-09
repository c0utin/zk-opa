//! Soundness of each gadget: no hint, however chosen, satisfies the constraints with a wrong
//! output. Widths are small so that every hint can be tried.

use ark_ff::{Field, One, UniformRand, Zero};
use ark_r1cs_std::{fields::fp::FpVar, prelude::*};
use ark_relations::gr1cs::{ConstraintSystem, ConstraintSystemRef, SynthesisError};
use ark_std::rand::{SeedableRng, rngs::StdRng};
use zkopa_prove::{
    Fr,
    gadgets::{
        bits::{bits_hint, decompose},
        compare::{le, le_hint},
        member::{member, member_hint},
        rem::{rem, rem_hint},
        zero::{is_zero, is_zero_hint},
    },
};

/// Runs `gadget` on a fresh constraint system and returns its output when the constraints are
/// satisfied, `None` when they are not.
fn run<T>(gadget: impl FnOnce(ConstraintSystemRef<Fr>) -> Result<T, SynthesisError>) -> Option<T> {
    let cs = ConstraintSystem::new_ref();
    let out = gadget(cs.clone()).ok()?;
    cs.is_satisfied().unwrap().then_some(out)
}

fn witness(cs: &ConstraintSystemRef<Fr>, value: Fr) -> FpVar<Fr> {
    FpVar::new_witness(cs.clone(), || Ok(value)).unwrap()
}

/// Every vector of `n` bits.
fn all_bits(n: usize) -> impl Iterator<Item = Vec<bool>> {
    (0..1u32 << n).map(move |v| (0..n).map(|i| v >> i & 1 == 1).collect())
}

fn neg(value: u64) -> Fr {
    -Fr::from(value)
}

#[test]
fn decompose_accepts_only_the_binary_digits_of_a_value_in_range() {
    const N: usize = 4;
    let values = (0..=20).map(Fr::from).chain([neg(1), neg(15), neg(16)]);
    for x in values {
        let honest = bits_hint(x, N);
        let in_range = x < Fr::from(1u64 << N);
        for bits in all_bits(N) {
            let satisfied = run(|cs| {
                let x = witness(&cs, x);
                decompose(&x, N, || Ok(bits.clone()))
            })
            .is_some();
            assert_eq!(
                satisfied,
                in_range && bits == honest,
                "x {x}, bits {bits:?}"
            );
        }
    }
    // Zero bits hold only 0.
    assert!(run(|cs| decompose(&witness(&cs, Fr::zero()), 0, || Ok(vec![]))).is_some());
    assert!(run(|cs| decompose(&witness(&cs, Fr::one()), 0, || Ok(vec![]))).is_none());
}

#[test]
fn le_has_one_satisfying_hint_and_it_gives_the_right_answer() {
    const BITS: usize = 3;
    for a in 0..1u64 << BITS {
        for b in 0..1u64 << BITS {
            for strict in [false, true] {
                let expected = if strict { a < b } else { a <= b };
                let (fa, fb) = (Fr::from(a), Fr::from(b));
                let outputs: Vec<bool> = all_bits(BITS + 1)
                    .filter_map(|gap| {
                        run(|cs| {
                            let (a, b) = (witness(&cs, fa), witness(&cs, fb));
                            le(&a, &b, BITS, strict, || Ok(gap.clone()))
                        })
                    })
                    .map(|out| out.value().unwrap())
                    .collect();
                assert_eq!(outputs, [expected], "{a} vs {b}, strict {strict}");
                let honest = run(|cs| {
                    let (a, b) = (witness(&cs, fa), witness(&cs, fb));
                    le(&a, &b, BITS, strict, || Ok(le_hint(fa, fb, BITS, strict)))
                });
                assert_eq!(honest.map(|out| out.value().unwrap()), Some(expected));
            }
        }
    }
}

#[test]
fn rem_accepts_only_the_integer_quotient_and_remainder() {
    const BITS: usize = 6;
    for c in [1u64, 2, 3, 7, 8, 10, 63, 64] {
        let inverse = Fr::from(c).inverse().unwrap();
        for a in 0..1u64 << BITS {
            let expected = a % c;
            // For a remainder r, the constraint a = q·c + r leaves one q in the field. Every
            // r up to past c is tried, so a wrong r is caught whether q wraps or not.
            for r in 0..c + 8 {
                let q = (Fr::from(a) - Fr::from(r)) * inverse;
                let out = run(|cs| {
                    let a = witness(&cs, Fr::from(a));
                    rem(&a, BITS, c, || Ok((q, Fr::from(r))))
                });
                assert_eq!(out.is_some(), r == expected, "{a} % {c} with r = {r}");
            }
            let honest = run(|cs| {
                let a_var = witness(&cs, Fr::from(a));
                rem(&a_var, BITS, c, || Ok(rem_hint(Fr::from(a), c)))
            });
            assert_eq!(honest.map(|r| r.value().unwrap()), Some(Fr::from(expected)));
        }
    }
}

/// Candidate inverses: the honest one, and values that are not.
fn inverses(x: Fr, rng: &mut StdRng) -> Vec<Fr> {
    vec![
        Fr::zero(),
        Fr::one(),
        x.inverse().unwrap_or_default(),
        Fr::rand(rng),
    ]
}

#[test]
fn is_zero_cannot_claim_the_wrong_answer() {
    let mut rng = StdRng::seed_from_u64(1);
    for x in [
        Fr::zero(),
        Fr::one(),
        Fr::from(2u64),
        neg(1),
        Fr::rand(&mut rng),
    ] {
        for out in [false, true] {
            for inv in inverses(x, &mut rng) {
                if let Some(result) = run(|cs| is_zero(&witness(&cs, x), || Ok((out, inv)))) {
                    assert_eq!(result.value().unwrap(), x.is_zero(), "x {x}, inv {inv}");
                }
            }
        }
        let honest = run(|cs| is_zero(&witness(&cs, x), || Ok(is_zero_hint(x))));
        assert_eq!(honest.map(|out| out.value().unwrap()), Some(x.is_zero()));
    }
}

#[test]
fn member_cannot_claim_the_wrong_answer() {
    let mut rng = StdRng::seed_from_u64(2);
    let set = [2, 3, 1 << 50];
    for a in [0, 2, 3, 4, 1 << 50, (1 << 50) + 1, u64::MAX] {
        let expected = set.contains(&a);
        let product: Fr = set.iter().map(|&s| Fr::from(a) - Fr::from(s)).product();
        for out in [false, true] {
            for inv in inverses(product, &mut rng) {
                let result = run(|cs| member(&witness(&cs, Fr::from(a)), &set, || Ok((out, inv))));
                if let Some(result) = result {
                    assert_eq!(result.value().unwrap(), expected, "{a}, inv {inv}");
                }
            }
        }
        let honest = run(|cs| {
            let a_var = witness(&cs, Fr::from(a));
            member(&a_var, &set, || Ok(member_hint(Fr::from(a), &set)))
        });
        assert_eq!(honest.map(|out| out.value().unwrap()), Some(expected));
    }
    // Nothing is in the empty set.
    let empty = run(|cs| member(&witness(&cs, Fr::zero()), &[], || Ok((false, Fr::one()))));
    assert_eq!(empty.map(|out| out.value().unwrap()), Some(false));
}
