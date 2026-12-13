---
id: riccati-eventually-zero-error
title: Recover the exact Riccati profile beyond a vanishing tail
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Specialize the exact reciprocal remainder in
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A) to an error
that vanishes beyond a finite radius.

## Target

Use the premises of
`one_sub_mul_integral_Ioi_pos_and_eq_div_of_hasDerivWithinAt` in
`PercLib/Analysis/RiccatiComparison.lean`: positive A, α, r₀, a positive
solution f on Ici r₀ with the given within derivative satisfying the K58A
ODE, divergence of f at positive infinity, and the boundedness and
measurability of the error h on that half-line.

Given R ≥ r₀ such that h(s) = 0 for all s ≥ R, prove
`f(r) = (α/A)*r^α` for every r ≥ R, including r = R.
First establish that the weighted remainder integral on Ioi r is zero
when r ≥ R.

## Owned files

- New `PercLib/Analysis/RiccatiEventuallyZeroError.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

K58A, the exact denominator identity in
`PercLib/Analysis/RiccatiComparison.lean`, and the pinned set-integral
congruence lemmas. The constant-error calculation in #411 is independent.

## Stop condition

Stop at the exact profile on Ici R. If set-integral congruence blocks,
report the precise missing statement and finish the pointwise vanishing
of the weighted integrand independently.

## Hand-off

Report the set-integral congruence lemma and the exact-head checks.
