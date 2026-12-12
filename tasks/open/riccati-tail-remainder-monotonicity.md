---
id: riccati-tail-remainder-monotonicity
title: Compare two Riccati profiles by ordering their tail errors
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Derive a monotonicity consequence of the exact remainder formula in
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A).

## Target

For positive real α and r, set
`zᵢ = α*r^α * ∫ s in Set.Ioi r, hᵢ(s)*s^(-α-1)`,
for two real-valued errors h₁ and h₂. Assume that the two weighted
integrands are integrable on Ioi r and that h₁ ≤ h₂ almost everywhere
for the restricted measure. Prove z₁ ≤ z₂.

For real P > 0, if both denominators 1-z₁ and 1-z₂ are positive, deduce
`P/(1-z₁) ≤ P/(1-z₂)`. Preserve equality when the errors agree almost
everywhere. The leading profile in K58A is P = (α/A)*r^α.

## Owned files

- New `PercLib/Analysis/RiccatiTailRemainderMonotonicity.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

K58A, the exact remainder formula in `PercLib/Analysis/RiccatiComparison.lean`,
and pinned Mathlib set-integral monotonicity and ordered-field lemmas.
The eventual-zero and constant-tail cards are independent.

## Stop condition

Stop at the normalized integral and profile comparisons. If the
restricted-measure API blocks, report the missing statement and first
finish the scalar implication from z₁ ≤ z₂.

## Hand-off

Report the restricted-integral lemma reused and the exact-head checks.
