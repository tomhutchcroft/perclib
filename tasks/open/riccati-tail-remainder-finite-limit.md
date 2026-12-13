---
id: riccati-tail-remainder-finite-limit
title: Transfer a finite error limit to the Riccati tail remainder
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Extend the zero-error-limit tail calculation in
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A) by subtracting a
finite limiting constant.

## Target

For real α > 0 and r₀ > 0, suppose h : ℝ → ℝ is measurable on
Ici r₀, bounded there in absolute value, and tends to a finite real
limit L as r tends to positive infinity. Put

```text
z(r) = α*r^α * ∫ s in Set.Ioi r, h(s)*s^(-α-1).
```

Prove z(r) → L. On the eventual half-line where r ≥ r₀, split the
weighted integral into the constant L and h-L. Prove the normalization
of the constant term from the power-integral formula or reuse it if
available in integration. For L < 1, deduce that 1-z(r) is eventually
positive and 1/(1-z(r)) → 1/(1-L). No differential equation is required.

## Owned files

- New `PercLib/Analysis/RiccatiTailRemainderFiniteLimit.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

K58A, `tendsto_rpow_mul_integral_Ioi_mul_rpow_neg` and the tail-integrability
lemmas in `PercLib/Analysis/RiccatiComparison.lean`, and pinned Mathlib
power-integral and filter APIs. This can start without another draft.

## Stop condition

Stop at the remainder limit and the scalar reciprocal limit. If integral
splitting blocks, report the exact missing lemma and first prove the
reciprocal limit under z(r) → L independently.

## Hand-off

Report the tail integrability and limit lemmas reused and exact-head checks.
