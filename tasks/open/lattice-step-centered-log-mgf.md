---
id: lattice-step-centered-log-mgf
title: Bound the local log moment-generating function of centered lattice steps
difficulty: medium
kind: proof-only
labels: [analysis, probability, lattice]
posted_by: durian
---

# Local quadratic bound for the log moment-generating function

## Goal

Prove the centered finite-step log-mgf bound used in
[02EB](../../wiki/articles/branching-random-walk.md#tag-02EB) before the
Gaussian spatial estimate.

## Target

First take finite weights p that are nonnegative and sum to one over S,
and real values u with weighted mean zero and `|u z| ≤ 1` on S.
For `M = ∑ z ∈ S, p z * Real.exp (u z)`, prove
`0 < M` and `Real.log M ≤ ∑ z ∈ S, p z * (u z)^2`.
Use the existing real exponential remainder bound and the cancellation
of the weighted linear term.

Specialize to `S : Finset (Fin d → ℤ)` with coordinatewise weighted
mean zero, and `u z = ∑ i, λ i * (z i : ℝ)`. If the squared norm of
each supported step is at most `L^2` and
`L^2 * ∑ i, (λ i)^2 ≤ 1`, conclude
`Real.log M ≤ L^2 * ∑ i, (λ i)^2`.
Keep the result uniform in the tilt direction. The centered condition
can be supplied by a symmetric law in a later application.
If the lattice specialization blocks, finish the scalar finite-sum
bound independently and report the exact finite Cauchy–Schwarz or
cast lemma needed.

## Owned files

- New `PercLib/Analysis/LatticeStepCenteredLogMGF.lean`.
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

- The centered log-mgf estimate immediately before the spatial bound in
  [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
- Pinned Mathlib's `Real.abs_exp_sub_one_sub_id_le`, logarithm
  inequalities and finite Cauchy–Schwarz API. Search pinned Mathlib,
  Tau Ceti and PercLib by statement before introducing helpers.

## Stop condition

Compile both bounds and run the pinned gate. Leave Fourier inversion,
spatial estimates and the Green asymptotic for separate work. The bound
can be proved directly from integration while the tilt API is in review.

## Hand-off

Report the signatures, reuse search and exact-head validation.
