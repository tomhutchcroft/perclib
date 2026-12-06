---
id: lattice-step-exponential-tilt
title: Prove normalization and support preservation for finite lattice step tilts
difficulty: medium
kind: proof-only
labels: [analysis, lattice]
posted_by: durian
---

# Finite lattice step tilts

## Goal

Establish the algebraic facts about exponential tilting used in
[02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).

## Target

Let `p : (Fin d → ℤ) → ℝ` be nonnegative with value zero outside a finite
set S and sum over S equal to one. For any `λ : Fin d → ℝ`, let
`M = ∑ z ∈ S, p z * Real.exp (∑ i, λ i * (z i : ℝ))`.
Prove `0 < M` and that the weights
`q z = p z * Real.exp (∑ i, λ i * (z i : ℝ)) / M` are nonnegative,
sum to one over S and satisfy `q z > 0 ↔ p z > 0` for every z.
State the support consequence as equality of the sets of positive steps.
This gives preservation of the atom at zero and of the generated subgroup
whenever those properties are needed downstream.

First use sum-one and nonnegativity to find a positive summand, then use
`Real.exp_pos` to show that M is positive. If extracting that witness
blocks, prove the normalization and support identities with a separate
positive-M premise, then discharge the premise.

## Owned files

- New `PercLib/Analysis/LatticeStepExponentialTilt.lean`.
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

- The displayed tilt formula in [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
- Pinned Mathlib's real exponential and finite-sum APIs.

## Stop condition

Compile the module and run the pinned gate. Leave analytic bounds,
covariance, Fourier inversion and the Green asymptotic for separate tasks.

## Hand-off

Report the exported theorem names, reuse search and exact-head gate result.
