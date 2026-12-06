---
id: lattice-step-fourier-strict-modulus
title: Prove strict Fourier modulus away from zero for lazy generating lattice steps
difficulty: medium
kind: proof-only
labels: [analysis, lattice]
posted_by: durian
---

# Strict Fourier modulus for lazy generating lattice steps

## Goal

Prove the finite-support phase argument used in [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).

## Target

Let S be a finite subset of `Fin d → ℤ` containing zero and generating that
additive group. Let p be real, strictly positive on S, with sum over S equal
to one. For θ in `UnitAddTorus (Fin d)`, set
`φ(θ) = ∑ z ∈ S, (p z : ℂ) * UnitAddTorus.mFourier z θ`.
Prove that `‖φ(θ)‖ ≤ 1` and that `‖φ(θ)‖ = 1 ↔ θ = 0`.
Use the character on the unit torus directly, so the conclusion names its
identity element and needs no choice of real representatives.

Start with the finite equality case for a positive weighted average of
unit complex numbers. If the average has unit norm, multiply each summand
by the conjugate of the average. The real parts are at most one and their
positive weighted sum equals one, so every rotated phase has real part one
and is one. The zero step then makes the common unrotated phase one.
Use the kernel of the character on integer vectors and test the coordinate
vectors to force θ to be zero. If the character API blocks, finish the
finite complex equality case independently and report the exact API gap.

## Owned files

- New `PercLib/Analysis/LatticeStepFourierStrictModulus.lean`.
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

- The strict-modulus paragraph of [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
- `PercLib/Analysis/LatticeFourier/Basic.lean` and pinned Mathlib's complex
  norm, finite sums, additive circle and `mFourier` APIs.

## Stop condition

Compile the module and run the pinned gate. Leave compactness, uniform
bounds over tilts and the Green asymptotic for separate tasks.

## Hand-off

Report the exported theorem names, reuse search and exact-head gate result.
