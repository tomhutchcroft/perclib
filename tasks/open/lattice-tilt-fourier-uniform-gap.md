---
id: lattice-tilt-fourier-uniform-gap
title: Bound tilted lattice Fourier moduli uniformly away from zero
difficulty: medium
kind: proof-only
labels: [analysis, probability, lattice]
posted_by: durian
---

## Goal

Supply the compactness step in [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).

## Target

Let S be a finite subset of the integer lattice containing zero and
generating the lattice. Let p be real and strictly positive on S with
sum one there. For a real tilt vector λ let q_λ be proportional to
p(z) exp(λ·z) on S with sum one. For every compact set Λ of tilts and
compact K in `UnitAddTorus (Fin d)` disjoint from zero, prove there is
0 ≤ ρ < 1 such that for every λ in Λ and θ in K,
`‖∑ z ∈ S, (q_λ(z) : ℂ) * UnitAddTorus.mFourier z θ‖ ≤ ρ`.
Allow either compact set to be empty.

First prove joint continuity using positivity of the normalizer.
Maximize the modulus on the product compact set, then apply the
existing strict-modulus result at that point.

## Owned files

- New `PercLib/Analysis/LatticeTiltFourierUniformGap.lean` (theorems only).
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

- [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
- `PercLib/Analysis/LatticeStepExponentialTilt.lean`, `PercLib/Analysis/LatticeStepFourierStrictModulus.lean`
  and pinned Mathlib's compactness and character APIs.

## Stop condition

Compile the uniform strict bound and run the pinned gate.
If character continuity blocks, record the exact missing lemma and
finish the compactness argument conditional on joint continuity.
Leave the near-origin estimate and integration step to separate work.

## Hand-off

Report the statement, the compactness API used and the pinned gate result
on the pushed SHA.
