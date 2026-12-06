---
id: lattice-tilt-fourier-near-zero
title: Bound tilted lattice Fourier moduli by a Gaussian near zero
difficulty: hard
kind: proof-only
labels: [analysis, probability, lattice]
posted_by: durian
---

## Goal

Supply the local Fourier estimate in [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).

## Target

Let d ≥ 1. Let S be a finite subset of the integer lattice containing
zero and generating the lattice. Let p be real and strictly positive on
S with sum one there. For a real tilt λ let q_λ be proportional to
p(z) exp(λ·z) on S with sum one, and zero elsewhere. For any compact
set Λ of tilts, find c, δ > 0 such that for every λ in Λ and real
frequency k with ∑ᵢ kᵢ² ≤ δ²,
`‖latticeFourierRadians (fun z ↦ (q_λ(z) : ℂ)) k‖ ≤ exp(-c ∑ᵢ kᵢ²)`.

Expand one minus the squared modulus as the sum over z,w in S of
q_λ(z) q_λ(w) times 1 − cos(k·(z−w)). Retain the w = 0 terms, all
other terms being nonnegative. Choose δ so the retained phases have
magnitude at most one. The weights have a common positive lower bound
on S and nonempty Λ by compactness. The quadratic form ∑(k·z)² has
positive minimum on the Euclidean unit sphere by generation.
Use the local cosine inequality and 1 − u ≤ exp(−u).
The empty Λ case is vacuous.

## Owned files

- New `PercLib/Analysis/LatticeTiltFourierNearZero.lean` (theorems only).
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

- [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
- `PercLib/Analysis/LatticeStepCovariance.lean`, `PercLib/Analysis/LatticeStepExponentialTilt.lean`,
  `PercLib/Analysis/LatticeFourier/Basic.lean` and pinned Mathlib's cosine and compactness APIs.

## Stop condition

Compile the uniform local bound and run the pinned gate. If coercivity
blocks, finish the squared-modulus identity and record the exact
coercivity statement. Leave the complement bound, integration step
and asymptotics to separate work.

## Hand-off

Report the exported statement, the source of each uniform constant
and the pinned gate result on the pushed SHA.
