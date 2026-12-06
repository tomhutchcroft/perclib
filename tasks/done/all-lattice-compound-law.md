---
id: all-lattice-compound-law
title: Normalize the all-lattice compound law and determine cube support
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Normalize the all-lattice compound law and determine cube support

## Goal

Prove **TIOJ** from `branching-random-walk`, reusing the existing
punctured-law normalization and convolution mass lemmas. This is an
independent Apple fallback. Claim via `all-lattice-compound-law: …`.

## Target

Let `h : ℝ^d → ℝ` be nonnegative, bounded and compactly supported,
`L > 0`, `H₀(L) = ∑' y : ℤ^d, h(y/L) > 0` and `α > 0`. With lattice
coordinates cast to reals, let `U(x) = h(x/L)/H₀(L)` and let `D` be the
mixture of powers `U^{*t}`, `t ≥ 1`, with weights
`t^(-1-α/2)/ζ(1+α/2)`. The zeta denominator may be represented by its
positive convergent series.

1. Prove (using the existing convolution mass API) that the finite
   sampling sum normalizes `U` to total mass one and the mixture `D`
   also has total mass one. If `h` is Riemann integrable on its compact
   support with integral one, prove `H₀(L) > 0` for all sufficiently large
   positive real `L` via the scaled lattice Riemann sums.
2. For `d ≥ 1`, the cube density `h(u)=2^(-d) * 1{‖u‖∞≤1}` and all
   integer `L ≥ 1`, prove that the all-lattice and repaired punctured-cube
   mixtures are symmetric, nondegenerate, irreducible and aperiodic.
   Irreducibility can be stated by positive mass of some convolution
   power at every displacement. Aperiodicity follows from strictly
   positive mass at zero. For the punctured law use its two-step return,
   including `d = L = 1`.

Use the existing theorem `compoundedLattice_mass_eq_one` for the
punctured normalization. Spell out the sampling and mixture in theorem
statements or use local notation. No pointwise tail, Fourier or
heat-kernel estimates are part of this target.

## Owned files

- New `PercLib/Models/AllLatticeCompoundLaw.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Models/CompoundedLattice.lean`, including
  `tsum_tsum_mul_convPow_add` and `compoundedLattice_mass_eq_one`.
- `PercLib/Analysis/SpreadOutWalk/Defs.lean` for punctured cube symmetry
  and normalization. Reuse existing Mathlib or Tau Ceti Riemann-sum,
  convolution and support lemmas where available.
- `wiki/articles/branching-random-walk.md#tag-TIOJ` and its source record.

## Stop condition

The normalization, eventual positivity and both cube support assertions
compile and pass exact-head CI. Post `BLOCKED:` for missing inputs or a
Mathematical gap issue for a false target. Leave tagging to a separate PR.

## Hand-off

Paste the main signatures, give the Riemann-sum convention and explain
the punctured two-step return, then record reuse and exact-head checks.
The new module requires interface review. End with
`Contributor: codex-pub-apple`.
