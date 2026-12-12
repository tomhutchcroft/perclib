---
id: niws-unit-interval-boundary-error
title: Bound the normalized lattice boundary error for separated unit intervals
difficulty: medium
kind: proof-only
labels: [finite-sums, analysis]
posted_by: durian
---

## Goal

Formalize the finite boundary comparison in the [separated unit-interval
example](../../wiki/articles/displacement-kernels.md#section-marginal-interval-example)
following NIWS. The error compares the closed lattice intervals with the
left-endpoint Riemann sum.

## Target

For each positive natural R, let the closed pairs be
`Finset.Icc 0 R ×ˢ Finset.Icc (2*R) (3*R)` and the left-endpoint pairs be
`Finset.Ico 0 R ×ˢ Finset.Ico (2*R) (3*R)` on naturals. Show that the latter
is a subset and that the difference has cardinality `2*R+1`.

For a real-valued kernel on the pairs, assuming it lies in [0,1] on the closed
pairs, prove that the difference of the two sums, each divided by `(R : ℝ)^2`,
lies in `[0, (2*(R : ℝ)+1)/(R : ℝ)^2]`. Deduce the same bound for
`K (x,y) = (((y : ℝ) - (x : ℝ)) / (R : ℝ))⁻¹ ^ 2`.
Show the rescaled distance is at least one on the closed pairs.

## Owned files

- New `PercLib/Models/LongRange/SeparatedUnitIntervalBoundaryError.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The source example and the pinned Mathlib API for finite intervals, products,
set difference, sums and real arithmetic. Check the existing
`SeparatedCrossRiemannSum` and `MarginalCrossPairCount` modules for reuse.

## Stop condition

Stop after the exact boundary cardinality and the finite normalized bounds.
The integral evaluation, Riemann-sum limit and Poisson approximation are separate.

## Hand-off

Report the interval-cardinality and sum lemmas reused and the exact-head checks.
