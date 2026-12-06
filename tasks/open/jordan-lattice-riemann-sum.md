---
id: jordan-lattice-riemann-sum
title: Lattice Riemann sums on bounded Jordan measurable sets
difficulty: hard
kind: proof-only
labels: []
posted_by: durian
---

## Goal

Establish the geometric Riemann-sum input for the direct-edge count in
[NIWS](../../wiki/articles/displacement-kernels.md#tag-NIWS). Work in one
finite-dimensional lattice first, with a general continuous weight so the
result can later be applied in dimension 2d to the product of separated sets.

## Target

Write E = Fin n → ℝ, with product Lebesgue measure, and take n ≥ 1. Let
A ⊂ E be bounded with volume (frontier A) = 0, and use Lebesgue
measurability (`NullMeasurableSet A volume` on the Borel product space,
which also follows from the null frontier).
Let g : E → ℝ be continuous. For every real R > 0 let F_R be a finset
whose membership is exactly

```text
z ∈ F_R ↔ (fun i ↦ (z i : ℝ) / R) ∈ A,
  z : Fin n → ℤ.
```

For any such family, prove that as R → +∞ through real values,

```text
R^(-n) * ∑ z ∈ F_R, g (fun i ↦ (z i : ℝ) / R)
  → ∫ u in A, g u.
```

Here R^(-n) means the reciprocal of R^n. The statement may use an
eventual membership specification for R > 0. The constant weight 1
must specialize to convergence of the normalized point count to the
real-valued volume, including when A is empty or has zero volume.
Keep finite cell calculations internal unless an independent reuse
within the module warrants a named lemma.

## Owned files

- `PercLib/Analysis/JordanLatticeRiemannSum.lean` (new, theorems only).
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- [The Riemann-sum argument in NIWS](../../wiki/articles/displacement-kernels.md#tag-NIWS).
- `PercLib/Analysis/LatticePowerSums.lean` for lattice-box bounds.
- Pinned Mathlib finite-product Lebesgue measure, half-open intervals,
  real floor bounds, and dominated convergence.

## Stop condition

First establish the half-open cell formula using the coordinatewise floor
of R times the input, with each cell of volume R^(-n). Then use convergence
of that sampled point away from the frontier and a uniform bound on a
fixed compact box for R ≥ 1. Finish the weighted limit and count
specialization. Leave the separated kernel extension, the two-set
specialization, the kernel tail replacement and the NIWS tag to other work.

## Hand-off

Report the floor and volume conventions, the almost-everywhere boundary
argument, the pinned reuse search, and exact-head validation.
