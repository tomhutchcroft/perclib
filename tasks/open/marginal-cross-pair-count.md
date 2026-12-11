---
id: marginal-cross-pair-count
title: Bound the size of two scaled lattice windows
difficulty: medium
kind: proof-only
labels: [long-range]
posted_by: durian
---

## Goal

Supply the eventual cross-pair bound (O(R^{2d})) used in NIWS. This
step only uses bounded windows and can start from integration.

## Target

For d ≥ 1, let A and B be bounded subsets of ℝᵈ and let
`U R` and `W R` be finite sets of points in `Fin d → ℤ`. Assume that for
every real R > 0, the points of `U R` and `W R`, divided
coordinatewise by R, belong to A and B, respectively.
Prove that some real M ≥ 0 satisfies
`∀ᶠ R in Filter.atTop, (((U R).product (W R)).card : ℝ) ≤ M * R ^ (2 * d)`.
Allow either window to be empty. Use the `WithLp.toLp 2` identification
of real coordinates from `tendsto_sum_marginal_cross_intensity_sub` in
`MarginalCrossIntensity.lean`.

## Owned files

- New module `PercLib/Models/LongRange/MarginalCrossPairCount.lean`.
- Alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

- [NIWS](../../wiki/articles/displacement-kernels.md#tag-NIWS), the cross-pair count.
- `PercLib/Models/LongRange/DegreeCorner.lean` and
  `PercLib/Analysis/LatticePowerSums.lean` for integer box counts.
- `PercLib/Models/LongRange/MarginalCrossIntensity.lean` for the target
  consumer and coordinate convention.

## Stop condition

Deliver the untagged eventual bound. Start by bounding each window by
a sup-norm lattice box of integer radius `⌈K * R⌉₊` for a fixed K ≥ 1.
For R ≥ 1, use the ceiling estimate and `Finset.card_product`.
If the intended coordinate norm comparison is missing, report the
exact inequality and finish the box-cardinality bound independently.

## Hand-off

Report the reused box and norm lemmas, the choice of M, and the
focused warnings-as-errors build and exact-head gate results.
