---
id: anchored-rectangle-higher-correlations
title: Prove positivity of higher correlations for anchored rectangles
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Higher correlations of anchored rectangle indicators

## Goal

Formalize the indicator case of **OC4P** in `adaptive-three-point` using
the existing higher-correlation definition. Claim a draft titled
`anchored-rectangle-higher-correlations: …`.

## Target

For `d,n ≥ 1` on the product of `d` copies of Lebesgue measure on `[0,1]`,
let `r : Fin n → Fin d → [0,1]` and
`f_i(x) = 1_{∀ j, x_j ≤ r i j}`. Show
`0 ≤ higherCorrelation μ Finset.univ f`. Also give the upper-rectangle
corollary by simultaneous reflection in every coordinate. Endpoints zero
and one and tied cutoffs must be allowed. This card stops at indicators;
the level-set integration extension is independent follow-up work.

Start by expressing each nonempty block moment as the product over
coordinates of the minimum cutoff in the block. For the induction, fix
the last coordinate and sort its cutoffs. Group by the partition block
containing a chosen index other than the first. Increasing its cutoff
while preserving the ordering cannot increase the correlation, by
positivity for smaller families. Move the cutoffs from last to second
to one, then factor out the smallest cutoff and invoke the
lower-dimensional statement. Reuse the nested-set base case.

## Owned files

- New theorem module `PercLib/Probability/HigherCorrelation/AnchoredRectangles.lean`.
- Alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/adaptive-three-point.md#tag-OC4P`.
- `PercLib/Probability/HigherCorrelation.lean` and its partition recursion
  and nested-indicator formula.
- Mathlib finite product measure and finite partition APIs. Search by
  statement in PercLib, Mathlib and Tau Ceti before adding helpers.

## Stop condition

The lower- and upper-rectangle results compile and pass the pinned gate.
Leave the wiki tag for an eventual review of the full assertion. Post
`BLOCKED:` with the exact missing identity if needed.

## Hand-off

Give the finite product law used, main signatures, reuse searches and
exact-head gate result.
