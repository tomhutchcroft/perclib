---
id: paperlib-joint-upper-tail-slices
title: Determine a joint finite measure from its real upper-tail slices
difficulty: medium
kind: interface
labels: [porting, probability]
priority: high
posted_by: durian
---

# Joint measure determination by upper-tail slices

## Goal

Extract the measurable-product step of PaperLib's joint Laplace-tail
argument. This step can start before the locally finite measure and
marginal Laplace uniqueness modules.

## Target

For any measurable space M and a finite measure Q on `M × ℝ` with the
product measurable space, let the slice at x be
`(Q.restrict (Set.univ ×ˢ Set.Ici x)).map Prod.fst`.
Prove that its value on each measurable A is `Q (A ×ˢ Set.Ici x)`.
Then show that two finite measures on `M × ℝ` are equal if their
slices agree for every real x. Include the zero slice and allow atoms
at the threshold.

One route is to restrict each measure to `A ×ˢ Set.univ`, push it to
the second coordinate, and use Mathlib's `Measure.ext_of_Ici` there.
The resulting equality gives agreement on every measurable rectangle.
If product extensionality blocks, finish the slice evaluation formula
independently and report the exact missing API.

## Owned files

- New `PercLib/Probability/JointUpperTailSlices.lean`.
- Its alphabetical root import, one PaperLib NOTICE entry, and the
  verbatim move of this card to `tasks/done/`.

## Allowed inputs

- [PaperLib VagueJoint.lean](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Probability/RandomMeasure/VagueJoint.lean#L358-L491)
  at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, the product generator
  and slice formulas in the joint determination argument.
- Pinned Mathlib's restriction, pushforward, rectangle π-system and
  `Measure.ext_of_Ici` APIs. Reuse any equivalent statement found.

## Stop condition

Compile and audit the two exported results and run the pinned gate.
Leave Laplace tests, marginal measure uniqueness and vague convergence
for separate work.

## Hand-off

Report the signatures, reuse search, exact-head validation and
the pinned Apache-2.0 source attribution.
