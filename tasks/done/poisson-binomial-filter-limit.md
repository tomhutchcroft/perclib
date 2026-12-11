---
id: poisson-binomial-filter-limit
title: Extend uniform Poisson-binomial convergence to arbitrary filters
difficulty: easy
kind: proof-only
labels: [probability]
posted_by: durian
---

## Goal

Supply a Poisson approximation lemma usable at real `atTop`, as in
NIWS. The finite event bounds are already on integration.

## Target

Let `l : Filter α`, let each `ι a` be a finite type, and let
`p : ∀ a, ι a → unitInterval`. For a nonnegative real `r`, assume
`Tendsto (fun a => ∑ i, (p a i : ℝ)) l (𝓝 (r : ℝ))` and
`Tendsto (fun a => ∑ i, (p a i : ℝ) ^ 2) l (𝓝 0)`. Prove for every
`ε > 0` that eventually along `l`, for every event `C : Set ℕ`, the
absolute difference of the real probabilities of `C` under
`TauCeti.Probability.poissonBinomialMeasure (p a)` and
`ProbabilityTheory.poissonMeasure r` is less than `ε`.
The event quantifier is inside the eventual bound. Keep empty rows
and r = 0.

## Owned files

- New module `PercLib/Probability/PoissonBinomialFilterLimit.lean`.
- Alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/PoissonBinomialApproximation.lean`, especially
  the finite event bounds and the existing sequence limit.
- [NIWS](../../wiki/articles/displacement-kernels.md#tag-NIWS), the uniform
  eventwise Poisson approximation.

## Stop condition

Deliver the one untagged filter theorem. Reuse the finite estimates
and obtain the eventual statement from the scalar bound
`|rowMean a - r| + ∑ i, (p a i : ℝ)^2 → 0`. If the dependent row
instances block elaboration, report the exact error and check the
eventual scalar estimate independently.

## Hand-off

State which existing bounds were reused, how the event quantifier is
kept uniform, and the focused build and exact-head gate results.
