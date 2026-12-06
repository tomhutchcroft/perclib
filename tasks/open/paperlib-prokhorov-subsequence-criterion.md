---
id: paperlib-prokhorov-subsequence-criterion
title: Port the tightness and unique subsequential limit criterion
difficulty: medium
kind: interface
labels: [porting, probability]
priority: high
posted_by: durian
---

# Weak convergence from tightness and unique subsequential limits

## Goal

Port the probability-measure subsequence criterion as an independent
prerequisite for the later locally finite random-measure convergence work.

## Target

For a Hausdorff Borel space E whose weak probability-measure topology is
first countable, let μs be a sequence of probability measures and μ a
candidate limit. Assume the range of the underlying measures is tight,
and that for every strictly increasing `φ : ℕ → ℕ` and every law ν,
weak convergence of `μs ∘ φ` to ν implies `ν = μ`. Prove weak convergence
of μs to μ. Also give the source's converse characterization on a Polish
Borel space, using tightness of a converging sequence and uniqueness of
limits. Do not impose Polishness on the forward statement.

First connect tightness of the underlying measures to compactness of the
closure of the bundled range. A sequence that fails to converge to μ has
a subsequence outside some neighborhood of μ. Sequential compactness
then gives a further converging subsequence, contradicting uniqueness.
If the extraction step blocks, complete the reverse implication
independently and report the required API.

## Owned files

- New `PercLib/Probability/ProkhorovSubsequence.lean`.
- Its alphabetical root import, one PaperLib NOTICE entry, and this card's
  verbatim move to `tasks/done/`.

## Allowed inputs

- [PaperLib ContinuousMapping.lean](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Probability/FunctionalLimit/ContinuousMapping.lean#L343-L384) at
  `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, section SubseqCriterion.
- Pinned Mathlib's `MeasureTheory.ProbabilityMeasure.isCompact_closure_of_isTightMeasureSet`,
  compact-to-sequentially-compact API, and pinned Tau Ceti's convergent
  sequence tightness. Search by statement for equivalent APIs before porting.

## Stop condition

Compile the two weak convergence statements, run the pinned gate, and
audit the exported declarations for the three permitted axioms. Leave
random-element corollaries and the vague topology for separate work.

## Hand-off

Report the exported signatures, reuse search, exact-head validation and
the pinned Apache-2.0 source attribution.
