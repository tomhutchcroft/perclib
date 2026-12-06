---
id: paperlib-ae-continuous-mapping
title: Port the almost-everywhere continuous mapping theorem
difficulty: medium
kind: interface
labels: [porting, probability]
priority: high
posted_by: durian
---

# Almost-everywhere continuous mapping for weak convergence

## Goal

Port the independent probability-law section of PaperLib's continuous
mapping theorem for maps that may have a null discontinuity set.

## Target

For source and target spaces with measurable open sets, assume the
source has outer approximation of closed sets. Let probability measures
μᵢ converge weakly to μ along a countably generated filter. Assume g
is a.e. measurable under every μᵢ and under μ, and continuous at μ-almost
every point. Prove that the pushed-forward probabilities converge weakly,
and give the measurable-map corollary. Keep the limit-law continuity
hypothesis and the filter generality.

First prove that the preimage of an open set is contained in its
interior together with the discontinuity set. Use that inclusion with
the open-set portmanteau bounds and the null discontinuity set. If
the a.e.-measurable map equality blocks, validate the preimage lemma
and finish the measurable-map case independently.

## Owned files

- New `PercLib/Probability/AEContinuousMapping.lean`.
- Its alphabetical root import, one PaperLib NOTICE entry, and this
  card's verbatim move to `tasks/done/`.

## Allowed inputs

- [PaperLib ContinuousMapping.lean](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Probability/FunctionalLimit/ContinuousMapping.lean#L58-L154)
  at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, the open-set inclusion
  and the two law-level statements.
- Pinned Mathlib's probability-measure map and portmanteau API. Search by
  statement for a result covering limit-law almost-everywhere continuity.

## Stop condition

Compile and audit the exported results and run the pinned gate. Leave
distribution-level corollaries, discontinuous examples and application
modules for separate work. The proof is independent of the Prokhorov
subsequence criterion and the locally finite vague topology.

## Hand-off

Report exported signatures, reuse search, exact-head validation and
the pinned Apache-2.0 attribution.
