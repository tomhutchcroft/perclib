---
id: adaptive-even-parity-comparison
title: Adaptive even-parity sampling and triple increasing events
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Adaptive even-parity sampling and triple increasing events

## Goal

Prove **F2TD** from `adaptive-three-point` using the established
sampling-tree section comparison **9GXY**. This is an independent
Apple fallback. Claim via a draft titled `adaptive-even-parity-comparison: …`.

## Target

On a finite coordinate set, use a predictable sampling tree that
chooses between the uniform law η on the four even-parity triples
000, 011, 101, 110 and the uniform law π on all eight triples.
Write Z₁,Z₂,Z₃ for the resulting configurations and μ for the fair
Boolean product law. Prove that each pair of distinct configurations
has joint law μ⊗μ. For increasing configuration events U,V,W,
bound the adaptive joint probability below by the η product law
and above by μ(U)μ(V)μ(W). Include empty events and the empty
coordinate set. Use the normalized masses 1/4 and 1/8 from the
source correction. Pair sections must agree for arbitrary pair
events, and triple increasing sections compare in the stated direction.

## Owned files

- New `PercLib/Probability/AdaptiveEvenParityComparison.lean`.
- Its alphabetical root import and this card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/SectionComparison.lean`, **9GXY**, and
  `wiki/articles/adaptive-three-point.md#tag-F2TD` with the linked
  parity-law normalization erratum.
- Mathlib finite product measures and Boolean counting. Search
  PercLib, Tau Ceti and Mathlib for reuse.

## Stop condition

The pair law and both inequalities compile and pass exact-head CI.
Leave the correspondence tag for a separate PR. Post `BLOCKED:`
with the exact missing input if needed.

## Hand-off

Give the signatures and describe the normalized section comparisons.
Record reuse searches and exact-head checks. End with `Contributor: codex-pub-apple`.
