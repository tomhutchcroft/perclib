---
id: adaptive-triple-mixture-sections
title: Compare the one-coordinate section probabilities of two fair-bit mixtures
difficulty: easy
kind: proof-only
labels: [probability, good-first-task]
posted_by: durian
---

# One-coordinate triple-mixture sections

## Goal

Supply the finite section comparison used in JOJ1 before the predictable
sampling-tree argument.

## Target

For a subset S of the three bit indices, calculate the probability that all
bits in S are one under each of the two mixtures in JOJ1. In the first mixture,
give weight 2/3 to one shared fair bit and 1/3 to three independent fair bits.
In the second, choose one of the three unordered coordinate pairs uniformly,
give that pair a shared fair bit, and give the remaining coordinate an
independent fair bit.

Prove that for |S| = 0, 1, 2, 3 the first probabilities are
1, 1/2, 5/12, 3/8 and the second are 1, 1/2, 1/3, 1/4.
Deduce the first probability is at least the second for every S.
Use finite sums or an existing finite law API with explicit inputs for these
two laws. The empty index set imposes no bit conditions and has probability one.

## Owned files

- New theorem module `PercLib/Probability/AdaptiveTripleMixtureSections.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- [JOJ1](../../wiki/articles/adaptive-three-point.md#tag-JOJ1), through the
  one-coordinate probability table.
- Pinned Mathlib finite Boolean functions, finite sums and probability APIs.
  Search PercLib and Mathlib for existing finite uniform mass or counting lemmas.

## Stop condition

Stop at the two section tables and their comparison. Leave the adaptive
sampling tree, higher-dimensional product bounds and source reconciliation
for separate work. If a packaged law cannot be reused, complete the equivalent
finite weighted sums on the bit triples and report the missing API.

## Hand-off

Report the representation of each law, the four section sizes checked,
the reuse search and the exact-head gate result.
