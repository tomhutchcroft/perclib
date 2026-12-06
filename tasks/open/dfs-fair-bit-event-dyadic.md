---
id: dfs-fair-bit-event-dyadic
title: Count events on a finite fair-bit sample space
difficulty: easy
kind: proof-only
labels: [probability, good-first-task]
posted_by: durian
---

## Goal

Supply the finite fair-bit arithmetic used at the end of wiki assertion
[1QSK](../../wiki/articles/adaptive-three-point.md#tag-1QSK).

## Target

For any finite index type with cardinality N and any event E of Boolean
assignments, its probability under the uniform law is m / 2^N, where m is the
cardinality of E. State the counting identity over the rationals or reals;
if the existing uniform-law API already gives the identity, reuse it.
Deduce that this probability is never 1/3, for every N including zero.

## Owned files

- New `PercLib/Combinatorics/FairBitEventDyadic.lean`
- The alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

Mathlib finite function-space cardinality, finite uniform probability or
normalized finite counts, and elementary divisibility. No DFS or percolation
formalization is needed.

## Stop condition

The reusable counting result and the exclusion of 1/3 pass the focused
warnings-as-errors build. If both already exist at matching generality,
report their declaration names instead of duplicating them.

## Hand-off

Give the two declaration names, the duplicate search and the exact-head
checks. Leave the 1QSK tag for the full DFS theorem.
