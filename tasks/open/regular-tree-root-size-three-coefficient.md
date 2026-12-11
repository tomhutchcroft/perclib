---
id: regular-tree-root-size-three-coefficient
title: Check the root size-three coefficient on a regular tree
difficulty: easy
kind: proof-only
labels: [combinatorics, good-first-task]
posted_by: durian
---

## Goal

Verify the arithmetic shared by the two shape counts and the root formula in the
[size-three example](../../wiki/articles/regular-tree-percolation.md#section-size-law)
following LS6G.

## Target

For a natural root degree `r ≥ 2`, prove the natural-number identity
`(3*r-4) * ((r.choose 2) + r*(r-1)) = r * ((3*r-3).choose 2)`.
Deduce that the real cast of `(r.choose 2) + r*(r-1)` equals
`(3/2) * r * (r-1)`, with the last subtraction performed in the reals.
Include the check `r = 3`, where the count is nine.

## Owned files

- New `PercLib/Combinatorics/RegularTreeRootSizeThreeCoefficient.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The size-three example after LS6G and the pinned Mathlib API for `Nat.choose`.
Search for the existing choose-two formula before writing arithmetic helpers.

## Stop condition

Stop at the untagged coefficient identities. The adjacent-index identity, a
formal encoding of tree clusters and the distribution itself are separate work.

## Hand-off

Report the choose lemma reused, the degree-three check and the exact-head gate.
