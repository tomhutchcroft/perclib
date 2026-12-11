---
id: regular-tree-extinction-tilt-pgf
title: Identify the extinction tilt of a binomial generating function
difficulty: easy
kind: proof-only
labels: [probability, good-first-task]
posted_by: durian
---

## Goal

Supply the algebraic generating-function step in
[0JTK](../../wiki/articles/regular-tree-percolation.md#tag-0JTK).

## Target

For a natural number n, real p in [0,1), and a nonnegative real q
satisfying q = (1 - p + p*q)^n, let w = 1 - p + p*q and pStar = p*q/w.
Prove w > 0, q > 0, 1 - pStar = (1 - p)/w, and 0 ≤ pStar ≤ 1.
For every real s, prove

    (1 - p + p*q*s)^n / q = (1 - pStar + pStar*s)^n.

The same normalization at the root uses exponent n+1 and divisor w^(n+1).
Prove this identity as well, reusing the same affine substitution. Include p=0.

## Owned files

- New `PercLib/Probability/BinomialExtinctionTilt.lean`.
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

The generating-function calculation in 0JTK and pinned Mathlib ordered-field
and natural-power lemmas. Search for existing normalization lemmas.

## Stop condition

Stop at the two polynomial identities and coefficient bounds. Least fixed
points, conditioning of random trees, and critical asymptotics are separate.

## Hand-off

Record reuse searches, the p=0 check, and the exact-head gate result.
