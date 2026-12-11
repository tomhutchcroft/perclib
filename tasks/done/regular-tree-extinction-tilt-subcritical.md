---
id: regular-tree-extinction-tilt-subcritical
title: Bound the derivative at a nontrivial binomial fixed point
difficulty: medium
kind: proof-only
labels: [probability, algebra]
posted_by: durian
---

## Goal

Prove the strict scalar subcriticality step from
[0JTK](../../wiki/articles/regular-tree-percolation.md#tag-0JTK).

## Target

Let n ≥ 2 be a natural number, 0 < p < 1, 0 ≤ q < 1, and
q = (1 - p + p*q)^n. Write w = 1 - p + p*q. Prove

    n * p * w^(n-1) < 1.

The fixed-point equation gives 1 - w^n = 1 - q and
1 - w = p*(1 - q), so the n-term geometric sum in w equals 1/p.
Use 0 < w < 1 to compare the sum strictly with n copies of its last term,
or use an existing strict convexity result. Deduce from the same sum that
n * p > 1.

## Owned files

- New `PercLib/Probability/BinomialExtinctionSubcritical.lean`.
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

The strict subcriticality step in 0JTK and pinned Mathlib finite geometric
sums, ordered-field powers and finite-sum inequalities. The fixed-point
identity is an input. This card can start independently of the generating
function normalization card.

## Stop condition

Stop at the two strict inequalities. Existence of fixed points and the
probabilistic extinction argument are separate.

## Hand-off

Report the geometric sum or convexity lemma reused, the n=2 check, and
the exact-head gate result.
