---
id: regular-tree-root-binomial-coefficient
title: Simplify the root-law binomial coefficient
difficulty: easy
kind: proof-only
labels: [probability, algebra, good-first-task]
posted_by: durian
---

## Goal

Supply the adjacent-binomial-coefficient identity in the proof of [LS6G](../../wiki/articles/regular-tree-percolation.md#tag-LS6G).

## Target

For natural numbers n ≥ 1 and k ≥ 2, prove the natural-number identity
```text
((n - 1) * k + 2) * Nat.choose (n * k) (k - 2)
  = (k - 1) * Nat.choose (n * k) (k - 1).
```
Deduce the real ratio equality
```text
(Nat.choose (n*k) (k-2) : ℝ) / (k-1 : ℝ)
  = (Nat.choose (n*k) (k-1) : ℝ) / ((n-1)*k+2 : ℝ).
```
Here the differences and binomial parameters are formed in the natural numbers
before casting the denominators and coefficients to the reals.
Check k = 2, where the identity reduces to `Nat.choose (2 * n) 1 = 2 * n`.

## Owned files

- New `PercLib/Probability/RegularTreeRootBinomialCoefficient.lean`.
- Its alphabetical root import and the verbatim move of this card to `tasks/done/`.

## Allowed inputs

Pinned Mathlib’s adjacent `Nat.choose` identities and natural-number arithmetic.
Use `n*k-(k-2)=(n-1)*k+2` under the stated lower bounds.

## Stop condition

Deliver the untagged coefficient step and real ratio equality. The probabilistic size
law and the separate k = 1 case of that law are outside this card.

## Hand-off

Report the adjacent-coefficient lemma reused, the k = 2 check, and the exact-head gate result.
