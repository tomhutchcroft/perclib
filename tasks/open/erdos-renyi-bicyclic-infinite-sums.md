---
id: erdos-renyi-bicyclic-infinite-sums
title: Sum the countable length weights of bicyclic templates
difficulty: easy
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Formalize a separate step in [EMO3](../../wiki/articles/finite-subcritical-clusters.md#tag-EMO3).

## Target

For 0 < ε < 1 and c = 1 - ε, prove summability and evaluate the nonnegative sequences indexed by positive lengths. Use natural indices starting at zero: the one-length weight is c^(i+1), the two-length weight on ℕ × ℕ is c^(i+j+2), and the three-length weight on ℕ × ℕ × ℕ is c^(i+j+k+3). Show that their sums are c/ε, (c/ε)^2, and (c/ε)^3, respectively. For real N > 0 deduce that the sum of twice the three-length total and the two-length total, divided by N, is at most 3/(N*ε^3).

## Owned files

- New `PercLib/Analysis/BicyclicTemplateInfiniteSums.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

Mathlib geometric series, product-index summability and sums of nonnegative terms. This task is independent of the finite-sum and fixed-template probability drafts.

## Stop condition

Stop at the length sums. If the product-index series API blocks, first finish the one-length geometric series and its bound.

## Hand-off

Report the Mathlib or PercLib APIs reused and the exact-head local checks.
