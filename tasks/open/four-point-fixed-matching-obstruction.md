---
id: four-point-fixed-matching-obstruction
title: Check the scalar obstruction to a fixed four-point matching
difficulty: easy
kind: proof-only
labels: [analysis, multipoint]
posted_by: durian
---

## Goal

Verify the counterexample calculation in [2GTM](../../wiki/articles/multipoint-trees.md#tag-2GTM) that rules out replacing the maximum over matchings by the prescribed matching 13|24.

## Target

For 0 < q < 1, take the scalar values of the source example: four-point value q, a₁₂ = a₃₄ = 1, the four cross-pair values q, and all four triple values q. Show that the product D of the six pair values is q⁴, the prescribed weight a₁₃ a₂₄ is q², and the maximum of the three matching weights is one. Show that the maximum over the six partition products Pᵢⱼ = aᵢⱼ bᵢₖₗ bⱼₖₗ (where {k,l} complements {i,j}) is q². In particular the numerical premise q² ≤ 108 times that maximum holds.

Then prove that for every real C ≥ 0 there exists 0 < q < 1 with q⁴ > C q⁶. Equivalently, the four-point fourth power exceeds C times D times the prescribed weight on that example. Keep the evaluations and the existence statement separate.

## Owned files

- New `PercLib/Analysis/FourPointFixedMatchingObstruction.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

2GTM and Mathlib's real order, powers and maxima. The displayed pair, triple and four-point values are inputs. No graph probability theorem or use of the conditional matching bound is required.

## Stop condition

Stop at the displayed scalar evaluations and the failure for an arbitrary nonnegative constant. If choosing q blocks, use an explicit small positive reciprocal and first reduce the strict inequality to C q² < 1.

## Hand-off

Report the formula for the chosen q and the exact-head local checks.
