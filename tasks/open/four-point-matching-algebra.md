---
id: four-point-matching-algebra
title: Derive the four-point conditional matching bound
difficulty: medium
kind: proof-only
labels: [analysis, multipoint]
posted_by: durian
---

## Goal

Prove the numerical reduction in [2GTM](../../wiki/articles/multipoint-trees.md#tag-2GTM), with the higher-order probability inequality passed in explicitly.

## Target

Take nonnegative real u, six nonnegative pair values aᵢⱼ (1 ≤ i < j ≤ 4), and four nonnegative triple values bᵢⱼₖ (1 ≤ i < j < k ≤ 4). Assume each bᵢⱼₖ² ≤ 8 aᵢⱼ aᵢₖ aⱼₖ. For each of the six unordered pairs {i,j}, put Pᵢⱼ = aᵢⱼ bᵢₖₗ bⱼₖₗ, where {k,l} is the complementary pair and subscripts within each value are sorted. Assume u² ≤ 108 times the maximum of these six Pᵢⱼ.

Show that u⁴ is at most 746496 times the product of the six aᵢⱼ times max(a₁₂a₃₄, a₁₃a₂₄, a₁₄a₂₃). Derive the version replacing that maximum by the sum of its three nonnegative terms. Zero pair or triple values must be allowed. Use explicit finite inputs and keep the assumed bound visible in the theorem.

## Owned files

- New `PercLib/Analysis/FourPointMatchingAlgebra.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

2GTM and Mathlib's real-order, finite maximum and product APIs. The source's three- and four-point inequalities are numerical hypotheses, so no probability module is required.

## Stop condition

Stop at the two conditional algebraic bounds. If the six-pair maximum blocks, first prove the square bound for the 12 pair and identify the product of its six pair values.

## Hand-off

Report the exact input inequalities, the maximum API used, and the exact-head local checks.
