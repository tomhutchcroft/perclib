---
id: erdos-renyi-bicyclic-length-sums
title: Bound the finite length sums for bicyclic templates
difficulty: easy
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Formalize the geometric-sum estimate with a finite length cutoff. The source is [EMO3](../../wiki/articles/finite-subcritical-clusters.md#tag-EMO3).

## Target

For reals 0 < ε ≤ 1, c = 1 - ε and natural L, let S = ∑ i in range L, c^(i+1). Prove 0 ≤ S ≤ 1/ε. Show that summing c^(i+j+2) over two copies of range L equals S² and summing c^(i+j+k+3) over three copies equals S³. Deduce 2*S³ + S² ≤ 3/ε³, and the finite template sum bound after multiplication by 1/N for real N > 0. Include L = 0 and ε = 1.

## Owned files

- New `PercLib/Analysis/BicyclicTemplateLengthSums.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

EMO3 and Mathlib finite geometric sums and ordered-field inequalities. This task is independent of the fixed-template probability task.

## Stop condition

Stop at the finite arithmetic bound. If the product-sum API blocks, first isolate the bound on S using the finite geometric sum.

## Hand-off

Report the Mathlib or PercLib APIs reused and the exact-head local checks.
