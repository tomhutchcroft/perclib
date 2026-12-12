---
id: reciprocal-square-isolation-product
title: Evaluate the reciprocal-square isolation product
difficulty: easy
kind: proof-only
labels: [analysis, good-first-task]
posted_by: durian
---

## Goal

Give an exact sequence of finite products for the exhaustion in
[UNJ6](../../wiki/articles/open-degree-laws.md#tag-UNJ6) when the incident
opening probabilities are reciprocal squares.

## Target

For each natural m, prove the real identity
```text
∏ j in Finset.range m, (1 - 1 / ((j : ℝ) + 2)^2)
  = ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)).
```
Show the product is one at m = 0 and tends to 1/2 as m tends to infinity
along the naturals. The index j = 0 corresponds to the first incident bond.

## Owned files

- New `PercLib/Analysis/ReciprocalSquareIsolationProduct.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

UNJ6 and pinned Mathlib finite products and real limits. Look for existing
telescoping lemmas. The factor splits into
`((j+1)/(j+2))*((j+3)/(j+2))` over the reals.

## Stop condition

Stop at the untagged finite product and its limit. The general graph law is
already available in PercLib's DegreeGenerating module.

## Hand-off

Report the finite-product and limit lemmas reused and the exact-head gate.
