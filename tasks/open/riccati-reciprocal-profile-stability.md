---
id: riccati-reciprocal-profile-stability
title: Bound the difference of two corrected Riccati profiles
difficulty: easy
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Quantify the sensitivity of the normalized tail denominator. The source is [K58A](../../wiki/articles/marginal-ode.md#tag-K58A).

## Target

For real x, y and η with 0 < η, η ≤ 1 - x and η ≤ 1 - y, show 1/(1-x) - 1/(1-y) = (x-y)/((1-x)*(1-y)) and |1/(1-x) - 1/(1-y)| ≤ |x-y|/η². Deduce the corresponding absolute difference bound for the profiles multiplied by the same real scalar B, with bound |B|*|x-y|/η². Include x = y and B = 0.

## Owned files

- New `PercLib/Analysis/RiccatiReciprocalProfileStability.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

K58A and Mathlib ordered field and absolute-value APIs. This task is independent of the other Riccati drafts.

## Stop condition

Stop at the scalar identities and estimates. If the division comparison blocks, first obtain the positive denominator product bound η² ≤ (1-x)*(1-y).

## Hand-off

Report the Mathlib or PercLib APIs reused and the exact-head local checks.
