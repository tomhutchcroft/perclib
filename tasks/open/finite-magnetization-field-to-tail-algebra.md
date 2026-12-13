---
id: finite-magnetization-field-to-tail-algebra
title: Extract the root-tail bound from the finite field estimate
difficulty: easy
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Formalize the numerical extraction in [NBKI](../../wiki/articles/finite-magnetization-deletion.md#tag-NBKI) at field 1/k, assuming the field estimate itself.

## Target

For natural k ≥ 2, prove log(1/(1−1/k)) ≤ 2/k, with the divisions and logarithm taken over the reals. Next take real κ > 0, 0 ≤ M, and 0 ≤ Q ≤ 1, and assume

```text
(1−exp(−1)) * Q ≤ M
M² ≤ (2/κ) * log(1/(1−1/k)).
```

Show Q ≤ min(1, 2 / ((1−exp(−1)) * sqrt(κ*k))). Keep the logarithmic estimate and tail extraction as separate statements. The field value M and the tail probability Q are explicit numerical inputs.

## Owned files

- New `PercLib/Analysis/FiniteMagnetizationFieldToTailAlgebra.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

NBKI and Mathlib's real logarithm, exponential, square root and order APIs. The differential inequality and the graph marking comparison are separate tasks.

## Stop condition

Stop at the conditional root-tail bound. If the square-root comparison blocks, first prove the logarithmic inequality and derive M² ≤ 4/(κ*k).

## Hand-off

Report the logarithm and square-root inequalities reused and the exact-head local checks.
