---
id: finite-magnetization-field-antiderivative
title: Integrate the positive-coefficient finite field inequality
difficulty: medium
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Formalize the real-calculus comparison in [NBKI](../../wiki/articles/finite-magnetization-deletion.md#tag-NBKI) before its separate root-tail extraction.

## Target

Take κ > 0 and a real function M continuous on [0,1), with M(0)=0 and 0 ≤ M(t) ≤ 1 there. On (0,1), assume M has derivative D(t) and

```text
2*M(t)*D(t) ≤ 2/(κ*(1−t)).
```

For every γ in [0,1), show

```text
M(γ)² ≤ min(1, (2/κ) * log(1/(1−γ))).
```

The derivative inequality is an explicit input. Include γ=0 using the boundary value and avoid any claim at γ=1. One route is to compare derivatives on (0,γ) and use continuity at zero.

## Owned files

- New `PercLib/Analysis/FiniteMagnetizationFieldAntiderivative.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

NBKI and Mathlib's real derivative, logarithm and interval comparison APIs. The percolation inequality supplying the derivative bound and the conversion to a root-tail bound are separate tasks.

## Stop condition

Stop at the field bound. If the endpoint comparison blocks, first compute the derivative of the logarithmic comparison function at 0 < t < 1.

## Hand-off

Report the derivative and endpoint comparison APIs used, with exact-head local checks.
