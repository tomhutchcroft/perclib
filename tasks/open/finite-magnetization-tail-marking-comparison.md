---
id: finite-magnetization-tail-marking-comparison
title: Bound the marking probability of a finite cluster at field one over k
difficulty: easy
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Supply the numerical marking comparison used for the root-tail estimate in [NBKI](../../wiki/articles/finite-magnetization-deletion.md#tag-NBKI).

## Target

For natural k ≥ 2 and s ≥ k, show that

```text
1 - (1 - 1/k)^s ≥ 1 - exp(-1),
```

where 1/k and exp are real and the power has natural exponent. Then for a finite set S of natural sizes and nonnegative weights w(s), derive

```text
(1 - exp(-1)) * Σ_(s∈S, k≤s) w(s)
  ≤ Σ_(s∈S) w(s) * (1 - (1 - 1/k)^s).
```

Keep the pointwise marking estimate and the finite sum comparison separate. Include s=k, and allow finite size sets with no size reaching k.

## Owned files

- New `PercLib/Analysis/FiniteMagnetizationTailMarkingComparison.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

NBKI and Mathlib's real exponential, natural power and finite-sum inequalities. The weights are inputs and no percolation law or field integration theorem is needed.

## Stop condition

Stop at the two numerical comparisons. If the weighted sum blocks, first obtain the pointwise estimate using the exponential bound on (1−1/k)^s.

## Hand-off

Report the real-exponential and finite-sum APIs used and the exact-head local checks.
