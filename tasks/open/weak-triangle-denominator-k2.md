---
id: weak-triangle-denominator-k2
title: Verify the weakened threshold denominator on the single edge
difficulty: medium
kind: proof-only
labels: [finite-graphs, algebra]
posted_by: durian
---

## Goal

Formalize the scalar check in [UQEG](../../wiki/articles/finite-subcritical-clusters.md#tag-UQEG)
for the single-edge complete graph.

## Target

On the real interval `0 ≤ p ≤ 1/10`, the cube of the two-point matrix with
diagonal 1 and off-diagonal `p` has entries `1 + 3*p^2` on the diagonal and
`3*p + p^3` off the diagonal. Show the diagonal entry is at most
`1 + (1+p)^3/2` and the off-diagonal entry is at most `(1+p)^3/2`.
It is enough to state the two entry formulas as the finite sums over
the two intermediate indices in `Fin 2`.

Then take `H = 11/10`, `h = H⁻¹`, `a = H^3/2`, `c = 1-a`, and
`D₀ = 1-a*h/c` as real local expressions. Verify `1 < H < 2`,
`a = 1331/2000 < 1`, `D₀ = -541/669 < 0`, and
`(1-h)/D₀ = -669/5951 < 1/10`.

## Owned files

- New `PercLib/Analysis/SingleEdgeThresholdDenominator.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

UQEG and its complete-graph calculation via
[R2Y7](../../wiki/articles/finite-graph-criticality.md#tag-R2Y7).
Use the pinned finite-sum and ordered-ring APIs.

## Stop condition

Stop at the untagged two-entry computation and rational obstruction. Leave
the general sharp-threshold theorem and any statement corrections separate.

## Hand-off

Report the two matrix entries checked, the negative denominator and the
exact-head gate result.
