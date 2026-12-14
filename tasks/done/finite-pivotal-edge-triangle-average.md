---
id: finite-pivotal-edge-triangle-average
title: Average the oriented-edge triangle sum in the pivotal loss
difficulty: medium
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Formalize the finite averaging step for the third contribution in [60X1](../../wiki/articles/finite-magnetization-deletion.md#tag-60X1), keeping the constancy supplied by transitivity as an explicit input.

## Target

Let V be a finite nonempty vertex type, E a finite set of ordered pairs of distinct vertices, and T a real kernel on V. Write

```text
F(y) = Σ_(u,v)∈E Σ_w T(y,u) T(v,w) T(w,y)
K₃(v,u) = Σ_w Σ_y T(v,w) T(w,y) T(y,u).
```

Show Σ_y F(y) = Σ_(u,v)∈E K₃(v,u). Assume F is constant, E has cardinality m * card(V), and K₃(v,u) ≤ η for each (u,v) in E. Prove F(y) ≤ m*η for every y.

For a nonnegative real weight W on V, deduce Σ_y W(y) F(y) ≤ m*η * Σ_y W(y). The orientation above is fixed. For a symmetric connection kernel, K₃(v,u) also equals K₃(u,v). No symmetry, transitivity theorem, or probability theorem is needed for this numerical task.

## Owned files

- New `PercLib/Analysis/FinitePivotalEdgeTriangleAverage.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

60X1 and Mathlib's finite sums and real order APIs. The probability estimate supplying the weights and the final pivotal-loss combination are separate tasks.

## Stop condition

Stop at the identity and the two averaging bounds. If the constant-sum step blocks, first establish the orientation-preserving rearrangement of the three finite sums.

## Hand-off

Report the finite-sum APIs, the role of nonemptiness and the exact-head local checks.
