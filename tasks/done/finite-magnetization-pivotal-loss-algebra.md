---
id: finite-magnetization-pivotal-loss-algebra
title: Assemble the finite magnetization coefficient from the pivotal loss bounds
difficulty: easy
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Verify the final numerical combination in [60X1](../../wiki/articles/finite-magnetization-deletion.md#tag-60X1) with its pivotal decomposition and probability estimates kept as explicit inputs.

## Target

For natural m ≥ 1 and real 0 ≤ p < 1, take nonnegative real M, χγ and η, a real two-arm value L, and reals X₁, X₂ and X₃. Put b = max(1−η,0) and assume

```text
L ≥ choose(m,2) p² (1−p)^(m−2) M² (b²−η)
X₁ = m*p*χγ*L
X₂ ≤ m*p²*χγ*M²
X₃ ≤ m*p*η*χγ*M²
M ≥ X₁−X₂−X₃.
```

Show

```text
M ≥ (m*p * (choose(m,2) p² (1−p)^(m−2) (b²−η) − p − η)) * M² * χγ.
```

Use natural subtraction in the exponent. Allow the lower bound on L to be negative. Keep the displayed decomposition and all three contribution bounds explicit.

## Owned files

- New `PercLib/Analysis/FiniteMagnetizationPivotalLossAlgebra.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

60X1 and Mathlib finite arithmetic and order APIs. No graph, probability or BK theorem is needed. The symbolic coefficient sign and two-marked-cluster estimates have their own cards.

## Stop condition

Stop at the conditional numerical inequality. If the final normalization blocks, first prove the lower bound on X₁ by multiplying by the nonnegative m*p*χγ.

## Hand-off

Report the numerical bounds and the sign and normalization APIs used, with the exact-head local checks.
