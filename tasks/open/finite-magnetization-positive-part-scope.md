---
id: finite-magnetization-positive-part-scope
title: Check the range of the finite magnetization coefficient
difficulty: easy
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Formalize the coefficient range statements in [60X1](../../wiki/articles/finite-magnetization-deletion.md#tag-60X1) as algebraic lemmas independent of the finite-graph differential inequality.

## Target

For natural m ≥ 1, real 0 ≤ p < 1 and real η ≥ 0, work with the local real expression

```text
κ = m*p * (choose(m,2)*p^2*(1-p)^(m-2)*(max(1-η,0)^2-η) - p - η).
```

Show that for η ≤ 1 the expression equals the one obtained with (1−η)² in place of max(1−η,0)². For η ≥ 1, show κ ≤ 0. Deduce that for M, χγ ≥ 0 the inequality M ≥ κ M² χγ holds in that regime. Include η = 1, p = 0 and m = 1. Keep the coefficient comparison and the resulting trivial inequality as separate statements and use natural subtraction in the exponent.

## Owned files

- New `PercLib/Analysis/FiniteMagnetizationPositivePartScope.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

60X1 and Mathlib's real order, powers, positive-part and binomial APIs. This is the symbolic finite coefficient check. The K4 evaluation, the marked-cluster bound and all probability statements are separate tasks.

## Stop condition

Stop at the coefficient range and sign consequences. If the nonpositive case blocks, first show max(1−η,0)=0 and isolate nonnegativity of the binomial factor.

## Hand-off

Report the exact range hypotheses, the APIs used, and the exact-head local checks.
