---
id: root-mark-double-connection-split
title: Isolate the root-mark contribution to a double connection
difficulty: medium
kind: proof-only
labels: [probability]
posted_by: durian
---

## Goal

Formalize the probability decomposition used in
[E7N9](../../wiki/articles/sharp-supercritical-field.md#tag-E7N9).

## Target

Work in an arbitrary probability space with measurable events A, B, D. A is
the root-mark event, B is connection to a mark at another vertex, and D is
double connection. Assume A and B are independent and `D ∩ A = B ∩ A`.
Write `γ = μ.real A`, `M = μ.real (A ∪ B)`, and assume `γ < 1`.

Prove that `μ.real (D ∩ A) = γ * (M - γ) / (1 - γ)`. Deduce
`μ.real D = γ * (M - γ) / (1 - γ) + (1 - γ) * q`, where
`q = μ.real (D ∩ Aᶜ) / μ.real Aᶜ`. Prove the first contribution is zero
when `M = γ`. Keep the case `γ = 0`.

## Owned files

- New `PercLib/Probability/RootMarkDoubleConnectionSplit.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

E7N9 and the pinned Mathlib APIs for independence, union, complement and
real-valued probability. Search for existing lemmas before adding helpers.

## Stop condition

Stop at the untagged event decomposition. The identification of bond-graph
events with A, B and D and the percolation inequalities are separate work.

## Hand-off

Report the probability API reused, the zero-contribution case and the exact-head gate.
