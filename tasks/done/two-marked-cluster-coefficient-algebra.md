---
id: two-marked-cluster-coefficient-algebra
title: Derive the finite two-marked-cluster coefficient from its numerical bounds
difficulty: medium
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Isolate the finite sum and positive-part steps in [CHWM](../../wiki/articles/finite-magnetization-deletion.md#tag-CHWM). Use the numerical estimates as hypotheses so the calculation is independent of the probabilistic proof.

## Target

Let V be finite, T a nonnegative real kernel on V, e and f two distinct vertices, and M and η nonnegative reals. Let b = max(1−η,0). Let E and F be nonnegative reals with E ≥ M(1−η) and F ≥ M(1−η). Take real A and R : V → ℝ satisfying:

- for every y, R(y) ≤ M times the sum over w of T(e,w) T(w,y);
- the sum over y,w of T(e,w) T(w,y) T(f,y) is at most η;
- A ≥ E F − M times the sum over y of T(f,y) R(y).

Prove A ≥ M²(b²−η). The orientation of the y,f factor in the second premise is written to match the product in the third premise. In the CHWM application the connection kernel is symmetric and the sum is T³(e,f).

Also show the final scalar step. For a natural m ≥ 1 and real 0 ≤ p < 1, if B ≥ choose(m,2) p² (1−p)^(m−2) A, conclude B ≥ choose(m,2) p² (1−p)^(m−2) M²(b²−η). Include m = 1 and allow η ≥ 1 in both statements.

## Owned files

- New `PercLib/Analysis/TwoMarkedClusterCoefficientAlgebra.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

CHWM and Mathlib's finite sums, order and powers. The kernel and the lower and upper bounds are numerical inputs. No graph, Bernoulli or BK proof is required.

## Stop condition

Stop at the two conditional bounds. If the double-sum normalization blocks, first derive the two positive-part lower bounds and their product.

## Hand-off

Report the hypotheses, the finite-sum and sign APIs reused, and the exact-head local checks.
