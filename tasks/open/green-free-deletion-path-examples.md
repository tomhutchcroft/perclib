---
id: green-free-deletion-path-examples
title: Check signed green-free deletion on the one- and two-edge paths
difficulty: easy
kind: proof-only
labels: [finite-graphs, probability]
posted_by: durian
---

## Goal

Verify the two scalar examples in [G9X2](../../wiki/articles/finite-magnetization-deletion.md#tag-G9X2). They show a negative deletion loss and a nonnegative gap to the proposed upper bound.

## Target

For real p, q and γ in [0,1], use the explicit probabilities from the source as inputs.

- For a single edge with opening probability p and removal of its other endpoint, show that the full probability (1−γ)(1−pγ) minus the deleted probability 1−γ equals −pγ(1−γ). Show it is strictly negative for p>0 and 0<γ<1.
- For the path x–z–y with opening probabilities p and q, delete z. The full green-free connection probability is pq(1−γ)^3 and the deleted probability is zero. Show that the stated upper-bound term p(1−γ)^2(1−qγ)q minus that loss equals pqγ(1−q)(1−γ)^2, hence is nonnegative.

Expose the polynomial identities separately from the sign corollaries.

## Owned files

- New `PercLib/Analysis/GreenFreeDeletionPathExamples.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

G9X2 and Mathlib real arithmetic. The displayed probabilities are input expressions, so no graph probability or conditioning theorem is needed.

## Stop condition

Stop at the scalar identities and signs. If sign automation blocks, isolate nonnegativity of each factor before working on the product.

## Hand-off

Report the two examples separately and give the exact-head local checks.
