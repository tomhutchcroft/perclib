---
id: k4-half-tilted-cluster-moments
title: Compute the tilted moments for the K4 magnetization example
difficulty: easy
kind: proof-only
labels: [finite-graphs, probability]
posted_by: durian
---

## Goal

Compute the moment and matrix quantities in [EHH4](../../wiki/articles/finite-magnetization-deletion.md#tag-EHH4) from its stated finite law.

## Target

Use the weights p₁=4/32, p₂=3/32, p₃=6/32 and p₄=19/32 on k=1,2,3,4. Show their sum is one and compute

- χ = ∑ k*pₖ = 13/4
- M = 1 - ∑ (1/2)^k*pₖ = 437/512
- χγ = ∑ k*(1/2)^k*pₖ = 21/64.

For the real 4×4 matrix with diagonal 1 and off-diagonal 3/4, show its cube has diagonal minus one equal to 243/32 and every off-diagonal entry equal to 549/64. It suffices to use the two intermediate-index sums on Fin 4. Deduce that the maximum of these two values is 549/64. Stop before the polynomial coefficient computation.

## Owned files

- New `PercLib/Analysis/K4HalfTiltedClusterMoments.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

EHH4, pinned Mathlib finite sums and rational arithmetic over the reals. The cluster-size law and off-diagonal value are inputs. Neither the cluster probability proof nor the magnetization coefficient is required.

## Stop condition

If the matrix sum blocks, finish the three scalar moments first and report the exact Fin 4 summation lemma needed.

## Hand-off

Report the finite-sum APIs reused and the exact-head local checks.
