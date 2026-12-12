---
id: erdos-renyi-tree-component-zero-bound
title: Bound the chance of seeing no tree component of the selected sizes
difficulty: medium
kind: proof-only
labels: [probability]
posted_by: durian
---

## Goal

Prove the no-component conclusion in
[P1F1](../../wiki/articles/finite-subcritical-clusters.md#tag-P1F1)
from the integrated variance estimate.

## Target

Let the Erdős–Rényi graph on Fin N have a common off-diagonal opening
probability p, with N ≥ 2 and 0 < p ≤ 1/(N+1). Take a nonempty finite
family J of natural sizes with 1 ≤ j ≤ N for each j in J. Let X be the
sum of the existing `erdosRenyiTreeComponentCount j` over J.

Prove that the mean m of X is positive and that the real probability of
`X = 0` is at most `1 / m`. Separate the general second-moment step
using the implication `X = 0 → (X−m)^2 ≥ m^2` from the application of
`erdosRenyi_variance_tree_component_count_le_mean`.

## Owned files

- New `PercLib/Models/ErdosRenyi/TreeComponentZeroBound.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

Use the existing definitions and expectation and variance formulas in
`PercLib/Models/ErdosRenyi/TreeComponentMoments.lean`.
For positivity, choose a size in J and use the one-vertex case or exhibit
one tree on a support of that size. The pinned Mathlib star graph gives a
witness without a full labelled-tree count. Search Mathlib's second-moment
and Chebyshev APIs before adding an auxiliary lemma.

## Stop condition

Stop at the untagged no-component bound. General labelled tree enumeration
belongs to the separate Prüfer card. If support positivity blocks the
application, report the exact missing lemma and first complete the general
positive-mean second-moment step.

## Hand-off

Record the positive-mean witness, the variance lemma reused and the
exact-head gate result.
