---
id: erdos-renyi-small-tree-component-counts
title: Evaluate the two- and three-vertex tree component counts
difficulty: easy
kind: proof-only
labels: [combinatorics, probability, good-first-task]
posted_by: durian
---

## Goal

Discharge the finite labelled-tree factors in
[P1F1](../../wiki/articles/finite-subcritical-clusters.md#tag-P1F1)
for sizes two and three.

## Target

Show that the types of simple graphs that are trees on `Fin 2` and on
`Fin 3` have natural cardinalities one and three respectively. On three
vertices, classify the trees by their unique missing edge.

Use the integrated Erdős–Rényi support-probability theorem to specialize to
a fixed vertex set of cardinality two or three. For N ≥ j and 0 < p < 1,
with q = 1−p, the fixed-set probabilities are
`p*q^(2*(N−2))` at j=2 and `3*p^2*q^(3*(N−3)+1)` at j=3.
Retain the common off-diagonal bond profile of that theorem. The formulas
include the case N=j.

## Owned files

- New `PercLib/Models/ErdosRenyi/SmallTreeComponentCounts.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

`PercLib/Models/ErdosRenyi/TreeComponentMoments.lean`, in particular
`erdosRenyi_tree_component_support_probability`, and pinned Mathlib's graph,
finite type and arithmetic APIs. Search for existing small graph enumeration
and tree edge-count lemmas before writing helpers.

## Stop condition

Stop at the untagged cardinalities and their probability corollaries.
General labelled tree enumeration and the variance bounds are separate.

## Hand-off

Report the graph classification or counting API reused, the support
probability specialization and the exact-head gate.
