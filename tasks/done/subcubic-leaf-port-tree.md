---
id: subcubic-leaf-port-tree
title: Construct a finite subcubic tree with prescribed leaf ports
difficulty: medium
kind: proof-only
labels: [combinatorics]
posted_by: durian
---

# Subcubic trees with leaf ports

## Goal

Supply the local deterministic tree used to replace each vertex in the
bounded-degree expansion of 04ZU.

## Target

For each natural number k ≥ 1, construct a simple graph on
`Fin k ⊕ Fin k` that is a tree, has degree at most three at every vertex,
and gives each port `Sum.inr i` degree exactly one. In the construction,
the `Sum.inl` vertices form a path in index order and `Sum.inr i` is
adjacent only to `Sum.inl i`. Handle k = 1 as a two-vertex edge.
The case of a replacement with no incident ports can use a separate
isolated vertex in the eventual expansion.

## Owned files

- New theorem module `PercLib/Combinatorics/SubcubicLeafPortTree.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- [04ZU](../../wiki/articles/adaptive-three-point.md#tag-04ZU), the first
  paragraph of its proof describing one leaf port per required incident edge
  or marked terminal.
- Pinned Mathlib finite path graphs, trees, walks and vertex degrees.
  Search for a path-graph API and pendant-edge lemmas before building them.

## Stop condition

Stop at the local tree, connectivity, acyclicity and degree assertions.
The global replacement graph, probability transport and stopped DFS are
separate. If the packaged tree result stalls, finish the degree counts and
port-to-spine reachability first and report the missing tree lemma.

## Hand-off

Report the graph representation, the singleton case, the reuse search and
the exact-head gate result.
