---
id: erdos-renyi-bicyclic-leaf-pruning
title: Prune leaves from a connected finite graph of cycle rank two
difficulty: hard
kind: proof-only
labels: [finite-graphs, combinatorics]
posted_by: durian
---

## Goal

Formalize the leaf-pruning step in [EMO3](../../wiki/articles/finite-subcritical-clusters.md#tag-EMO3), which supplies the minimum-degree-two core for the separate branch-degree classification.

## Target

Let G be a finite connected simple graph with e = v + 1, where e is its number of edges and v its number of vertices. First show that deleting a degree-one vertex leaves a connected induced graph and removes exactly one edge and one vertex. Then show that there is a nonempty finite vertex subset S such that the graph induced by G on S is connected, has one more edge than vertices, and every vertex has degree at least two in that induced graph. Use the subtype on S and the finiteness and decidability instances needed to count induced edges and degrees. The graph may already have minimum degree two, in which case S can be the whole vertex set.

## Owned files

- New `PercLib/Combinatorics/BicyclicLeafPruning.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

EMO3, Mathlib's induced-graph, connectivity and finite edge-set APIs, and existing PercLib lemmas on deleting leaves. The degree classification and the probability bound are separate tasks and are unnecessary here.

## Stop condition

Stop at existence of the induced core. If the recursion through induced subtypes blocks, first finish the one-step connectedness and edge-count statements. Leave degree-two suppression and template classification to later work.

## Hand-off

Report the edge-count and connectedness APIs used, how the vertex count decreases, and the exact-head local checks.
