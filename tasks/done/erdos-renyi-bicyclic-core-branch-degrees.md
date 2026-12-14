---
id: erdos-renyi-bicyclic-core-branch-degrees
title: Classify the branch degrees of a finite bicyclic core
difficulty: medium
kind: proof-only
labels: [finite-graphs, combinatorics]
posted_by: durian
---

## Goal

Formalize a separate step in [EMO3](../../wiki/articles/finite-subcritical-clusters.md#tag-EMO3).

## Target

Let G be a simple graph on a finite vertex type with v vertices and e edges, with e = v + 1 and every vertex of degree at least two. Prove that the sum of the natural excesses degree(x) − 2 is two. Deduce the following exhaustive alternatives: exactly one vertex has degree four and every other vertex has degree two, or exactly two distinct vertices have degree three and every other vertex has degree two. Use the finiteness and decidability instances needed to count and enumerate edges and degrees. The degree argument does not require connectedness.

## Owned files

- New `PercLib/Combinatorics/BicyclicCoreBranchDegrees.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

The Mathlib degree-sum identity and finite sums. The signed degree-excess computations in PercLib.Combinatorics.ForestBranching give a related forest case. No probability, Prüfer encoding or core construction is needed.

## Stop condition

Stop before leaf pruning or degree-two suppression. If extracting the two cases blocks, first finish the excess-sum identity and the upper bound of four on each vertex degree.

## Hand-off

Report the Mathlib or PercLib APIs reused and the exact-head local checks.
