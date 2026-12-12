---
id: erdos-renyi-fixed-template-upper-bound
title: Bound occurrence of a fixed simple graph in a complete random graph
difficulty: medium
kind: proof-only
labels: [finite-graphs, probability]
posted_by: durian
---

## Goal

Formalize the fixed-template counting step independently of the classification of bicyclic cores. The source is [EMO3](../../wiki/articles/finite-subcritical-clusters.md#tag-EMO3).

## Target

Let H be a simple graph on Fin v, with m edges. An occurrence in a bond configuration on the complete graph on Fin N is an injective vertex map e from Fin v to Fin N such that every edge of H maps to an open edge. Under the complete-graph Bernoulli law at p in [0,1], prove that a fixed embedding has occurrence probability p^m, and the event of some embedding occurring has probability at most N^v * p^m. Express the event with an existential and impose no closed-edge condition. Include v > N and the edgeless case.

## Owned files

- New `PercLib/Models/ErdosRenyi/FixedTemplateUpperBound.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

EMO3 and PercLib.Models.ErdosRenyi.TreeComponentMoments, finite Bernoulli edge cylinders, and finite union and embedding APIs. No Prüfer input is needed.

## Stop condition

Stop at the fixed-template bound. If the cylinder API blocks, first show the vertex embedding induces an injection on unordered edges and preserves the number of prescribed edges.

## Hand-off

Report the Mathlib or PercLib APIs reused and the exact-head local checks.
