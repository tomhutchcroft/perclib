---
id: k4-half-root-cluster-size-law
title: Compute the root-cluster size law of K4 at one half
difficulty: medium
kind: proof-only
labels: [finite-graphs, probability]
posted_by: durian
---

## Goal

Formalize the four cluster-size probabilities used in [EHH4](../../wiki/articles/finite-magnetization-deletion.md#tag-EHH4), a finite check independent of the magnetization coefficient inequality.

## Target

On the complete graph on Fin 4 at open-bond probability 1/2, use the existing finite Bernoulli law and the cluster of vertex 0. Show that the probabilities of sizes 1, 2, 3 and 4 are respectively 4/32, 3/32, 6/32 and 19/32. The source counts size one by closing three incident bonds, size two by choosing the second vertex and enforcing its one open internal and four closed boundary bonds, and size three by a connected triangle and three closed boundary bonds. Size four is the complement. Use the existing Mathlib or PercLib finite probability representation and state the four equalities directly.

## Owned files

- New `PercLib/Models/ErdosRenyi/K4HalfClusterSizeLaw.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

EHH4 and the existing complete-graph product law and cluster APIs. The tree-component moment module may supply reusable fixed-open and fixed-closed edge probability lemmas. This task is independent of any work on bicyclic cores or fixed-template embeddings.

## Stop condition

Stop at the four probabilities. If the triangle connectivity computation blocks, first prove the size-one and size-two probabilities and report the missing API or counting lemma.

## Hand-off

Report the cylinder and finite counting APIs reused and the exact-head local checks.
