---
id: k4-half-two-point-from-cluster-law
title: Recover the K4 two-point function from its root-cluster size law
difficulty: medium
kind: proof-only
labels: [finite-graphs, probability]
posted_by: durian
---

## Goal

Connect the cluster weights in [EHH4](../../wiki/articles/finite-magnetization-deletion.md#tag-EHH4) to the off-diagonal entry of its two-point matrix.

## Target

On the complete graph on Fin 4 at bond density 1/2 with root 0, assume that the four size-event probabilities for k=1,2,3,4 are 4/32, 3/32, 6/32 and 19/32 under the existing bond law. Prove that the real susceptibility at root 0 is 13/4. Deduce that for every distinct pair of vertices, the real two-point probability is 3/4. State the size probabilities as hypotheses so the result can be proved before the counting task lands.

## Owned files

- New `PercLib/Models/ErdosRenyi/K4HalfTwoPointFromClusterLaw.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

EHH4, the existing bond-law, cluster and susceptibility APIs, and `exists_tau_const_eq` from `PercLib.Percolation.Bond.FiniteTriangle`. Use finite expectation on the four cluster-size events and the existing complete-graph two-point formula. The matrix cube and coefficient arithmetic are separate tasks.

## Stop condition

Stop at susceptibility and the two-point entry. If the susceptibility-to-integral API blocks, first prove the expected real cluster size is 13/4 from the four size events and report the exact remaining lemma.

## Hand-off

Report the finite partition and complete-graph APIs reused and the exact-head local checks.
