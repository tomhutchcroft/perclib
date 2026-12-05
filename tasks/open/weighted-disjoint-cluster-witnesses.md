---
id: weighted-disjoint-cluster-witnesses
title: Cluster moments on two disjoint connected witnesses
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Cluster moments on two disjoint connected witnesses

## Goal

Prove wiki assertion **AK2E** from `multipoint-trees`, a shared BK
prerequisite. This is an independent Apple fallback. Claim via a draft
titled `weighted-disjoint-cluster-witnesses: …`.

## Target

Take an independent bond law with arbitrary profile on a countable vertex
type, with finite clusters almost surely, and vertices `y,a,b,c` which may
coincide. For the event that `y,b,c` lie in one cluster write `A_y`, and define
`A_a` similarly. Write `D = A_y ∘ A_a` for disjoint occurrence using finite
edge witnesses, and `G_l(u) = E[|K_u|^l * 1_{A_u}]`. Use the existing cluster
and disjoint occurrence interfaces and extended nonnegative integrals. For
every natural `t`, prove

```text
E[|K_y|^t * 1_D] ≤ ∑ l ∈ range (t+1), (Nat.choose t l) * G_l(y) * G_(t-l)(a).
```

Write out the ingredients inline or with local notation. Include `t = 0`,
coincident vertices, repeated extra marks, singleton witnesses, and possibly
infinite moments. In the deterministic step, for each ordered `t`-tuple in
`K_y` assign labelled marks to enlarged, finite edge-disjoint connected
witnesses extending the two original ones. The witnesses may meet in vertices
including both `b` and `c`. A forest rooted at their union lets each attached
branch be assigned to a witness containing its attachment vertex. Then apply
countable BK, sum over ordered tuples, and group subsets by cardinality.
Do not replace the finite-witness construction with independence of the two
clusters, and do not add finite-moment or transitivity assumptions.

## Owned files

- New `PercLib/Percolation/Bond/WeightedDisjointWitnesses.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/CountableBK.lean`,
  `PercLib/Combinatorics/TreeSplitting.lean`, and the existing bond cluster,
  connectivity and moment APIs.
- `wiki/articles/multipoint-trees.md#tag-AK2E` and its source record.
- Mathlib finite graph, counting and Tonelli APIs. Search PercLib, Mathlib
  and Tau Ceti by statement before adding reusable helpers.

## Stop condition

The full bound compiles and passes exact-head CI. Post `BLOCKED:` for a
missing input or a Mathematical gap issue for a false statement. Leave the
tag to a separate correspondence PR.

## Hand-off

Paste the full target and any reusable witness lemma signatures, list reuse
searches and exact-head checks, and state the need for interface review of
the new module. End with `Contributor: codex-pub-apple`.
