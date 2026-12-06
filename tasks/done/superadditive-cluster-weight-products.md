---
id: superadditive-cluster-weight-products
title: Exponential bounds for products of superadditive cluster weights
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Exponential bounds for products of superadditive cluster weights

## Goal

Prove **1NYQ** from `finite-window-susceptibility` for finite independent
bond models. This is an independent Apple fallback. Claim via a draft
titled `superadditive-cluster-weight-products: …`.

## Target

On a finite nonempty vertex set of size `N`, use independent bonds with
arbitrary edge probabilities. Let `f` be nonnegative on sizes through
`N`, satisfy `f(0)=0`, and be superadditive when the sum of the two
sizes is at most `N`. Sum over distinct open components and write
`U_f = E[∑_C f(|C|)]`. Prove
`E[∏_C (1 + f(|C|))] ≤ ∑_{k=0}^N U_f^k/k! ≤ exp(U_f)`.

For `a>0` and `t≥0`, put `S_a = a⁻² * ∑_C |C|²` and
`R_a = a⁻¹ * max_C |C|`. Prove both comparisons in
`E[exp(t*S_a)] ≤ exp(E[∑_C (exp(t*|C|²/a²)-1)])
≤ exp(t * sqrt(E[S_a²]) * sqrt(E[exp(2*t*R_a²)]))`.

An ordered collection of `k` distinct components gives the coefficient
of order `k` after division by `k!`. Bound its expected weight by
`U_f^k` via induction simultaneously over induced subgraphs, including
the empty subgraph. Conditioning on a specific set being one component
only inspects its internal and boundary bonds; use the unconditioned
product law on the remaining bonds, without dividing by a zero event.
Use superadditivity for the induced-subgraph comparison.

## Owned files

- New `PercLib/Percolation/Bond/SuperadditiveClusterProducts.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Percolation/Bond/ClusterPartition.lean` and
  `PercLib/Percolation/Bond/ClusterCorrelation/RevealedCluster.lean`.
- Existing finite-window mass API for **YN7V** and its proof, plus
  `wiki/articles/finite-window-susceptibility.md#tag-1NYQ`.
- Mathlib's finite products, integration and exponential series.
  Search PercLib, Tau Ceti and Mathlib for reusable lemmas first.

## Stop condition

The product bound and both exponential comparisons compile and pass
exact-head CI. Leave the correspondence tag for a separate PR. Post
`BLOCKED:` with an exact missing input or a Mathematical gap issue if
the target needs a statement change.

## Hand-off

Give the main signatures and justify the conditioning step and
factorial normalization. Record reuse searches and exact-head validation.
End with `Contributor: codex-pub-apple`.
