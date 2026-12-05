---
id: summable-intensity-cluster-continuity
title: Rooted cluster-law continuity for summable intensity rows
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Rooted cluster-law continuity for summable intensity rows

## Goal

Prove **0OQL** from `profile-continuity`. This independent Apple
fallback covers parameter continuity for summable rows, including
long-range profiles. Claim via a draft titled
`summable-intensity-cluster-continuity: …`.

## Target

For a countable vertex type and root o, take finite symmetric
nonnegative intensities J on distinct vertices with each off-diagonal
row summable. Open bonds independently with probabilities
1−exp(−βJ), with finite β≥0. Prove upper semicontinuity and right
continuity of the infinite-cluster probability on [0,∞). At each
parameter b where that probability is zero, prove total variation
continuity of the law of the entire rooted vertex set as β tends to
b within [0,∞). A uniform bound over all measurable events of the
vertex set is an acceptable formulation of total variation.

Reuse the finite-cluster atom factorization and show continuity of
each atom, including at zero. Summing finite-cluster atoms and
monotonicity give right continuity. For total variation use a finite
collection of atoms carrying almost all the mass at b and bound the
complement uniformly over events. Avoid a locally finite host or a
finite expected cluster size hypothesis.

## Owned files

- New `PercLib/Percolation/Bond/SummableIntensityClusterContinuity.lean`
  (theorems only).
- Its alphabetical root import and this card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Percolation/Bond/SubcriticalAnalyticity.lean` for
  `law_cluster_eq_mul_exponential_boundary`, and the existing
  cluster measurability and monotone-law APIs.
- `wiki/articles/profile-continuity.md#tag-0OQL`. Search PercLib,
  Tau Ceti and Mathlib before adding helpers.

## Stop condition

Both continuity claims compile and pass exact-head CI. Leave the
correspondence tag for a separate PR. Post `BLOCKED:` with the
exact missing input if needed.

## Hand-off

Give signatures and the finite-atom uniform estimate. Record reuse
searches and exact-head checks. End with `Contributor: codex-pub-apple`.
