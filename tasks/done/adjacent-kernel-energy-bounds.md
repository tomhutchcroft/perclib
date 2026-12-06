---
id: adjacent-kernel-energy-bounds
title: Spatial energy bounds from adjacent walk kernels
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Spatial energy bounds from adjacent walk kernels

## Goal

Prove **05B3** from `iic-random-walk`. The results concern deterministic
connected locally finite simple graphs and are independent of the IIC
construction. This is an Apple fallback. Claim via a draft titled
`adjacent-kernel-energy-bounds: …`.

## Target

Use an infinite connected locally finite simple graph with unit edge
conductances, root `o`, degree measure `π`, intrinsic ball `B(r)` and
degree volume `V(r) = ∑ x ∈ B(r), π(x)`. Let `P` be ordinary simple random
walk, `Q=(I+P)/2` its lazy counterpart, and `q_n(o,y)` and
`q̂_n(o,y)` the transition probabilities divided by `π(y)`.
For `n ≥ 1`, put `m=floor(n/2)`, `A=q_(2m)(o,o)`,
`f(y)=(q_n(o,y)+q_(n+1)(o,y))/2` and `Â=q̂_n(o,o)`.
Write `E(f)=∑_{unordered edges {x,y}} (f(x)-f(y))²`. Prove:

- `q_(2*ceil(n/2))(o,o)/2 ≤ f(o) ≤ A` and `E(f) ≤ A/(n+1)`.
- For every natural `r`, the ordinary walk's probability of being in
  `B(r)` at time `n` is at most
  `2*V(r)*(A + sqrt(r*A/(n+1)))`.
- For the lazy walk that probability is at most
  `V(r)*(Â + sqrt(2*r*Â/(n+1)))`.

Use kernel recurrences or an equivalent existing graph walk representation.
Work with finite-support columns for fixed times or justify the operator
identities on the degree-weighted Hilbert space. The spectral estimate may
be replaced by a finite-sum proof with the same constants. Reuse the
shortest-path energy inequality and include bipartite graphs, odd times
and `r=0`. Do not assume nonnegative spectrum for `P`.

## Owned files

- New `PercLib/Probability/AdjacentKernelEnergy.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/LazyReturnKernel.lean`, especially
  `sq_sub_le_dist_mul_energy` and its local finite-ball kernel identities.
- `wiki/articles/iic-random-walk.md#tag-05B3` and its source record.
- Mathlib graph walks, finite sums and operator APIs. Search PercLib,
  Mathlib and Tau Ceti by statement before adding helpers.

## Stop condition

The diagonal, energy and two spatial bounds compile and pass exact-head
CI. Post `BLOCKED:` for a missing input or a Mathematical gap issue for a
false target. Keep the correspondence tag for a separate PR.

## Hand-off

Paste full main signatures, state the kernel and energy normalizations,
and record reuse searches and exact-head checks. The new theorem module
requires interface review. End with `Contributor: codex-pub-apple`.
