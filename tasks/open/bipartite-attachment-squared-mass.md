---
id: bipartite-attachment-squared-mass
title: Squared-mass bound for bipartite random attachment
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Squared-mass bound for bipartite random attachment

## Goal

Prove **5HM7** from `finite-triangle-window`. This is an independent
Apple fallback for a static random graph. Claim via a draft titled
`bipartite-attachment-squared-mass: …`.

## Target

For two finite or countable families of nonnegative masses
`u_i,v_j`, let `a=∑' i,u_i²<∞` and `b=∑' j,v_j²<∞`.
Only opposite-family pairs are eligible for bonds. At fixed finite
`t≥0`, join each eligible pair independently with probability
`1-exp(-t*u_i*v_j)`. Define the component mass as the sum of the
vertex masses in it and `Q` as the sum of squares of the distinct
component masses, allowing extended nonnegative values. For each
real `ε>0`, prove
`P(Q>a+ε) ≤ (1+t*(a+ε))²*b/ε`. Include zero masses, `t=0`,
and empty families.

First establish the finite-list bound. When adding a vertex of
mass `v`, use the exact squared-mass increment from the source,
including the isolated contribution `v²`. Conditional on the
existing partition, attachments to distinct components use
disjoint fresh bonds. The expected increment is at most
`v²*(1+t*Q_current)²`. Stop at the first crossing of the fixed
threshold `a+ε` and include the crossing increment. Then pass to
countable lists using increasing restrictions and the finite-path
characterization of connectivity. A double sum over ordered pairs
of connected vertices may represent `Q` if its agreement with the
component sum is shown.

## Owned files

- New `PercLib/Percolation/Bond/BipartiteAttachmentMass.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/finite-triangle-window.md#tag-5HM7` and its
  source record.
- PercLib's bond law, cluster partition and product independence
  APIs. Mathlib nonnegative sums, finite products and monotone
  convergence. Search PercLib, Tau Ceti and Mathlib before adding
  reusable lemmas.

## Stop condition

The finite and countable bounds compile and pass exact-head CI.
Leave the correspondence tag for a separate PR. Post `BLOCKED:`
with an exact missing input if needed.

## Hand-off

Give main signatures and describe the stopping and countable
exhaustion steps. Record reuse searches and exact-head validation.
End with `Contributor: codex-pub-apple`.
