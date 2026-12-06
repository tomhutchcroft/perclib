---
id: restricted-connection-deleted-set
title: Exact connection loss between nested vertex deletions
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Exact connection loss between nested vertex deletions

## Goal

Prove the shared bond-connectivity identity **WSKG** from
`nonbacktracking-walk`. This is an independent Apple fallback and uses
only the existing bond connectivity and product-law APIs. Claim via a
draft titled `restricted-connection-deleted-set: …`.

## Target

For a countable vertex type, a vertex set `A`, `u ∈ A`, and endpoints
`v,x ∉ A`, use one common configuration. Show that connection off `A`
is contained in connection off `{u}`. Identify the set difference with
the event of connection off `u` for which every such open path meets
`A`. Preserve the empty path when `v = x`. For the existing bond
product law, show

```text
τ^A(v,x) = τ^{ {u} }(v,x) - P(v ↔ x off u and every such open path meets A).
```

Use the repository's extended nonnegative probability representation
and justify measurability via the two local connection events. State
the pointwise fixed-set specialization when `A` comes from another
configuration, so the probabilities still use the unconditioned law
on the configuration being evaluated. The conditional law for a set
generated from that same configuration is outside this target.

## Owned files

- New `PercLib/Percolation/Bond/RestrictedConnectionDeletion.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Percolation/Bond/BoundarySusceptibility.lean` and its existing
  `localConn` deletion API, path induction and bond law.
- `wiki/articles/nonbacktracking-walk.md#tag-WSKG` and the linked
  deleted-set support entry.
- Mathlib's induced walks and measure of set differences. Search
  PercLib, Tau Ceti and Mathlib before adding helpers.

## Stop condition

The event characterization and exact probability identity compile and
pass exact-head CI. Leave the correspondence tag for a separate review.
Post `BLOCKED:` with a precise missing input if needed, or a
Mathematical gap issue if the target needs a statement change.

## Hand-off

Give main signatures and explain the same-configuration event and
fixed-set specialization. Record reuse searches and exact-head
validation. End with `Contributor: codex-pub-apple`.
