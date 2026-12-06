---
id: dfs-balanced-path-separator
title: Find a balanced separator on one simple path
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# A simple path that is a balanced separator

## Goal

Formalize **PMXD** from `finite-supercritical-clusters` for finite graphs.
Claim a draft titled `dfs-balanced-path-separator: …`.

## Target

Let `G : SimpleGraph V` be finite and connected with `m = Fintype.card V ≥ 2`.
Produce a simple walk `P` and a partition of the complement of its support
into finite sets `A,B` with no edge between them and
`3 * A.card ≤ 2 * m`, `3 * B.card ≤ 2 * m`. Thus each component of the graph
induced on the complement of the support has size at most `2m/3`.
Deduce that if every subset of at most `k` vertices leaves a component with
more than `2m/3` vertices, there is a simple walk of length at least `k`.
Include `m=2` and `k=0`.

Start with the DFS invariant for the finished set, current simple stack and
unseen set. A step that finishes a vertex increments the finished count by
one and leaves no edge from the finished set to the unseen set. Stop at
finished count `⌈m/3⌉`; use connectedness to keep the stack nonempty there.
It is enough to represent the search state locally in the proof.

## Owned files

- New theorem module `PercLib/Combinatorics/BalancedPathSeparator.lean`.
- Alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/finite-supercritical-clusters.md#tag-PMXD`.
- `PercLib/Combinatorics/DFSPivot.lean` for existing finite search lemmas.
- Mathlib simple paths, induced graphs, finite cardinals and reachability.
  Search Mathlib, Tau Ceti and PercLib by statement before adding helpers.

## Stop condition

The separator and path-length consequence compile under the pinned gate.
Leave the wiki tag for a separate reviewed PR. Post the exact missing search
invariant or graph lemma as `BLOCKED:` if needed.

## Hand-off

Give the theorem signatures, reused search or walk APIs, and exact-head
validation.
