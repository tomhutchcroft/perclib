---
id: connected-prefix-enumeration
title: Enumerate a finite connected graph from a prescribed root or edge
difficulty: medium
kind: proof-only
labels: [combinatorics, multipoint]
posted_by: durian
---

# Connected prefix enumeration

## Goal

Supply the vertex ordering used before reverse elimination in 1EWL,
including the ordering that keeps a prescribed edge until the last sum.

## Target

For a connected simple graph G on a finite vertex type V and any vertex
o, give an equivalence e : Fin (Fintype.card V) ≃ V with first vertex o.
For each index j > 0, require an i < j with G.Adj (e i) (e j). Derive
that every nonempty initial prefix induces a connected graph. Include
the singleton case. Also prove the version starting at any ordered
adjacent pair u, v, with e 0 = u and e 1 = v. Adjacency supplies the
distinctness and the lower bound on the cardinality.

First obtain an edge crossing from any nonempty proper vertex set to its
complement by taking the first exit of a walk. Then extend the seed
one vertex at a time. The initial seed is either the singleton or the
ordered adjacent pair. A list with no duplicates is an intermediate
representation if that fits the available enumeration API.

## Owned files

- New theorem module `PercLib/Combinatorics/ConnectedPrefixEnumeration.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- [1EWL](../../wiki/articles/multipoint-trees.md#tag-1EWL), the connected
  ordering and prescribed-edge paragraphs.
- Pinned Mathlib's SimpleGraph walks, induced graphs and finite enumeration.
  Search these and PercLib for an equivalent construction first.

## Stop condition

Stop at the two seed choices and the prefix adjacency and connectivity
properties. No kernel estimates or new definitions. If packaging the
enumeration as a Fin equivalence blocks, complete the crossing-edge
lemma and the list form independently and report the missing conversion.

## Hand-off

Record the seed cases, the established prefix properties, reuse searches,
and exact-head validation.
