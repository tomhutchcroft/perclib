---
id: erdos-renyi-label-tree-prufer-code
title: Count labelled trees by Prüfer codes for the component formula
difficulty: hard
kind: proof-only
labels: [combinatorics]
posted_by: durian
---

## Goal

Supply the general labelled-tree count left explicit in the integrated
tree-component moment theorems for
[P1F1](../../wiki/articles/finite-subcritical-clusters.md#tag-P1F1).

## Target

For each natural j ≥ 2, construct or reuse a bijection between
`{T : SimpleGraph (Fin j) // T.IsTree}` and `Fin (j−2) → Fin j`.
Show that the chosen code is the sequence of neighbors of the least current
leaf, deleting that leaf at each step until two vertices remain. In the
inverse construction, attach at each step the least remaining label absent
from the remaining code, then join the last two labels. Prove the two
operations undo each other and conclude that the tree type has natural
cardinality j^(j−2). At j=2 the code is empty.

## Owned files

- New `PercLib/Combinatorics/LabelledTreePrufer.lean`.
- A sibling `Defs.lean` only if the encoding needs new definitions.
- The alphabetical root imports and the verbatim task-card move.

## Allowed inputs

P1F1, pinned Mathlib finite graph, tree, sequence and finite equivalence APIs,
and the existing labelled-tree type used in
`PercLib/Models/ErdosRenyi/TreeComponentMoments.lean`. Search Mathlib for a
Prüfer encoding or a labelled-tree cardinality theorem before adding one.

## Stop condition

Stop at the untagged bijection and cardinality. The substitution into the
Erdős–Rényi probability formula remains separate. If decoding blocks,
report the exact missing invariant and first finish the independent proof
that deletion of a chosen leaf preserves a tree on the remaining labels.

## Hand-off

Report the leaf-deletion invariant, the inverse checks and the exact-head gate.
