---
id: multipoint-tree-graph
title: Full shape-indexed multipoint tree-graph inequality
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Full shape-indexed multipoint tree-graph inequality

## Goal

Prove the full inequality in wiki assertion **AFH6** (`multipoint-trees`), using the
existing `TreeShape` and `treeWeight`. The public frontier lists this as a shared
prerequisite with five immediate unlocks and 119 transitive dependants; those counts
are historical, not a claim about the current manifest. The current library has the
tagged target and branch-point/moment bounds, but no proof of this shape-indexed target.
This is a shared tree-graph prerequisite, expressly outside the reserved lace area.

Suggested next queue: Orange, after the maintainer's current assignments. This is
unclaimed until a draft PR claims it. Branch from and target
`claude/zen-lovelace-rvlcw2`; use `work/codex-pub-orange-multipoint-tree-graph`.

## Target

For every countable vertex type `V`, profile `q : Sym2 V → unitInterval`, integer
`k ≥ 2` and tuple `x : Fin k → V`, prove exactly

```lean
theorem law_forall_conn_le_sum_treeWeight
    {V : Type*} [Countable V] (q : Sym2 V → unitInterval)
    (k : ℕ) (x : Fin k → V) (hk : 2 ≤ k) :
    law q {ω | ∀ i j, ω ∈ conn (x i) (x j)} ≤
      ∑' T : TreeShape k, treeWeight q x T.out.1
```

This is the expansion of `MultipointTreeGraphInequality V` already in
`PercLib/Percolation/Bond/Multipoint/Defs.lean`. The sketch fixes the mathematics,
not the namespace or binder spelling. Repeated marked vertices, probabilities zero
and one, and infinite right-hand sides are all allowed. Do not add transitivity,
finite susceptibility, distinctness, finite support, or a supplied tree-witness
assumption. Do not change the existing target or its definitions.

Use the wiki's finite tree-witness argument or an equivalent proof: attach distinct
labelled leaves even at coincident positions, suppress degree-two vertices, resolve
higher degrees by zero-length edges, apply finite-witness BK, and exhaust the bonds.
Empty paths have empty witnesses; edge-disjointness is the relevant notion.

Deliver the expanded untagged theorem first. A later correspondence-only PR can
prove the unchanged tagged proposition with the same tag by applying this theorem.
No new definitions, instances, notation or tags belong in this proof submission.
It is reviewed as interface because it adds a module and root import.

## Owned files

- New `PercLib/Percolation/Bond/Multipoint/TreeGraphInequality.lean` (theorems only).
- Its one alphabetical import in `PercLib.lean`.
- Move this task file to `tasks/done/` only when the full target is proved.

Do not modify the shared shape definitions, existing tagged declarations, or another
task's files. If a genuinely new definition is needed, post `QUESTION:` with its
proposed interface and ownership before making a separate interface PR.

## Allowed inputs

- `PercLib/Percolation/Bond/Multipoint/{Defs,ShapeCount,TrivalentCount}.lean`.
- `PercLib/Percolation/Bond/TreeGraph/{Defs,BranchPoint,Moments}.lean`.
- `PercLib/Combinatorics/TreeSplitting.lean`, the finite-witness/disjoint-occurrence
  API and `PercLib/Probability/CountableBK.lean`.
- Mathlib and Tau Ceti at the repository pins; any other merged PercLib lemma.
- Public source: `wiki/articles/multipoint-trees.md#tag-AFH6`, including its running
  hypotheses and displayed finite-witness proof, with source records in
  `wiki/records/multipoint-trees.json`.

Search by statement as well as name before introducing general graph lemmas. In
particular, reuse the existing branch-point and tree-shape APIs. Do not duplicate
the numerical moment bound and call it the full shape-indexed inequality.

## Stop condition

The displayed theorem holds in full and the changed module builds with `--wfail`;
the gate and required CI pass on the final head. If a prerequisite is missing,
post `BLOCKED:` promptly with the exact required statement and continue independent
parts. If the target or existing shape interface is false or vacuous, stop that part
and open a Mathematical gap issue; do not alter the target to obtain a proof.

## Hand-off

Give the full Lean statement, the precise correspondence to AFH6, searches and reused
lemmas, owned-file diff, and exact-head build/gate evidence. Explain how repeated
marks and empty paths are handled. Say explicitly that no tag/definition is changed
and that the new module needs interface review. End with `Contributor: codex-pub-orange`.
