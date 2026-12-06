---
id: deletion-set-independent-thinning
title: Independent thinning after a configuration-dependent vertex deletion
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Independent thinning after a configuration-dependent vertex deletion

## Goal

Prove **58KB** from the finite supercritical clusters article. This gives
the comparison needed to transfer small-deletion events to a lower bond
density. The task is independent of expansion and giant-cluster estimates.

## Target

Let `G : SimpleGraph V` be a finite simple graph of maximum degree at most
`d : ℕ`. Let `0 < p₀ < p ≤ 1`, `k : ℕ`, and `t : ℝ` with `1 ≤ t`. Use the
usual bond law on the edges of `G`, with all other pairs closed. Write `L₁`
for the largest component order, with value zero on the empty vertex set.
Vertex deletion uses the graph induced by the complement of the deleted
vertex set. Prove

```text
Pₚ(∃ S ⊆ V, |S| ≤ k ∧ L₁(G(p) ∖ S) ≤ t)
  ≤ (1 − p₀/p)^(−d*k) · Pₚ₀(L₁(G(p₀)) ≤ t).
```

An equivalent form multiplies the left side by `(1 − p₀/p)^(d*k)`.
Formulating the component bounds as bounds at every remaining vertex is
also equivalent, including the empty graph. Include `p = 1` and `k = 0`.

Condition on the entire first graph, choose one witnessing set by a fixed
ordering, then independently retain open edges with probability `p₀/p`.
At most `d*k` open edges touch the chosen set. The probability that all such
edges are removed is **at least** `(1 − p₀/p)^(d*k)). Then the deleted
vertices are isolated and all other components are contained in components
of the first graph after deletion. Do not union bound over witness choices.

## Owned files

- New `PercLib/Percolation/Bond/DeletionSetThinning.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Probability/Superposition.lean`, including
  `prodBernoulli_prod_map_inter`, and `DeterministicModification.lean`
  in the same directory for restriction to host edges.
- `PercLib/Percolation/Bond/LargestClusterTail.lean` and the existing
  cluster and induced graph API. Search Mathlib and Tau Ceti before
  adding generic finite graph helpers.
- `wiki/articles/finite-supercritical-clusters.md#tag-58KB` and the
  linked correction to the proof of Krivelevich–Lubetzky–Sudakov,
  Theorem 4.1. Use the corrected probability direction.

## Stop condition

The comparison builds with `lake build --wfail` including the endpoint
cases. Leave tagging to a separate correspondence PR. Report an exact
`BLOCKED:` if a reusable coupling or graph lemma is missing.

## Hand-off

Provide the full Lean statement, the thinning coupling and the
incident-edge count, reuse searches, and the exact-head gate result.
