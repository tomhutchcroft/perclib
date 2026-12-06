---
id: multigraph-earlier-degree-sum
title: Count each edge multiplicity once in the earlier-vertex sums
difficulty: easy
kind: proof-only
labels: [combinatorics, multipoint]
posted_by: durian
---

# Earlier-vertex sums in a finite multigraph

## Goal

Supply the degree accounting in the reverse-elimination argument of
1EWL independently of the connected ordering construction.

## Target

For an equivalence e : Fin n ≃ V and a loopless multiplicity
q : Sym2 V →₀ ℕ, write Q_j = Σ_{i<j} q({e i,e j}). Prove
2 * (Σ_j Q_j) = Σ_x Σ_y q({x,y}). For D : ℕ, express regularity as
`rowSum (fun edge => (q edge : ℝ≥0∞)) x = (D : ℝ≥0∞)` for every x.
Show that this is equivalent to the natural-valued finite row sum
Σ_y q({x,y}) = D, using zero diagonal multiplicities, and deduce
2 * (Σ_j Q_j) = n * D. For D > 0 derive
Σ_j ((Q_j : ℝ) / D) = (n : ℝ) / 2.
The zero-index summand vanishes, and the count identity includes empty
and singleton label types. Diagonal multiplicities are zero and
parallel edges retain their full multiplicities.

Also show 0 < Q_j ≤ D at each j > 0 under the regular row-sum assumption
and the explicit premise that some i < j has positive multiplicity
to j. Take that premise as input. First split the ordered-pair sum into
the two strict index orders and the diagonal, then use symmetry to
identify the two off-diagonal sums.

## Owned files

- New theorem module `PercLib/Combinatorics/MultigraphEarlierDegreeSum.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- [1EWL](../../wiki/articles/multipoint-trees.md#tag-1EWL), the earlier-degree
  count and normalized exponents.
- The multiplicity convention in
  `PercLib/Percolation/Bond/Multipoint/ThreePartMultigraph.lean`.
- The existing `PercLib.Percolation.Bond.rowSum` and `rowSum_def` in
  `PercLib/Percolation/Bond/Basic.lean`. Reuse those for the off-diagonal row.
- Pinned Mathlib's finite sums and `Sym2` API. Search first for an existing
  weighted handshaking or strict-order sum identity.

## Stop condition

Stop at the count, normalized sum and row bounds. No construction of a
connected enumeration, new definitions, or analytic kernel estimates.
If the normalized algebra blocks, finish the natural-valued identity
and row bounds independently and report the exact missing step.

## Hand-off

Record the symmetry argument, index-zero and D = 0 coverage, reuse
searches, and exact-head validation.
