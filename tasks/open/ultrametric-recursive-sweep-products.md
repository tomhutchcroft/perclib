---
id: ultrametric-recursive-sweep-products
title: Identify the recursive and sweep products of a finite ultrametric
difficulty: hard
kind: interface
labels: [metric-geometry, combinatorics]
posted_by: durian
---

# Exact recursive and sweep products on a finite ultrametric

## Goal

Prove **ESZG**, the deterministic ultrametric case used by the sweep
comparison for finite metric spaces.

## Target

Let `A` be a finite subset of a metric space with at least two elements.
Assume the strong triangle inequality for triples in `A`. Using the
existing `threePartDistance` and `sweepProduct`, prove both equalities
`threePartDistance A = sweepProduct A = diam(A) * w(T)` for every
product-minimizing spanning tree `T` on the complete graph on `A`, where
`w(T)` is the product of the distances of its edges. Give an existence
statement for a minimizing tree. If tree weights are expressed with the
rooted parent-map representation, count each nonroot parent edge once
and show that its weight is independent of the chosen root. The root
factor in `sweepProduct` is still the diameter of `A`.

Start by proving that the relation `dist x y ≤ t` on `A` is an
equivalence relation for nonnegative `t`, and that every minimum-product
tree has exactly `|A| - c_t(A)` edges of length at most `t`, where
`c_t(A)` is the number of its threshold classes. Use positive edge
lengths for the exchange argument. For the recursive distance, compare
class counts on the three pairwise unions as in the source. It is
enough to sum over the finitely many distinct positive distances in
place of the logarithmic integral. For sweep attainment, construct the
rooted tree recursively on the maximal blocks of diameter strictly
less than the diameter of `A`, allowing singleton blocks.

## Owned files

- `PercLib/Percolation/Bond/Multipoint/UltrametricTreeProduct/Defs.lean`
  if a missing tree-weight definition is needed.
- `PercLib/Percolation/Bond/Multipoint/UltrametricTreeProduct/Basic.lean`
  for the lemmas and the final equalities.
- Alphabetical root imports and this card's move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/multipoint-trees.md#tag-ESZG` and its existing
  definitions Y4H4 and CS13.
- `PercLib/Percolation/Bond/Multipoint/Defs.lean` and `Geometry.lean`.
  Reuse the partition and minimum-attainment API and search pinned
  Mathlib for finite trees, weighted edge exchange and the ultrametric API.

## Stop condition

Stop at the two exact ultrametric identities and the minimizing tree.
Keep the statements untagged and leave the arbitrary metric comparison
and planar lower bound to separate work. If the tree exchange blocks,
report the precise missing lemma and advance the independent threshold
partition and pairwise-union count first. Run the full pinned gate.

## Hand-off

Record the tree and threshold conventions, exact signatures, the reuse
search and the full gate output on the pushed head.
