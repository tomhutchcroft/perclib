---
id: multigraph-rooted-tuple-translation
title: Reindex translation-invariant sums of rooted tuples
difficulty: easy
kind: proof-only
labels: [analysis, multipoint]
posted_by: durian
---

## Goal

Isolate the change of root in the spatial-weight argument of
[1EWL](../../wiki/articles/multipoint-trees.md#tag-1EWL). It lets the
weighted edge be moved next to the pinned vertex in the subsequent
summation. This task is independent of the summation bound and ordering.

## Target

Let G be a countable additive commutative group and V a finite type.
For r : V let X_r be the subtype of tuples x : V → G with x(r) = 0.
For any r,s : V the map from X_r to X_s sends x to
y(v) = x(v) − x(s), and the inverse sends y to x(v) = y(v) − y(r).
Use this reindexing to prove that for every
F : (V → G) → ℝ≥0∞ invariant under simultaneous translation,

```text
(Σ x : X_r, F(x.val)) = (Σ y : X_s, F(y.val)).
```

The proof must preserve each displacement x(v) − x(u), so the equality
applies to products of functions of differences, including a separate
weight on a marked pair. Include r = s and repeated tuple values.
Use extended-real sums, with no summability premise.

## Owned files

- New theorem module `PercLib/Analysis/MultigraphRootedTupleTranslation.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- The spatial-weight paragraph in [1EWL](../../wiki/articles/multipoint-trees.md#tag-1EWL).
- Pinned Mathlib and Tau Ceti, including `Equiv.tsum_eq`. Reuse any
  existing tuple translation or reindexing theorem with the right scope.

## Stop condition

First show the two root-change maps are inverses and preserve pairwise
displacements. Finish the generic sum equality. Keep the equivalence
local if it is only used there. Leave path selection, the kernel
summation estimate and the probability bound to separate work.

## Hand-off

Report the inverse maps, translation convention, reuse searches, and
exact-head validation.
