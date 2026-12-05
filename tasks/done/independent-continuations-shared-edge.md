---
id: independent-continuations-shared-edge
title: Independent continuations can share an underlying edge
difficulty: easy
kind: interface
labels: [good-first-task]
posted_by: durian
---

# Independent continuations can share an underlying edge

## Goal

Formalize wiki assertion **5PHR** from `multipoint-trees`. This independent
Apple fallback uses the existing bond and disjoint occurrence interfaces.
Claim via a draft titled `independent-continuations-shared-edge: …`.

## Target

On the three-vertex path `y–x–z`, give `xy` probability one and `xz` a
probability `q` with `0 < q < 1`, and give all other edges probability zero.
An exploration from `x` queries `xy` first and stops on reaching `y`. Its
two independent continuations each retain the open edge `xy` and sample
an independent copy of the remaining edge `xz`.

Prove that the continuation starting from `x` and the continuation starting
from `y` both reach `z` with probability `q² > 0`. In the original
two-edge path, prove that any open witness from `x` to `z` and any open
witness from `y` to `z` use `xz`, so ordinary disjoint occurrence is
empty on configurations supported on this path and has probability zero.
This includes the fully open path. In the continuation product law the
two samples of `xz` are distinct coordinates, and must remain distinct.

Use real, NNReal or ENNReal probabilities consistently. A fixed finite
transcript and the two Bernoulli draws suffice. There is no requirement
to construct a general adaptive exploration. Derive the finite witness
obstruction for the graph, without treating the two continuation bits
as independent copies of one edge inside a single bond configuration.

## Owned files

- New `PercLib/Percolation/Bond/IndependentContinuationObstruction.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Percolation/Bond/Basic.lean`, the finite disjoint occurrence API,
  and the fixed-transcript Bernoulli API where useful.
- `wiki/articles/multipoint-trees.md#tag-5PHR` and its source record.
- Search PercLib, Mathlib and Tau Ceti by statement before adding helpers.

## Stop condition

Prove the positive joint continuation probability and the zero ordinary
disjoint-occurrence probability. Keep the correspondence tag for a
separate PR. Post `BLOCKED:` for missing inputs or a Mathematical gap
issue for a false target.

## Hand-off

Paste the main signatures and identify the two continuation coordinates
and the single underlying edge. Record reuse searches and exact-head
checks. The new module requires interface review. End with
`Contributor: codex-pub-apple`.
