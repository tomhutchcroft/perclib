---
id: binary-tree-catalan-reflection
title: Compare finite binary-tree cluster masses at complementary parameters
difficulty: easy
kind: proof-only
labels: [probability, good-first-task]
posted_by: durian
---

## Goal

Formalize the finite-size mass comparison from the
[Catalan law](../../wiki/articles/binary-tree-percolation.md#tag-9K6O)
and the worked example in PR #374.

## Target

For natural n ≥ 1 and real p with 0 < p < 1, use the existing binary-tree
profiles supported on the rooted tree at opening parameters p and 1−p.
Show the real probability of root-cluster size n at p equals
`((1−p)/p)^2` times that probability at 1−p. Specialize to p = 2/3 and
1−p = 1/3 to give the factor 1/4. Keep n = 1, where the interior-edge
exponent vanishes.

## Owned files

- New `PercLib/Models/BinaryTreeCatalanReflection.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

Import `PercLib/Models/BinaryTreeCatalan.lean` and reuse
`binaryTree_law_cluster_card_toReal`. Use the pinned real-power and
natural-exponent APIs. The equality follows by comparing the two
finite-size weights after splitting n+1 as (n−1)+2.

## Stop condition

Stop at the untagged pointwise finite-size probabilities. The total
extinction probability and the conditioning of a whole tree law are separate.

## Hand-off

Report the reused Catalan theorem, the complementary-profile hypotheses,
the n = 1 case and the exact-head gate.
