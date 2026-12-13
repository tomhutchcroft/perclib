---
id: binary-tree-survival-block-asymptotic
title: Normalize the critical binary-tree survival-block mean
difficulty: easy
kind: proof-only
labels: [probability, good-first-task]
posted_by: durian
---

## Goal

Connect the critical depth limit in
[NDIC](../../wiki/articles/binary-tree-percolation.md#tag-NDIC)
to the scalar block-mean asymptotic stated in
[4AVL](../../wiki/articles/size-biased-laws.md#tag-4AVL).

## Target

Let Qᵣ be the real probability of the root cluster reaching level r
at opening probability 1/2, in the binary-tree profile already used by
`tendsto_mul_binaryArm`. Prove that the sequence
`((r : ℝ) / Qᵣ) / (r : ℝ)^2` tends to 1/4 along the naturals atTop.
Prove the scalar implication first for a sequence Q with
`(r : ℝ) * Q r → c` for real c > 0, with conclusion 1/c.

The argument can use eventual r > 0 and eventual Qᵣ > 0. It does not need
a hypothesis on the value of the quotient at zero.

## Owned files

- New `PercLib/Models/BinaryTreeSurvivalBlockAsymptotic.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

`PercLib/Models/BinaryTreeArm.lean` and pinned Mathlib limit and real
division lemmas. The scalar calculation is independent of PR #379.

## Stop condition

Stop at the untagged normalized limit and its scalar implication. The finite
conditional expectation identifying r/Qᵣ as a block mean is a separate task.

## Hand-off

Report the depth theorem reused, how the eventual division was justified,
and the exact-head gate.
