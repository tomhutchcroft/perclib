---
id: lazy-green-binomial-transfer
title: Transfer the Green series under lazification
difficulty: medium
kind: proof-only
labels: [analysis, probability]
posted_by: durian
---

# Transfer the Green series under lazification

## Goal

Formalize the lazification step in the covariance Green asymptotic (wiki 02EB). This lets the later spatial argument work with a holding step and transfer its Green function back to the original walk. The task is independent of the local limit and covariance estimates.

## Target

Write `δ` for the indicator of the group identity. For a kernel `p : Γ → ℝ≥0∞` on a group, set `q = (1/2) • (δ + p)` pointwise, where the scalar is in `ℝ≥0∞`. Use the `Nat.rec` convolution-power recursion in `convPow_add` from `DiscreteConvolution.lean`, with zeroth power `δ`. Prove, for each natural number n and each x,

$$
q^{*n}(x)=\sum_{k=0}^{n}\bigl(\tbinom{n}{k}(1/2)^n\bigr)p^{*k}(x).
$$

Then prove the extended-nonnegative identity, pointwise,

$$
\sum_{n\ge0}q^{*n}(x)=2\sum_{k\ge0}p^{*k}(x).
$$

These identities use the same recursion at time zero as the Green function in 02EB. No support, symmetry, summability or irreducibility hypothesis is needed for this step. Both finite and infinite Green masses are allowed.

First prove the finite binomial formula by induction, using the convolution unit and Pascal recurrence. Extend the triangular sum by zero and exchange the two nonnegative sums. For fixed k, reindex n = k+j and use Mathlib's `hasSum_choose_mul_geometric_of_norm_lt_one` at 1/2 to show that the number multiplying the k-step kernel sums to 2. Transfer that nonnegative coefficient series to `ℝ≥0∞` before multiplying it by the kernel.

## Owned files

New `PercLib/Analysis/LazyGreenTransfer.lean`. Add its root import and move this task to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/DiscreteConvolution.lean` (the recursion, `conv_indicator_one`, `convPow_add`, and nonnegative convolution).
- [Pinned Mathlib coefficient series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L587-L593) and Mathlib's `ENNReal` series API.
- [Branching random walk, 02EB](../../wiki/articles/branching-random-walk.md#tag-02EB), through the lazification calculation.

## Stop condition

Both identities compile with `lake build --wfail PercLib.Analysis.LazyGreenTransfer` and pass the pinned gate. Leave the covariance identity, local limit estimate, and tagged Green asymptotic for subsequent work. If the coefficient-series transfer blocks, record the exact missing lemma and push the finite binomial identity independently.

## Hand-off

Report the two exported theorem names, the existing convolution and series lemmas used, and the pinned gate result with the full head SHA.
