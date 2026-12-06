---
id: multigraph-kernel-holder-step
title: Bound one vertex sum in a multigraph kernel product
difficulty: medium
kind: proof-only
labels: [analysis, multipoint]
posted_by: durian
---

## Goal

Isolate the single reverse-elimination step from
[1EWL](../../wiki/articles/multipoint-trees.md#tag-1EWL). This is a sum
inequality for a translated kernel and can be started independently of
the connected vertex ordering and the higher-point decision-tree bound.

## Target

Let G be a countable additive commutative group, K : G → ℝ≥0∞ a kernel,
and I a finite nonempty set of indices. For i ∈ I let aᵢ > 0 be real
weights, put η = Σᵢ aᵢ, and assume S = Σ_z K(z)^η < ∞. For arbitrary
positions xᵢ ∈ G prove

```text
Σ_z ∏_{i ∈ I} K(z - xᵢ)^aᵢ ≤ S.
```

Use nonnegative extended-real sums throughout. Include S = 0 and the
singleton case. To apply the bound in 1EWL, take I to be the incident
earlier indices with positive multiplicity, and use aᵢ = qᵢ/D, so
η = (Σᵢ qᵢ)/D. The kernel is the unrooted displacement kernel and xᵢ
need not be distinct.

## Owned files

- New theorem module `PercLib/Analysis/MultigraphKernelHolderStep.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- The reverse-elimination paragraph in [1EWL](../../wiki/articles/multipoint-trees.md#tag-1EWL).
- Pinned Mathlib and Tau Ceti. Search first for finite-family Hölder.
  An alternative uses `ENNReal.geom_mean_le_arith_mean_weighted`,
  `ENNReal.tsum_mul_left` and `Equiv.tsum_eq`.

## Stop condition

First reindex each translated η-power sum and treat zero S. Then prove the
bound with the weights aᵢ/η, using normalized η-powers if no finite-family
Hölder theorem fits. Stop after the single-vertex estimate. If the
finite-product real-power algebra blocks, record the exact missing
identity and finish the translation and zero-sum steps independently.

## Hand-off

Report the exponent convention, zero-sum argument, reuse searches, and
exact-head validation.
