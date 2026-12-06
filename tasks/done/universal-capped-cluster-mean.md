---
id: universal-capped-cluster-mean
title: Universal lower bound for the capped cluster mean
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Universal lower bound for the capped cluster mean

## Goal

Prove wiki assertion **XU1Y** for a general transitive finite-row
independent intensity model. This is an independent Apple fallback.
Claim via a draft titled `universal-capped-cluster-mean: …`.

## Target

Use a countable vertex type with a transitive weight-preserving action and
symmetric nonnegative finite bond weights with finite off-diagonal rows.
Use the library's independent intensity law at finite `β ≥ 0). With
`χ_β = E_β[|K_o|]` in `ℝ≥0∞`, for every real `m ≥ 1` prove

```text
E_β[min(|K_o|,m)] ≥ (1/2) * min(χ_β,sqrt(m/2)).
```

Use extended nonnegative quantities for cardinality, including infinite
clusters. The cap and its expectation are finite. Include a zero weight
row, `β=0`, all real `m` in `[1,2)`, and `χ_β=∞`. In the finite
susceptibility regime reuse the tree-graph second moment and truncated
mean bounds. For larger susceptibility use the existing finite-level
selection or the susceptibility continuity and endpoint results, together
with monotonicity of the capped expectation. Do not assume a finite
critical parameter or finite susceptibility at the target intensity.

## Owned files

- New `PercLib/Percolation/Bond/UniversalCappedClusterMean.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- Merged Y84V, LLGA and 5LNL results, reached through their existing
  untagged lemmas. Search `SusceptibilityLevel.lean`,
  `SusceptibilityEndpoint.lean` and `IntensityMonotone.lean` before
  recreating level selection or monotonicity.
- `wiki/articles/integrated-lower-tails.md#tag-XU1Y` and its source record.

## Stop condition

Prove the full real-cap inequality with its specified constants and
pass exact-head CI. Post `BLOCKED:` for missing inputs or a Mathematical
gap issue for a false target. Leave tagging to a separate PR.

## Hand-off

Give the full main signature, identify the existing results used in
both susceptibility regimes, and record reuse searches and exact-head
checks. The new module requires interface review. End with
`Contributor: codex-pub-apple`.
