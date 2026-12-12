---
id: niws-gap-log-asymptotic
title: Normalize the scalar logarithm at large interval separation
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Prove the large-gap asymptotic for the scalar in the
[unit-interval example](../../wiki/articles/displacement-kernels.md#section-marginal-interval-example)
following NIWS.

## Target

For real `g > 0`, show that
`log ((1+g)^2 / (g*(g+2))) = log (1 + 1/(g*(g+2)))`.
Prove that `g^2 * log ((1+g)^2 / (g*(g+2)))` tends to 1 as real `g → +∞`.
The limit is along `Filter.atTop` on the reals.

## Owned files

- New `PercLib/Analysis/SeparatedIntervalGapLogAsymptotic.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

`Real.tendsto_mul_log_one_add_div_atTop` and the pinned real limit API.
`PercLib/Probability/ContinuousHypercubeMixing.lean` has a use of the logarithm
limit. This card can start with the scalar function alone.

## Stop condition

Stop at the equivalent logarithm expression and its normalized scalar limit.
The evaluation of the integral, lattice sums and probability limit are separate.

## Hand-off

Report the library limit reused, the rational factor tending to one and the
exact-head gate result.
