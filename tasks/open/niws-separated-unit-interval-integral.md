---
id: niws-separated-unit-interval-integral
title: Evaluate the marginal kernel integral across separated unit intervals
difficulty: easy
kind: proof-only
labels: [analysis, good-first-task]
posted_by: durian
---

## Goal

Evaluate the scalar integral in the [separated unit-interval example](../../wiki/articles/displacement-kernels.md#section-marginal-interval-example) for NIWS.

## Target

For every real gap g > 0, prove
```text
∫ u in 0..1, (∫ v in 1+g..2+g, ((v-u)^2)⁻¹)
  = Real.log ((1+g)^2 / (g*(g+2))).
```
For u in the closed interval [0,1], first identify the inner integral as
`(1+g-u)⁻¹ - (2+g-u)⁻¹`. Deduce the g = 1 value `Real.log (4/3)`.
Use real interval integrals, including their endpoints.

## Owned files

- New `PercLib/Analysis/SeparatedUnitIntervalKernelIntegral.lean`.
- Its alphabetical root import and the verbatim move of this card to `tasks/done/`.

## Allowed inputs

Pinned Mathlib derivatives of inverses and logarithms, interval FTC, and ordered-field arithmetic.
The positive gap keeps every denominator positive on the integration intervals.

## Stop condition

Deliver the untagged integral calculation. Leave the lattice sums, Poisson approximation and limiting law to other PRs.

## Hand-off

Report the interval FTC and log lemmas reused, the gap-one check, and the exact-head gate result.
