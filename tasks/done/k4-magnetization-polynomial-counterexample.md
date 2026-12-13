---
id: k4-magnetization-polynomial-counterexample
title: Verify the polynomial coefficient failure in the K4 example
difficulty: easy
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Verify the scalar comparison in [EHH4](../../wiki/articles/finite-magnetization-deletion.md#tag-EHH4) against the coefficient in [60X1](../../wiki/articles/finite-magnetization-deletion.md#tag-60X1).

## Target

Use real scalar inputs m=3, p=1/2, η=549/64, M=437/512 and χγ=21/64. Evaluate

```text
κpoly = m*p * (choose(m,2)*p^2*(1-p)^(m-2)*((1-η)^2-η) - p - η).
```

Show κpoly=908385/65536 and (κpoly*M^2*χγ)/M=8336249145/2147483648>1. Conclude M < κpoly*M^2*χγ. Also verify that the coefficient using max(1-η,0)^2 instead is nonpositive on these same inputs. Keep the K4 values explicit and state the numerical equalities and strict inequality separately from any random graph theorem.

## Owned files

- New `PercLib/Analysis/K4MagnetizationPolynomialCounterexample.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

EHH4, 60X1 and Mathlib real rational arithmetic. The cluster moments and matrix value are inputs, so this task can start independently of the K4 counting and tilted-moment drafts.

## Stop condition

Stop at the scalar coefficients and comparison. If normalization with a natural binomial blocks, first check the specialization choose(3,2)=3 and report the exact lemma or cast that is missing.

## Hand-off

Report the arithmetic and order APIs reused and the exact-head local checks.
