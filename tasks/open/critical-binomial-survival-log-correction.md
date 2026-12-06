---
id: critical-binomial-survival-log-correction
title: Logarithmic correction to critical binomial survival
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Logarithmic correction to critical binomial survival

## Goal

Prove **X9U3** from `regular-tree-percolation`. Reuse the leading
critical survival equivalent from **8WO7**. This is an independent
Apple fallback. Claim via a draft titled
`critical-binomial-survival-log-correction: …`.

## Target

For integer `n ≥ 2`, put `r = n+1`. For the forward process with
offspring law Binomial(n, 1/n), let `u_m` denote survival to generation
`m`. The root has `r` independent potential branches, so
`v_0=1` and `v_m = 1 - (1 - u_(m-1)/n)^r` for `m ≥ 1`.
Use or derive the forward recurrence `u_(m+1) = 1 - (1-u_m/n)^n`
with `u_0=1`. Show, as natural `m → ∞`,

```text
u_m = 2n/((n-1)m) * (1 - (n+1)/(3(n-1)) * log(m)/m + O(1/m)),
v_m ~ 2r/((n-1)m).
```

Show in addition that the relative error in the first leading
equivalent is not `O(1/m)`. Constants in the remainder may depend on
`n`. A recurrence lemma is useful if the results also specialize
to the actual forward survival probabilities through the existing
Galton–Watson API. For a proof route, write
`a=(n-1)/(2n)`, `b=(n-1)(n-2)/(6n²)` and `z_m=1/u_m`.
First obtain `z_m=a*m+O(log m)`; a second summation of the reciprocal
increments gives `z_m=a*m+(n+1)/(6n)*log m+O(1)`. Keep the root
degree explicit.

## Owned files

- New `PercLib/Probability/CriticalBinomialSurvivalCorrection.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/GaltonWatsonCriticalSurvival.lean` and
  `PercLib/Analysis/QuadraticRecursion.lean`.
- `wiki/articles/regular-tree-percolation.md#tag-X9U3`, **8WO7**, and
  the linked survival-error-rate entry for the author manuscript.
- Mathlib's binomial coefficients, harmonic sums and asymptotics.
  Search PercLib, Tau Ceti and Mathlib before adding helpers.

## Stop condition

The expansion, root equivalent and obstruction compile and pass
exact-head CI. Leave the correspondence tag for a separate PR.
Post `BLOCKED:` with the exact missing input if needed.

## Hand-off

Give the main signatures, explain the two summations and show how
the theorem uses the existing survival probability. Record reuse
searches and exact-head checks. End with `Contributor: codex-pub-apple`.
