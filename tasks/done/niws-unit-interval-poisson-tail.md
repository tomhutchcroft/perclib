---
id: niws-unit-interval-poisson-tail
title: Evaluate the Poisson upper tail for separated unit intervals
difficulty: easy
kind: proof-only
labels: [probability, analysis]
posted_by: durian
---

## Goal

Formalize the limiting Poisson probability in the [separated unit-interval
example](../../wiki/articles/displacement-kernels.md#section-marginal-interval-example)
following NIWS, independently of convergence of the finite counts.

## Target

For a real gap g > 0 and a real intensity scale t ≥ 0, take the Poisson
parameter to be t times the integrated inverse-square kernel on the intervals
[0,1] and [1+g,2+g]. Show that the Poisson law's real-valued probability of
a count at least one is

```text
1 - (g*(g+2)/(1+g)^2)^t.
```

Deduce the value `1 - (3/4)^t` at g=1, including t=0. Use t=β*c
to recover the parameter convention in the example. Establish the
nonnegativity needed to cast the real parameter into the Poisson law.

## Owned files

- New `PercLib/Models/LongRange/SeparatedUnitIntervalPoissonTail.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

`PercLib/Analysis/SeparatedUnitIntervalKernelIntegral.lean`, the pinned
Poisson law and mass-at-zero APIs, and real logarithm and power identities.
Search `PercLib/Probability/PoissonBinomialFilterLimit.lean` for the existing
passage from mass at zero to a nonempty count.

## Stop condition

Stop at the Poisson law calculation. The finite Bernoulli-array limit and its
matching hypotheses are separate.

## Hand-off

Report the probability mass lemma reused, the t=0 check and exact-head checks.
