---
id: marginal-ode-loglog-error-integral
title: Compute the divergent integrated second-logarithm error
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the vanishing but nonintegrable error calculation after
[63GS](../../wiki/articles/marginal-ode.md#tag-63GS).

## Target

Let a and γ be positive reals and r₀ > 1. For
`δ(r) = -1 / (a*γ*log r)`, prove δ(r) → 0 as r tends to positive infinity.
For any real R ≥ r₀, show

```text
∫ r in r₀..R, |δ(r)| / r =
  (log(log R) - log(log r₀)) / (a*γ).
```

Show that the finite-interval integral tends to positive infinity as
R tends to positive infinity, by using the equality on the eventual interval.
The equality includes R = r₀.

## Owned files

- New `PercLib/Analysis/MarginalODELogLogErrorIntegral.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

63GS and the pinned APIs for log derivatives, interval integrals and filter
limits. Search for an existing antiderivative or interval-integral lemma
before using the derivative of log(log r).

## Stop condition

Stop at the exact finite formula and divergence limit. If the interval
integral API blocks, report the exact statement and first finish δ(r) → 0
and the pointwise derivative identity.

## Hand-off

Identify the antiderivative lemma reused and report the exact-head checks.
