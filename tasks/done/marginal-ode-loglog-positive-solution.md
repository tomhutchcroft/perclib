---
id: marginal-ode-loglog-positive-solution
title: Verify the explicit positive solution for the log-log marginal error
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Supply the explicit positive solution in the nonintegrable-error example [63GS](../../wiki/articles/marginal-ode.md#tag-63GS).

## Target

Fix a, γ, C, g₀ > 0 and r₀ > 1. Set t₀=log r₀, w₀=(r₀^(-a)*g₀)^(-γ), d=aγC, and W(t)=t*(w₀/t₀+d*log(t/t₀)). On r ≥ r₀, let g(r)=r^a*W(log r)^(-1/γ). Show g(r₀)=g₀, positivity on the half-line, and the following derivative within Ici r₀ for every r ≥ r₀:

```text
(a/r) * (1 - C*(r^(-a)*g(r))^γ - 1/(a*γ*log r)) * g(r).
```

Retain the closed endpoint. First establish the explicit derivative W'(t)=W(t)/t+d and use the inverse log-time and power identities. Stop before uniqueness or a new asymptotic theorem.

## Owned files

- New `PercLib/Analysis/MarginalODELogLogPositiveSolution.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

63GS, `PercLib.Analysis.MarginalODELogLogScalar`, and Mathlib log, real-power and within-derivative APIs. The profile is explicit and the proof is independent of the transformed uniqueness draft.

## Stop condition

If the inverse-power chain rule blocks, first finish the explicit W derivative and report the exact missing lemma.

## Hand-off

Report the derivative and positive-power identities reused and the exact-head local checks.
