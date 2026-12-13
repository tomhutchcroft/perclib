---
id: marginal-ode-loglog-radius-linearization
title: Derive the radius-domain linear equation for the log-log error
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Bridge the perturbed radius equation in [63GS](../../wiki/articles/marginal-ode.md#tag-63GS) to its transformed linear equation, retaining the closed initial endpoint.

## Target

Fix a, γ, C > 0 and r₀ > 1. Let g be positive on Ici r₀, with derivative within that half-line equal at every r ≥ r₀ to

```text
(a/r) * (1 - C*(r^(-a)*g(r))^γ - 1/(a*γ*log r)) * g(r).
```

For Z(r) = (r^(-a)*g(r))^(-γ), show that its derivative within Ici r₀ is Z(r)/(r*log r) + aγC/r for every r ≥ r₀. For W(t) = Z(exp t), deduce the derivative W(t)/t + aγC within Ici (log r₀), including the initial time. Stop before solving the linear equation.

## Owned files

- New `PercLib/Analysis/MarginalODELogLogRadiusLinearization.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

63GS and Mathlib within product, chain and power rules. The input is the derivative of an arbitrary solution. No explicit solution or uniqueness result is required.

## Stop condition

If the log-time chain rule blocks, finish the radius-domain derivative and report the exact missing within-derivative lemma.

## Hand-off

Report the within-derivative and real-power APIs reused and the exact-head local checks.
