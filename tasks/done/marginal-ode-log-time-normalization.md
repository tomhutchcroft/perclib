---
id: marginal-ode-log-time-normalization
title: Normalize the marginal ODE in log time
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize a transformation step in [09N5](../../wiki/articles/marginal-ode.md#tag-09N5).

## Target

Fix a, γ, C > 0 and r₀ > 1, and real profiles g, E and δ. Assume g(r)>0 and the derivative of g within Ici r₀ equals (a/r) * (1 - (C+E(r))*(r^(-a)*g(r))^γ + δ(r)) * g(r) for every r ≥ r₀. For t ≥ log r₀, set u(t) = exp(-a*t) * g(exp t). Show u(t)>0 and its derivative within Ici (log r₀) is a*u(t)*(δ(exp t) - (C+E(exp t))*u(t)^γ). Keep the derivative at the initial endpoint. Leave the subsequent negative-power change of unknown to the separate linearization card.

## Owned files

- New `PercLib/Analysis/MarginalODELogTimeNormalization.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

Mathlib chain and product rules within sets, and real exp, log and rpow identities. No integrating-factor estimate is an input.

## Stop condition

If the chain rule blocks, first prove that exp maps Ici (log r₀) into Ici r₀ and record the exact within-derivative goal.

## Hand-off

Report the derivative and scalar APIs reused and the exact-head local checks.
