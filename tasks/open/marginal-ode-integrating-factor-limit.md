---
id: marginal-ode-integrating-factor-limit
title: Control the integrating factor for an integrable marginal ODE coefficient
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the finite positive limit of the transformed integrating factor in [09N5](../../wiki/articles/marginal-ode.md#tag-09N5).

## Target

Let t₀ and κ be real, and let b : ℝ → ℝ be Lebesgue-integrable on Ioi t₀. Prove that as t tends to positive infinity, the interval integral from t₀ to t of b tends to the set integral of b over Ioi t₀. For the factor H(t) = exp(κ * (∫ s in t₀..t, b(s))), show convergence to exp(κ * (∫ s in Ioi t₀, b(s))) and strict positivity of that limit. Deduce convergence of 1/H(t) to the reciprocal of the same limit. Keep κ arbitrary, including zero, and impose no pointwise sign on b.

## Owned files

- New `PercLib/Analysis/MarginalODEIntegratingFactorLimit.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

09N5 and Mathlib improper interval integrals, real exponential continuity and reciprocal limits. The transformed coefficient is the input, so this task needs neither the logarithmic substitution nor the linear ODE uniqueness drafts.

## Stop condition

Stop at the factor and reciprocal limits. If the improper integral interface blocks, first relate the interval integral at t ≥ t₀ to the integral on Ioc t₀ t.

## Hand-off

Report the improper integral API reused and the exact-head local checks.
