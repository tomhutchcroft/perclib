---
id: marginal-ode-reciprocal-power-linearization
title: Linearize the normalized marginal ODE by a reciprocal power
difficulty: easy
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize a transformation step in [09N5](../../wiki/articles/marginal-ode.md#tag-09N5).

## Target

Let S be a subset of ℝ, t ∈ S, a > 0, γ > 0, and let u be a real function with u(t) > 0. Assume u has derivative within S at t equal to a*u(t)*(d - c*u(t)^γ), where c and d are arbitrary real scalars. Show that w(s)=u(s)^(-γ) has derivative within S at t equal to a*γ*(c-d*w(t)). The statement should apply at the initial endpoint of a closed half-line as well as in its interior. Do not require a sign for c or d.

## Owned files

- New `PercLib/Analysis/MarginalODEReciprocalPowerLinearization.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

Mathlib real-power differentiation and scalar identities. The normalized derivative is an input, so the log-time normalization, integration, and asymptotic estimates are independent.

## Stop condition

If the real-power chain rule blocks, first isolate the scalar identity obtained by multiplying the derivative premise by (-γ)*u(t)^(-γ-1).

## Hand-off

Report the derivative and scalar APIs reused and the exact-head local checks.
