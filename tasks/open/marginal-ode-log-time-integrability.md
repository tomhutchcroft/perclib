---
id: marginal-ode-log-time-integrability
title: Transfer the integrable marginal ODE error to log time
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Supply the change-of-variables step that makes the transformed error in [09N5](../../wiki/articles/marginal-ode.md#tag-09N5) integrable in logarithmic time.

## Target

Let r₀ > 0 and let δ : ℝ → ℝ have a measurable restriction to Ioi r₀. Suppose r ↦ δ(r)/r is Lebesgue-integrable on Ioi r₀. Show that s ↦ δ(exp s) is Lebesgue-integrable on Ioi (log r₀). Prove equality of the signed integrals on these two tails and equality of their absolute-value integrals. The weight is 1/r in the radius variable, and neither statement assumes a sign for δ. The source theorem specializes to r₀ > 1 and continuous δ.

## Owned files

- New `PercLib/Analysis/MarginalODELogTimeIntegrability.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

09N5 and pinned Mathlib substitution for an injective differentiable map. Search for the existing exponential substitution and use the derivative exp s and the image identity exp(Ioi (log r₀)) = Ioi r₀. No ODE, factor-limit or averaging theorem is an input.

## Stop condition

Stop at integrability and the signed and absolute integral identities. If the substitution theorem blocks, first prove the image identity and record the exact missing integrability or integral lemma.

## Hand-off

Report the substitution APIs reused and the exact-head checks.
