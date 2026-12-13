---
id: marginal-ode-linear-factor-identity
title: Solve the transformed marginal linear equation by its integrating factor
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the finite-time integrating-factor identity in [09N5](../../wiki/articles/marginal-ode.md#tag-09N5), without using the asymptotic factor limit.

## Target

Let t₀ and κ be real. Let b and F be real continuous functions on Ici t₀, and let W be a real function whose derivative within Ici t₀ at every t ≥ t₀ equals F(t) - κ*b(t)*W(t). Let H(t) = exp(κ * ∫ s in t₀..t, b(s)). Prove on the same half-line that H(t)>0 and

```text
W(t) = (W(t₀) + ∫ s in t₀..t, H(s)*F(s)) / H(t).
```

Include t=t₀, arbitrary W(t₀), signed b and F, and κ=0. Preserve within derivatives at the initial endpoint. In 09N5, b(t)=δ(exp t) and F(t)=aγ(C+ε(exp t)).

## Owned files

- New `PercLib/Analysis/MarginalODELinearFactorIdentity.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

09N5, Mathlib fundamental theorem of calculus, product and chain rules, and derivative comparison on convex sets. Check `PercLib.Analysis.LinearODEAsymptotics`, `PercLib.Analysis.SignedDrivenODE` and Mathlib’s ODE APIs for reuse. No integrability on an infinite tail or limiting theorem is needed.

## Stop condition

Stop at the finite-time identity. If the comparison or integral API blocks, first prove that the derivative of H(t)*W(t) within the half-line is H(t)*F(t), and report the exact missing lemma.

## Hand-off

Report the product rule and integral or comparison APIs reused and the exact-head local checks.
