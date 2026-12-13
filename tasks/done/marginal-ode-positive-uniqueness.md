---
id: marginal-ode-positive-uniqueness
title: Identify every positive solution of the unperturbed marginal ODE
difficulty: hard
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Prove the uniqueness direction of
[SR9U](../../wiki/articles/marginal-ode.md#tag-SR9U). The explicit existence
module is a separate task and is not an input.

## Target

For real a, γ, C, g₀ > 0 and r₀ > 1, let g : ℝ → ℝ be positive on
[r₀,∞), with g(r₀) = g₀. Suppose at every r ≥ r₀ it has the derivative
within [r₀,∞) given by

```text
(a/r) * (1 - C * (r^(-a) * g(r))^γ) * g(r).
```

Prove that on the same half-line g(r) equals

```text
r^a * (r₀^(a*γ) * g₀^(-γ) + a*γ*C*log(r/r₀))^(-1/γ).
```

Establish the transformed derivative of
`W(r) = (r^(-a) * g(r))^(-γ)` as `a*γ*C/r`. Apply the zero-derivative
constancy argument on the half-line to `W(r) - a*γ*C*log(r/r₀)` and
invert the positive powers. Preserve the endpoint and the within-domain
derivative convention throughout.

## Owned files

- New `PercLib/Analysis/PositiveMarginalODEUniqueness.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

SR9U and the pinned Mathlib APIs for real powers, logarithms, differentiation
within convex sets and derivative comparison. Check the existing marginal ODE
and reciprocal comparison modules for an available transformation or comparison.

## Stop condition

Stop at the untagged pointwise identity. If the global comparison blocks,
report the exact missing lemma and finish the transformed derivative separately.

## Hand-off

Report the within-derivative comparison lemma reused and exact-head checks.
