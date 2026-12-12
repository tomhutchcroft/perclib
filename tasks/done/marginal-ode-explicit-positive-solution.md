---
id: marginal-ode-explicit-positive-solution
title: Verify the explicit unperturbed marginal ODE solution
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Verify the positive candidate solution in
[SR9U](../../wiki/articles/marginal-ode.md#tag-SR9U).

## Target

Let a, γ, C, g₀ be positive reals and let r₀ > 1. Use theorem-local notation
for the function
```text
G(r) = r^a * (r₀^(a*γ) * g₀^(-γ) + a*γ*C*log(r/r₀))^(-1/γ)
```
with all powers real. Show `G(r₀) = g₀` and `G(r) > 0` for every `r ≥ r₀`.
For each such r prove that G has derivative
`(a/r) * (1 - C*(r^(-a)*G(r))^γ) * G(r)` at r. At r₀ the expression
has a positive bracket on a neighborhood, so the ordinary derivative is
well-defined for the displayed real function.

## Owned files

- New `PercLib/Analysis/ExplicitMarginalODESolution.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

SR9U and the pinned real logarithm, real power and calculus APIs. Search
PercLib's marginal and critical logarithmic ODE modules before writing helpers.

## Stop condition

Stop at existence by explicit verification. Leave uniqueness, perturbed
equations and percolation applications for separate work.

## Hand-off

Record the positivity argument, the derivative lemmas reused and the exact-head gate.
