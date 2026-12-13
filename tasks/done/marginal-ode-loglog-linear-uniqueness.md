---
id: marginal-ode-loglog-linear-uniqueness
title: Identify solutions of the transformed linear log-log equation
difficulty: hard
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the linear solution step in the proof of
[63GS](../../wiki/articles/marginal-ode.md#tag-63GS).

## Target

Let d, t₀, w₀ be positive reals. Suppose W : ℝ → ℝ, W(t₀) = w₀,
and for every t ≥ t₀ the derivative of W within [t₀,∞) is
`W(t)/t + d`. Prove that for every t ≥ t₀,

```text
W(t) = t * (w₀/t₀ + d * log(t/t₀)).
```

Establish the within derivative of W(t)/t as d/t. Compare it with
d*log t using constancy of a zero-derivative difference, retaining the
initial endpoint. Show the explicit formula is positive there and on the
rest of the half-line. No positivity hypothesis on W is needed for the
linear uniqueness step.

## Owned files

- New `PercLib/Analysis/MarginalODELogLogLinearUniqueness.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The transformed equation in 63GS and pinned Mathlib APIs for differentiation
within convex sets. This step is independent of the unperturbed uniqueness
draft and the scalar asymptotic task.

## Stop condition

Stop at the transformed linear solution. If derivative comparison blocks,
report the precise missing lemma and finish the quotient derivative first.

## Hand-off

Report the within derivative and endpoint lemmas reused and the exact-head gate.
