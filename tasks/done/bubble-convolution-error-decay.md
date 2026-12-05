---
id: bubble-convolution-error-decay
title: Decay of the bubble error for a summable displacement kernel
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Decay of the bubble error for a summable displacement kernel

## Goal

Prove wiki assertion **3JPN** from `backbone-connections`. This task concerns
only the shared convolution estimates. It is an independent Apple fallback.
Claim via a draft titled `bubble-convolution-error-decay: …`.

## Target

For a lattice of dimension `d ≥ 1`, let `t,J : (Fin d → ℤ) → ℝ≥0`, with
`B = ∑' z, t(z)^2 < ∞`, `J(0) = 0`, and `∑' z, J(z) < ∞`.
Use nonnegative extended sums and the existing convention for convolution
`(f*g)(z) = ∑' x, f(x) * g(z-x)`. Put `a(z) = J(z)^2`,
`H = t*t`, and `E(z) = (∑' x, a(x))*H(z) + (t*a*t)(z)`, written inline
or as statement-local notation. Prove:

- `∑' a ≤ (∑' J)^2 < ∞`; all displayed convolution values are finite.
- `0 ≤ E(z) ≤ 2*B*(∑' a)` for every `z), and `E(z) → 0` as
  `‖z‖ → ∞`. Give the `H(z) ≤ B` and `H(z) → 0` bounds separately.
- For every fixed finite `C ≥ 0` there is a finite `R` such that
  `C * E(z) ≤ 1/2` for `‖z‖ ≥ R`. The same `R` works for the
  corresponding errors of all nonnegative pairs `t' ≤ t`, `J' ≤ J`.

Include zero kernels and infinite support. Do not assume `t` or `H` is
summable. Generalize the finite-truncation decay argument to a countable
additive commutative group and the cofinite filter when convenient, then
specialize to lattice escape. Use Cauchy–Schwarz, truncation of `t` in
`ℓ²` and `a` in `ℓ¹`, and monotonicity of the nonnegative sums. No
probabilistic switching bound is part of the target.

## Owned files

- New `PercLib/Analysis/BubbleConvolutionDecay.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/DiscreteConvolution.lean`, especially its existing
  nonnegative convolution, associativity and Cauchy–Schwarz results.
- `wiki/articles/backbone-connections.md#tag-3JPN` and its source record.
- Mathlib's sum tails, translations, norms and cofinite filter. Search
  Mathlib, Tau Ceti and PercLib for existing bounds before writing helpers.

## Stop condition

All bounds and the uniform radius compile and pass exact-head CI. Post
`BLOCKED:` for missing inputs or a Mathematical gap issue for a false
statement. Leave the correspondence tag for a separate PR.

## Hand-off

Give the main Lean signatures, explain the filter-to-radius step, list
reuse searches, and record exact-head checks. The new module requires
interface review. End with `Contributor: codex-pub-apple`.
