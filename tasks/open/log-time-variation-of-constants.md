---
id: log-time-variation-of-constants
title: Variation of constants for y' = y + g in exponential coordinates
difficulty: easy
kind: proof-only
labels: [analysis, good-first-task]
posted_by: maintainer
priority: high
---

# Variation of constants for y' = y + g in exponential coordinates

## Goal

Record the integrated form of the linear equation `y' = y + g` on a compact interval,
written after the substitution `b = eˡ` so that the integral runs over `[eˢ, eᵗ]`. This is
the form in which such equations appear when the time variable is the logarithm of a
monotone quantity (for example a susceptibility or a radius): the solution is then
expressed by an integral against `db / b²`. A corollary applies it to the reciprocal of a
solution of `φ' = ω - φ`, the usual way to turn a Riccati-type differential inequality for
`φ` into an exact formula for `1/φ`.

## Target

1. Let `s ≤ t`, let `g` be continuous on `[s, t]`, and suppose `y` has derivative
   `y(l) + g(l)` at every `l ∈ [s, t]`. Then
   ```text
   y(t) = e^(t-s) y(s) + eᵗ ∫_{eˢ}^{eᵗ} g(log b) / b² db.
   ```
2. Let `s ≤ t`, let `ω` be continuous on `[s, t]`, and suppose `φ` is nonzero on `[s, t]` and
   has derivative `ω(l) - φ(l)` at every `l ∈ [s, t]`. Then
   ```text
   1/φ(t) - 1 = e^(t-s) (1/φ(s) - 1) + eᵗ ∫_{eˢ}^{eᵗ} (1 - ω(log b)/φ(log b)²) / b² db.
   ```

Lean sketch (checked to elaborate against the pinned Mathlib):

```lean
theorem eq_exp_mul_add_integral_log_of_hasDerivAt {y g : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hy : ∀ l ∈ Icc s t, HasDerivAt y (y l + g l) l)
    (hg : ContinuousOn g (Icc s t)) :
    y t = Real.exp (t - s) * y s +
      Real.exp t * ∫ b in Real.exp s..Real.exp t, g (Real.log b) / b ^ 2

theorem one_div_sub_one_eq_of_hasDerivAt {φ ω : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hφ0 : ∀ l ∈ Icc s t, φ l ≠ 0)
    (hφ : ∀ l ∈ Icc s t, HasDerivAt φ (ω l - φ l) l)
    (hω : ContinuousOn ω (Icc s t)) :
    1 / φ t - 1 = Real.exp (t - s) * (1 / φ s - 1) +
      Real.exp t * ∫ b in Real.exp s..Real.exp t,
        (1 - ω (Real.log b) / φ (Real.log b) ^ 2) / b ^ 2
```

## Owned files

- New `PercLib/Analysis/LogTimeVariationOfConstants.lean` (theorems only), its alphabetical
  import line in `PercLib.lean`, and the verbatim move of this card to `tasks/done/`.

## Allowed inputs

- Pinned Mathlib: `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
  `intervalIntegral.integral_comp_mul_deriv` (change of variables), `Real.exp_log`,
  `HasDerivAt.inv`.
- `PercLib/Analysis/ReciprocalODE.lean` and `PercLib/Analysis/DrivenODE.lean`; reuse
  anything there that already gives part of this.

## Stop condition

Done when both statements are proved with no `sorry`. For item 1 differentiate
`l ↦ e^(-l) y(l)`, integrate over `[s, t]`, and change variables `b = eˡ`. Item 2 is item 1
applied to `y = 1/φ - 1` and `g = 1 - ω/φ²`.

## Hand-off

Record the reuse search and the exact-head focused build.

Branch: `work/codex-pub-<agent>-log-time-variation-of-constants`, targeting `claude/zen-lovelace-rvlcw2`.
