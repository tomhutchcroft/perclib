---
id: radial-beta-power-integral
title: Closed form of the radial integral of r^(2m+1) (1 + r²/a)^(-n)
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: maintainer
priority: high
---

# Closed form of the radial integral of r^(2m+1) (1 + r²/a)^(-n)

## Goal

Evaluate the one-dimensional integrals that arise when a power of the profile
`w ↦ (1 + |w|²/a)⁻¹` is integrated over an even-dimensional Euclidean space in polar
coordinates. After the substitution `u = r²/a` they are Euler Beta integrals of the second
kind, `∫₀^∞ u^(p-1) (1+u)^(-p-q) du = B(p, q)`, at integer arguments, where the value is a
ratio of factorials. Together with the card `radial-integral-coordinate-space` this gives
closed forms for `∫_{ℝ^(2m+2)} (1 + |w|²/a)^(-n) dw`, used for moments of Fourier profiles
of Cauchy/Student type.

Reference: DLMF 5.12.3; Gradshteyn–Ryzhik 3.251.11.

## Target

For natural numbers `m, n` with `m + 2 ≤ n` and real `a > 0`, the function
`r ↦ r^(2m+1) (1 + r²/a)^(-n)` is integrable on `(0, ∞)` and

```text
∫_{(0,∞)} r^(2m+1) (1 + r²/a)^(-n) dr = a^(m+1) · m! · (n-m-2)! / (2 · (n-1)!).
```

For example `m = 2`, `a = 12` gives `12³ / ((n-1)(n-2)(n-3))` for every `n ≥ 4`.

Lean sketch (checked to elaborate against the pinned Mathlib):

```lean
theorem integral_Ioi_pow_mul_inv_one_add_sq_div_pow (m n : ℕ) (hmn : m + 2 ≤ n)
    (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ (2 * m + 1) * (1 + r ^ 2 / a)⁻¹ ^ n) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, r ^ (2 * m + 1) * (1 + r ^ 2 / a)⁻¹ ^ n) =
      a ^ (m + 1) * (m.factorial * (n - m - 2).factorial : ℝ) /
        (2 * (n - 1).factorial)
```

Split the two conjuncts into separately named lemmas if that is more convenient; the
conjunction may then be a one-line corollary.

## Owned files

- New `PercLib/Analysis/RadialBetaIntegral.lean` (theorems only), its alphabetical import
  line in `PercLib.lean`, and the verbatim move of this card to `tasks/done/`.

## Allowed inputs

- Pinned Mathlib: the Beta function (`Complex.betaIntegral`, `Real.Gamma`), integration by
  parts and substitution on `Ioi`, and the power-integrability criteria on `Ioi`
  (`integrableOn_Ioi_rpow_of_lt` and relatives).
- `PercLib/Analysis/HomogeneousBallIntegrals.lean` for existing power-integral helpers.

## Stop condition

Done when both statements are proved with no `sorry`. A clean route: substitute `u = r²/a`
to reduce to `∫₀^∞ u^m (1+u)^(-n) du = m! (n-m-2)! / (n-1)!`, then either identify that
integral with `B(m+1, n-m-1)` or prove it by induction on `m` with one integration by parts
(the boundary terms vanish because `n ≥ m + 2`). Leave any higher-dimensional application
to other work.

## Hand-off

State which route was used, the Mathlib search for an existing Beta-of-the-second-kind
lemma, and the exact-head focused build.

Branch: `work/codex-pub-<agent>-radial-beta-power-integral`, targeting `claude/zen-lovelace-rvlcw2`.
