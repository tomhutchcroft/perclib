---
id: radial-integral-coordinate-space
title: Polar coordinates for radial functions on Fin d → ℝ
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: maintainer
priority: high
---

# Polar coordinates for radial functions on Fin d → ℝ

## Goal

Mathlib's polar-coordinate formula for radial functions
(`integral_fun_norm_addHaar`, `integrable_fun_norm_addHaar`) is stated on an inner product
space such as `EuclideanSpace ℝ (Fin d)`. Much of PercLib works on plain coordinates
`Fin d → ℝ` with product Lebesgue measure, where the norm is the sup norm, so radial
functions must be written with `√(∑ i, w i ^ 2)`. This card transports the formula to that
setting and records the even-dimensional constant explicitly.

Reference: G. B. Folland, *Real Analysis*, Theorem 2.49 and Proposition 2.54.

## Target

Let `d ≥ 1` and `f : ℝ → ℝ`. Writing `|w| = √(∑ i, w i ^ 2)` for `w : Fin d → ℝ`:

1. `w ↦ f |w|` is integrable on `Fin d → ℝ` if and only if `r ↦ r^(d-1) f(r)` is integrable
   on `(0, ∞)`;
2. `∫ f |w| dw = d · vol(B_d) · ∫_{(0,∞)} r^(d-1) f(r) dr`, where `vol(B_d)` is the real volume
   of the Euclidean unit ball;
3. for `d = 2k` with `k ≥ 1`, the constant is `d · vol(B_d) = 2π^k / (k-1)!`.

No measurability hypothesis on `f` is needed (both sides use the totalized conventions).

Lean sketch (checked to elaborate against the pinned Mathlib):

```lean
theorem integrable_and_integral_fun_sqrt_sum_sq (d : ℕ) (hd : 1 ≤ d) (f : ℝ → ℝ) :
    (Integrable (fun w : Fin d → ℝ => f (Real.sqrt (∑ i, w i ^ 2))) ↔
      IntegrableOn (fun r : ℝ => r ^ (d - 1) * f r) (Ioi 0)) ∧
    (∫ w : Fin d → ℝ, f (Real.sqrt (∑ i, w i ^ 2))) =
      d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ r : ℝ in Ioi 0, r ^ (d - 1) * f r

theorem integral_fun_sqrt_sum_sq_even (k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ) :
    (∫ w : Fin (2 * k) → ℝ, f (Real.sqrt (∑ i, w i ^ 2))) =
      2 * Real.pi ^ k / (k - 1).factorial *
        ∫ r : ℝ in Ioi 0, r ^ (2 * k - 1) * f r
```

## Owned files

- New `PercLib/Analysis/RadialIntegralCoordinates.lean` (theorems only), its alphabetical
  import line in `PercLib.lean`, and the verbatim move of this card to `tasks/done/`.

## Allowed inputs

- Pinned Mathlib: `integral_fun_norm_addHaar`, `integrable_fun_norm_addHaar`,
  `InnerProductSpace.volume_ball_of_dim_even`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`
  and `EuclideanSpace.norm_eq`.
- `PercLib/Analysis/LatticePowerSums.lean` for existing `toLp 2` norm manipulations.

## Stop condition

Done when the three items are proved with no `sorry`. Transport along the
measure-preserving equivalence between `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`, identify
`√(∑ i, w i ^ 2)` with the Euclidean norm, then apply the Mathlib polar formula; the
even-dimensional constant follows from `volume_ball_of_dim_even` and
`k · π^k / k! = π^k/(k-1)!`. If the transport lemma already exists in Mathlib or PercLib under
another name, use it and say so.

## Hand-off

List the reuse search, the name of the measure-preserving equivalence used, and the
exact-head focused build.

Branch: `work/codex-pub-<agent>-radial-integral-coordinate-space`, targeting `claude/zen-lovelace-rvlcw2`.
