/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Radius and log-time linearization for the log-log marginal error

The reciprocal power of the normalized solution satisfies a linear equation
on the closed radius tail. Composition with the exponential gives the
log-time derivative on the corresponding closed half-line.

## Main result

* `marginal_ode_loglog_radius_linearization` gives both within derivatives.
-/

@[expose] public section

open Set

namespace PercLib.Analysis

/-- A positive solution with the log-log error gives the stated linear derivatives
in the radius and log-time coordinates, including both initial endpoints. -/
theorem marginal_ode_loglog_radius_linearization {a γ C r₀ : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (_hC : 0 < C) (hr₀ : 1 < r₀)
    (hgpos : ∀ r ∈ Ici r₀, 0 < g r)
    (hg : ∀ r ∈ Ici r₀, HasDerivWithinAt g
      ((a / r) * (1 - C * (r ^ (-a) * g r) ^ γ - 1 / (a * γ * Real.log r)) * g r)
      (Ici r₀) r) :
    let Z := fun r : ℝ ↦ (r ^ (-a) * g r) ^ (-γ)
    let W := fun t : ℝ ↦ Z (Real.exp t)
    (∀ r ∈ Ici r₀, HasDerivWithinAt Z (Z r / (r * Real.log r) + a * γ * C / r)
      (Ici r₀) r) ∧
      ∀ t ∈ Ici (Real.log r₀), HasDerivWithinAt W (W t / t + a * γ * C)
        (Ici (Real.log r₀)) t := by
  intro Z W
  have hr₀pos : 0 < r₀ := zero_lt_one.trans hr₀
  let u (r : ℝ) := r ^ (-a) * g r
  have hZ (r : ℝ) (hr : r ∈ Ici r₀) :
      HasDerivWithinAt Z (Z r / (r * Real.log r) + a * γ * C / r) (Ici r₀) r := by
    have hrpos : 0 < r := hr₀pos.trans_le hr
    have hlog : 0 < Real.log r := Real.log_pos (hr₀.trans_le hr)
    have hupos : 0 < u r := mul_pos (Real.rpow_pos_of_pos hrpos _) (hgpos r hr)
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ (-a)) (-a * r ^ (-a - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
    have hu : HasDerivWithinAt u
        (-a / r * (C * (u r) ^ γ + 1 / (a * γ * Real.log r)) * u r) (Ici r₀) r := by
      refine (hp.hasDerivWithinAt.fun_mul (hg r hr)).congr_deriv ?_
      dsimp only [u]
      rw [Real.rpow_sub_one hrpos.ne']
      ring
    have hpower : (u r) ^ (-γ - 1) * (u r) ^ γ * u r = 1 := by
      rw [← Real.rpow_add hupos, show -γ - 1 + γ = -1 by ring,
        Real.rpow_neg_one, inv_mul_cancel₀ hupos.ne']
    have hshift : (u r) ^ (-γ - 1) * u r = Z r := by
      rw [Real.rpow_sub_one hupos.ne', div_mul_cancel₀ _ hupos.ne']
    refine (hu.rpow_const (Or.inl hupos.ne')).congr_deriv ?_
    calc
      (-a / r * (C * (u r) ^ γ + 1 / (a * γ * Real.log r)) * u r) *
          (-γ) * (u r) ^ (-γ - 1) =
          ((u r) ^ (-γ - 1) * u r) / (r * Real.log r) +
            a * γ * C / r * ((u r) ^ (-γ - 1) * (u r) ^ γ * u r) := by
        field_simp [ha.ne', hγ.ne', hrpos.ne', hlog.ne']
        ring
      _ = Z r / (r * Real.log r) + a * γ * C / r := by rw [hshift, hpower, mul_one]
  refine ⟨hZ, ?_⟩
  intro t ht
  have hmaps : MapsTo Real.exp (Ici (Real.log r₀)) (Ici r₀) := by
    intro s hs
    have h := Real.exp_le_exp.mpr (show Real.log r₀ ≤ s from hs)
    rwa [Real.exp_log hr₀pos] at h
  have htpos : 0 < t := (Real.log_pos hr₀).trans_le ht
  refine ((hZ (Real.exp t) (hmaps ht)).comp t
    (Real.hasDerivAt_exp t).hasDerivWithinAt hmaps).congr_deriv ?_
  change (Z (Real.exp t) / (Real.exp t * Real.log (Real.exp t)) +
    a * γ * C / Real.exp t) * Real.exp t = Z (Real.exp t) / t + a * γ * C
  rw [Real.log_exp]
  field_simp [(Real.exp_pos t).ne', htpos.ne']

end PercLib.Analysis
