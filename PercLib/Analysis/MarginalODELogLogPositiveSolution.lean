/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import PercLib.Analysis.MarginalODELogLogScalar

/-! # The explicit positive solution for the log-log marginal error

The explicit log-time profile solves the transformed linear equation.
Taking its negative reciprocal power and restoring the leading radius power
gives the prescribed initial value and the derivative on the closed radius tail.

## Main results

* `marginal_loglog_scalar_hasDerivWithinAt` differentiates the explicit scalar.
* `marginal_ode_loglog_positive_solution` verifies the radius-domain solution.
-/

@[expose] public section

open Set

namespace PercLib.Analysis

/-- The explicit scalar has the transformed derivative at each point of the closed tail. -/
theorem marginal_loglog_scalar_hasDerivWithinAt {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (d w₀ : ℝ) :
    let W := fun s : ℝ ↦ s * (w₀ / t₀ + d * Real.log (s / t₀))
    HasDerivWithinAt W (W t / t + d) (Ici t₀) t := by
  intro W
  have htpos : 0 < t := ht₀.trans_le ht
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / t₀)) (1 / t) t := by
    have h := ((hasDerivAt_id t).div_const t₀).log (div_ne_zero htpos.ne' ht₀.ne')
    convert h using 1
    · ext s
      rfl
    · simp only [id_eq]
      field_simp [htpos.ne', ht₀.ne']
  have hbracket := (hlog.const_mul d).const_add (w₀ / t₀)
  refine ((hasDerivAt_id t).fun_mul hbracket).hasDerivWithinAt.congr_deriv ?_
  dsimp [W]
  field_simp [htpos.ne', ht₀.ne']

/-- The explicit log-log profile gives a positive solution of the marginal equation with the
specified initial value and the derivative within the closed radius domain. -/
theorem marginal_ode_loglog_positive_solution {a γ C g₀ r₀ : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hC : 0 < C) (hg₀ : 0 < g₀) (hr₀ : 1 < r₀) :
    let t₀ := Real.log r₀
    let w₀ := (r₀ ^ (-a) * g₀) ^ (-γ)
    let d := a * γ * C
    let W := fun t : ℝ ↦ t * (w₀ / t₀ + d * Real.log (t / t₀))
    let g := fun r : ℝ ↦ r ^ a * (W (Real.log r)) ^ (-1 / γ)
    g r₀ = g₀ ∧ (∀ r ∈ Ici r₀, 0 < g r) ∧
      ∀ r ∈ Ici r₀, HasDerivWithinAt g
        ((a / r) * (1 - C * (r ^ (-a) * g r) ^ γ - 1 / (a * γ * Real.log r)) * g r)
        (Ici r₀) r := by
  intro t₀ w₀ d W g
  have hr₀pos : 0 < r₀ := zero_lt_one.trans hr₀
  have ht₀ : 0 < t₀ := Real.log_pos hr₀
  have hd : 0 < d := mul_pos (mul_pos ha hγ) hC
  have hw₀ : 0 < w₀ := Real.rpow_pos_of_pos
    (mul_pos (Real.rpow_pos_of_pos hr₀pos _) hg₀) _
  have hW₀ : W t₀ = w₀ := marginal_loglog_scalar_at_initial ht₀ d w₀
  have hWpos (t : ℝ) (ht : t₀ ≤ t) : 0 < W t := marginal_loglog_scalar_pos hd ht₀ hw₀ ht
  have hscale (r : ℝ) (hr : 0 < r) : r ^ a * r ^ (-a) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hinit : g r₀ = g₀ := by
    change r₀ ^ a * (W t₀) ^ (-1 / γ) = g₀
    rw [hW₀]
    change r₀ ^ a * ((r₀ ^ (-a) * g₀) ^ (-γ)) ^ (-1 / γ) = g₀
    have hbase := (mul_pos (Real.rpow_pos_of_pos hr₀pos (-a)) hg₀).le
    rw [← Real.rpow_mul hbase, show -γ * (-1 / γ) = 1 by field_simp [hγ.ne'],
      Real.rpow_one, ← mul_assoc, hscale r₀ hr₀pos, one_mul]
  have htime (r : ℝ) (hr : r ∈ Ici r₀) : t₀ ≤ Real.log r :=
    Real.log_le_log hr₀pos hr
  refine ⟨hinit, ?_, ?_⟩
  · intro r hr
    exact mul_pos (Real.rpow_pos_of_pos (hr₀pos.trans_le hr) _)
      (Real.rpow_pos_of_pos (hWpos _ (htime r hr)) _)
  · intro r hr
    have hrpos : 0 < r := hr₀pos.trans_le hr
    have htpos : 0 < Real.log r := ht₀.trans_le (htime r hr)
    let V := fun s : ℝ ↦ W (Real.log s)
    have hVpos : 0 < V r := hWpos _ (htime r hr)
    have hlog := (Real.hasDerivAt_log hrpos.ne').hasDerivWithinAt (s := Ici r₀)
    have hV : HasDerivWithinAt V ((V r / Real.log r + d) * r⁻¹) (Ici r₀) r :=
      (marginal_loglog_scalar_hasDerivWithinAt ht₀ (htime r hr) d w₀).comp r hlog htime
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ a) (a * r ^ (a - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')
    have hpow : (r ^ (-a) * g r) ^ γ = (V r)⁻¹ := by
      have hcancel : r ^ (-a) * g r = (V r) ^ (-1 / γ) := by
        change r ^ (-a) * (r ^ a * (V r) ^ (-1 / γ)) = (V r) ^ (-1 / γ)
        rw [← mul_assoc, mul_comm (r ^ (-a)) (r ^ a), hscale r hrpos, one_mul]
      rw [hcancel, ← Real.rpow_mul hVpos.le,
        show -1 / γ * γ = -1 by field_simp [hγ.ne'], Real.rpow_neg_one]
    refine (hp.hasDerivWithinAt.fun_mul (hV.rpow_const (Or.inl hVpos.ne'))).congr_deriv ?_
    rw [hpow, Real.rpow_sub_one hrpos.ne', Real.rpow_sub_one hVpos.ne']
    change _ = (a / r) * (1 - C * (V r)⁻¹ - 1 / (a * γ * Real.log r)) *
      (r ^ a * (V r) ^ (-1 / γ))
    dsimp only [d]
    field_simp [ha.ne', hγ.ne', hrpos.ne', htpos.ne', hVpos.ne']
    ring

end PercLib.Analysis
