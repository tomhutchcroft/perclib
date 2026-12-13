/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring

/-! # Log-time normalization of the marginal ODE

The exponential change of variables and removal of the leading power give a
within derivative on the closed log-time half-line.

## Main results

* `marginal_ode_log_time_normalization` gives positivity and the normalized derivative.
-/

@[expose] public section

open Set

namespace PercLib.Analysis

/-- Removing the leading power from the marginal profile gives the positive
normalized unknown and its within derivative, including at the initial time. -/
theorem marginal_ode_log_time_normalization {g E δ : ℝ → ℝ} {a γ C r₀ : ℝ}
    (_ha : 0 < a) (_hγ : 0 < γ) (_hC : 0 < C) (hr₀ : 1 < r₀)
    (hgpos : ∀ r ∈ Ici r₀, 0 < g r)
    (hg : ∀ r ∈ Ici r₀, HasDerivWithinAt g
      ((a / r) * (1 - (C + E r) * (r ^ (-a) * g r) ^ γ + δ r) * g r) (Ici r₀) r)
    {t : ℝ} (ht : Real.log r₀ ≤ t) :
    let u := fun s : ℝ ↦ Real.exp (-a * s) * g (Real.exp s)
    0 < u t ∧ HasDerivWithinAt u
      (a * u t * (δ (Real.exp t) - (C + E (Real.exp t)) * u t ^ γ)) (Ici (Real.log r₀)) t := by
  intro u
  have hmaps : MapsTo Real.exp (Ici (Real.log r₀)) (Ici r₀) := by
    intro s hs
    have h := Real.exp_le_exp.mpr (show Real.log r₀ ≤ s from hs)
    rwa [Real.exp_log (zero_lt_one.trans hr₀)] at h
  have ht' : Real.exp t ∈ Ici r₀ := hmaps (mem_Ici.mpr ht)
  refine ⟨mul_pos (Real.exp_pos _) (hgpos _ ht'), ?_⟩
  have hpow : Real.exp t ^ (-a) * g (Real.exp t) = u t := by
    dsimp only [u]
    rw [← Real.exp_mul, mul_comm t (-a)]
  have hcomp := (hg _ ht').comp t (Real.hasDerivAt_exp t).hasDerivWithinAt hmaps
  rw [hpow] at hcomp
  have hscaled :
      (a / Real.exp t) * (1 - (C + E (Real.exp t)) * u t ^ γ + δ (Real.exp t)) *
        g (Real.exp t) * Real.exp t =
      a * (1 - (C + E (Real.exp t)) * u t ^ γ + δ (Real.exp t)) * g (Real.exp t) := by
    calc
      _ = (a * (1 - (C + E (Real.exp t)) * u t ^ γ + δ (Real.exp t)) *
          g (Real.exp t)) / Real.exp t * Real.exp t := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := div_mul_cancel₀ _ (Real.exp_pos t).ne'
  rw [hscaled] at hcomp
  have hfactor : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-a * s))
      (Real.exp (-a * t) * (-a)) (Ici (Real.log r₀)) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (-a)).exp).hasDerivWithinAt
  have hprod := hfactor.fun_mul hcomp
  convert hprod using 1
  · simp only [u, Function.comp_apply]
  · simp only [u, Function.comp_apply]
    ring

end PercLib.Analysis
