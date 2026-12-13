/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrated error for the second logarithm

The error `-1 / (a * γ * log r)` tends to zero at infinity, while the integral of
its absolute value against `dr / r` grows without bound.

## Main results

* `tendsto_neg_one_div_mul_log` gives the vanishing error.
* `integral_abs_neg_one_div_mul_log_div` evaluates the integral on a finite interval.
* `tendsto_integral_abs_neg_one_div_mul_log_div` proves divergence of those integrals.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PercLib.Analysis

/-- The logarithmic error tends to zero as the radius goes to infinity. -/
theorem tendsto_neg_one_div_mul_log {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    Tendsto (fun r : ℝ => -1 / (a * γ * Real.log r)) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => a * γ * Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (mul_pos ha hγ)
  simpa only [neg_div, one_div, Pi.inv_apply, neg_zero] using h.inv_tendsto_atTop.neg

/-- The integrated absolute error is a difference of second logarithms, including
the degenerate interval `R = r₀`. -/
theorem integral_abs_neg_one_div_mul_log_div {a γ r₀ R : ℝ} (ha : 0 < a) (hγ : 0 < γ)
    (hr₀ : 1 < r₀) (hR : r₀ ≤ R) :
    (∫ r in r₀..R, |-1 / (a * γ * Real.log r)| / r) =
      (Real.log (Real.log R) - Real.log (Real.log r₀)) / (a * γ) := by
  have hpos : ∀ r ∈ uIcc r₀ R, 1 < r := fun r hr => by
    rw [uIcc_of_le hR] at hr
    exact hr₀.trans_le hr.1
  have hderiv (r : ℝ) (hr : r ∈ uIcc r₀ R) :
      HasDerivAt (fun t : ℝ => Real.log (Real.log t) / (a * γ))
        (|-1 / (a * γ * Real.log r)| / r) r := by
    have hrpos := zero_lt_one.trans (hpos r hr)
    have hlpos := Real.log_pos (hpos r hr)
    have h := ((Real.hasDerivAt_log hrpos.ne').log hlpos.ne').div_const (a * γ)
    convert h using 1
    rw [abs_div, abs_neg, abs_one, abs_of_pos (mul_pos (mul_pos ha hγ) hlpos)]
    field_simp
  have hint : IntervalIntegrable (fun r : ℝ => |-1 / (a * γ * Real.log r)| / r)
      volume r₀ R := by
    refine ContinuousOn.intervalIntegrable fun r hr => ?_
    have hrpos := zero_lt_one.trans (hpos r hr)
    have hlpos := Real.log_pos (hpos r hr)
    have hden : ContinuousAt (fun t : ℝ => a * γ * Real.log t) r :=
      continuousAt_const.mul (Real.continuousAt_log hrpos.ne')
    exact (((continuousAt_const.div hden (mul_pos (mul_pos ha hγ) hlpos).ne').abs).div
      continuousAt_id hrpos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- The finite-interval integrals of the absolute error tend to positive infinity. -/
theorem tendsto_integral_abs_neg_one_div_mul_log_div {a γ r₀ : ℝ} (ha : 0 < a)
    (hγ : 0 < γ) (hr₀ : 1 < r₀) :
    Tendsto (fun R : ℝ => ∫ r in r₀..R, |-1 / (a * γ * Real.log r)| / r) atTop atTop := by
  have hlog : Tendsto (fun R : ℝ => Real.log (Real.log R)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsub : Tendsto (fun R : ℝ => Real.log (Real.log R) - Real.log (Real.log r₀))
      atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-Real.log (Real.log r₀)) hlog
  refine (hsub.atTop_div_const (mul_pos ha hγ)).congr' ?_
  filter_upwards [eventually_ge_atTop r₀] with R hR
  exact (integral_abs_neg_one_div_mul_log_div ha hγ hr₀ hR).symm

end PercLib.Analysis
