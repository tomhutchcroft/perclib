/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Reciprocal-power transfer for the marginal ODE

A positive linear growth limit in logarithmic time gives eventual
positivity and the normalized limit for the reciprocal-power profile.

## Main results

* `eventually_pos_log_time_of_tendsto_div` gives eventual positivity.
* `tendsto_marginal_ode_single_log_power_ratio` gives the profile ratio limit.
-/

@[expose] public section

open Filter
open scoped Topology

namespace PercLib.Analysis

/-- A positive limit of `W(t) / t` gives eventual positivity of `W(log r)`
and its comparison scale. -/
theorem eventually_pos_log_time_of_tendsto_div {W : ℝ → ℝ} {D : ℝ}
    (hD : 0 < D) (hW : Tendsto (fun t : ℝ ↦ W t / t) atTop (𝓝 D)) :
    ∀ᶠ r in atTop, 0 < W (Real.log r) ∧ 0 < D * Real.log r := by
  have hlog := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have hratio := (hW.comp Real.tendsto_log_atTop).eventually (lt_mem_nhds hD)
  filter_upwards [hlog, hratio] with r hr hratio
  exact ⟨(div_pos_iff_of_pos_right hr).mp hratio, mul_pos hD hr⟩

/-- The reciprocal-power profile divided by its predicted single-log scale
converges to one. -/
theorem tendsto_marginal_ode_single_log_power_ratio {W : ℝ → ℝ} {D : ℝ}
    (hD : 0 < D) (hW : Tendsto (fun t : ℝ ↦ W t / t) atTop (𝓝 D))
    (a γ : ℝ) (_hγ : 0 < γ) :
    Tendsto (fun r : ℝ ↦ (r ^ a * W (Real.log r) ^ (-1 / γ)) /
      (r ^ a * (D * Real.log r) ^ (-1 / γ))) atTop (𝓝 1) := by
  have hnormalized : Tendsto (fun r : ℝ ↦ W (Real.log r) / (D * Real.log r)) atTop (𝓝 1) := by
    have h := (hW.comp Real.tendsto_log_atTop).div_const D
    rw [div_self hD.ne'] at h
    refine h.congr fun r ↦ ?_
    change (W (Real.log r) / Real.log r) / D = W (Real.log r) / (D * Real.log r)
    rw [div_div, mul_comm (Real.log r) D]
  have hpower : Tendsto (fun r : ℝ ↦ (W (Real.log r) / (D * Real.log r)) ^ (-1 / γ))
      atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hnormalized.rpow_const (p := -1 / γ) (Or.inl one_ne_zero)
  refine hpower.congr' ?_
  filter_upwards [eventually_pos_log_time_of_tendsto_div hD hW,
    eventually_gt_atTop (0 : ℝ)] with r hpos hr
  rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr a).ne', Real.div_rpow hpos.1.le hpos.2.le]

end PercLib.Analysis
