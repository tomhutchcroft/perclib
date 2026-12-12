/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LogExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Reciprocal-power transfer for the second logarithm

A positive limit for the ratio of `W` to `log r * log (log r)` gives eventual
positivity of `W` and identifies the contribution of its reciprocal power.

## Main results

* `eventually_pos_of_tendsto_div_log_mul_loglog` gives eventual positivity of
  the scale and of `W`.
* `tendsto_mul_rpow_neg_div_of_tendsto_div_log_mul_loglog` transfers the scalar
  limit to the normalized reciprocal power.
-/

@[expose] public section

open Filter
open scoped Topology

namespace PercLib.Analysis

/-- A positive limiting ratio gives eventual positivity of both the logarithmic
scale and the numerator. -/
theorem eventually_pos_of_tendsto_div_log_mul_loglog {W : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun r : ℝ => W r / (Real.log r * Real.log (Real.log r))) atTop (𝓝 d)) :
    ∀ᶠ r in atTop, 0 < Real.log r * Real.log (Real.log r) ∧ 0 < W r := by
  have hscale : ∀ᶠ r in atTop, 0 < Real.log r * Real.log (Real.log r) := by
    simpa only [Real.rpow_zero, Real.rpow_one, one_mul] using
      eventually_pos_rpow_mul_log_rpow_mul_log_log_rpow 0 1 1
  filter_upwards [hscale, h.eventually (lt_mem_nhds hd)] with r hs hr
  exact ⟨hs, (div_pos_iff_of_pos_right hs).1 hr⟩

/-- Normalizing the reciprocal-power solution by its predicted scale gives a ratio
converging to one. -/
theorem tendsto_mul_rpow_neg_div_of_tendsto_div_log_mul_loglog {W : ℝ → ℝ}
    {a γ d : ℝ} (_ha : 0 < a) (_hγ : 0 < γ) (hd : 0 < d)
    (h : Tendsto (fun r : ℝ => W r / (Real.log r * Real.log (Real.log r))) atTop (𝓝 d)) :
    let H := fun r : ℝ => Real.log r * Real.log (Real.log r)
    Tendsto (fun r : ℝ => (r ^ a * W r ^ (-1 / γ)) /
      (r ^ a * (d * H r) ^ (-1 / γ))) atTop (𝓝 1) := by
  intro H
  have hn : Tendsto (fun r : ℝ => (W r / H r) / d) atTop (𝓝 1) := by
    simpa only [div_self hd.ne'] using h.div_const d
  have hp : Tendsto (fun r : ℝ => ((W r / H r) / d) ^ (-1 / γ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using
      Filter.Tendsto.rpow_const (p := -1 / γ) hn (Or.inl one_ne_zero)
  refine hp.congr' ?_
  filter_upwards [eventually_pos_of_tendsto_div_log_mul_loglog hd h,
    eventually_gt_atTop (0 : ℝ)] with r hpos hr
  have hscale : 0 < H r := hpos.1
  have hrad : 0 < r ^ a := Real.rpow_pos_of_pos hr a
  rw [mul_div_mul_left _ _ hrad.ne',
    ← Real.div_rpow hpos.2.le (mul_pos hd hscale).le, div_div, mul_comm (H r) d]

end PercLib.Analysis
