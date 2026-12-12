/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Scalar normalization for the second logarithm

The explicit transformed scalar is positive on its initial half-line. Its quotient by
`t * Real.log t` has a finite limit, which also gives the normalization in the
original radius.

## Main results

* `marginal_loglog_scalar_at_initial` and `marginal_loglog_scalar_pos` give the
  initial value and positivity.
* `tendsto_marginal_loglog_scalar_div` and `tendsto_marginal_loglog_scalar_div_comp_log`
  give the limits in the transformed and original radius.
-/

@[expose] public section

open Filter
open scoped Topology

namespace PercLib.Analysis

/-- The explicit transformed scalar attains its prescribed initial value. -/
theorem marginal_loglog_scalar_at_initial {t₀ : ℝ} (ht₀ : 0 < t₀) (d w₀ : ℝ) :
    t₀ * (w₀ / t₀ + d * Real.log (t₀ / t₀)) = w₀ := by
  rw [div_self ht₀.ne', Real.log_one, mul_zero, add_zero, mul_comm t₀,
    div_mul_cancel₀ _ ht₀.ne']

/-- The explicit scalar stays positive on the entire half-line starting at `t₀`. -/
theorem marginal_loglog_scalar_pos {d t₀ w₀ t : ℝ} (hd : 0 < d) (ht₀ : 0 < t₀)
    (hw₀ : 0 < w₀) (ht : t₀ ≤ t) :
    0 < t * (w₀ / t₀ + d * Real.log (t / t₀)) := by
  have hlog : 0 ≤ Real.log (t / t₀) :=
    Real.log_nonneg ((le_div_iff₀ ht₀).2 (by simpa only [one_mul] using ht))
  exact mul_pos (ht₀.trans_le ht) (add_pos_of_pos_of_nonneg (div_pos hw₀ ht₀)
    (mul_nonneg hd.le hlog))

/-- The transformed scalar divided by `t * log t` converges to the forcing coefficient. -/
theorem tendsto_marginal_loglog_scalar_div {d t₀ w₀ : ℝ} (_hd : 0 < d) (ht₀ : 0 < t₀)
    (_hw₀ : 0 < w₀) :
    Tendsto (fun t : ℝ => (t * (w₀ / t₀ + d * Real.log (t / t₀))) /
      (t * Real.log t)) atTop (𝓝 d) := by
  let c := w₀ / t₀ - d * Real.log t₀
  have hc : Tendsto (fun t : ℝ => c / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim : Tendsto (fun t : ℝ => d + c / Real.log t) atTop (𝓝 d) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := d)).add hc
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hpos : 0 < t := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  rw [Real.log_div hpos.ne' ht₀.ne']
  dsimp only [c]
  field_simp [hpos.ne', hlog.ne']
  ring

/-- Substitution of `t = log r` gives the second-logarithm normalization in radius `r`. -/
theorem tendsto_marginal_loglog_scalar_div_comp_log {d t₀ w₀ : ℝ} (hd : 0 < d)
    (ht₀ : 0 < t₀) (hw₀ : 0 < w₀) :
    Tendsto (fun r : ℝ => (Real.log r * (w₀ / t₀ + d * Real.log (Real.log r / t₀))) /
      (Real.log r * Real.log (Real.log r))) atTop (𝓝 d) :=
  (tendsto_marginal_loglog_scalar_div hd ht₀ hw₀).comp Real.tendsto_log_atTop

end PercLib.Analysis
