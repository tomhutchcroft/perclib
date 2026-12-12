/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The large-gap logarithm for separated intervals

This file evaluates and normalizes the scalar logarithm arising in the
separated unit-interval example for nearly independent walks.

## Main results

* `log_sq_add_one_div_mul_add_two` rewrites the scalar in `log (1 + x)` form.
* `tendsto_sq_mul_log_sq_add_one_div_mul_add_two` gives its normalized limit.
-/

@[expose] public section

open Filter

namespace PercLib.Analysis

/-- The separated-interval scalar has the standard `log (1 + x)` form. -/
theorem log_sq_add_one_div_mul_add_two (g : ℝ) (hg : 0 < g) :
    Real.log ((1 + g) ^ 2 / (g * (g + 2))) =
      Real.log (1 + 1 / (g * (g + 2))) := by
  congr 1
  field_simp [hg.ne', (by positivity : g + 2 ≠ 0)]
  ring

/-- The separated-interval logarithm is asymptotic to `g⁻²` as the gap tends to infinity. -/
theorem tendsto_sq_mul_log_sq_add_one_div_mul_add_two :
    Tendsto (fun g : ℝ =>
      g ^ 2 * Real.log ((1 + g) ^ 2 / (g * (g + 2)))) atTop (nhds 1) := by
  have hden : Tendsto (fun g : ℝ => g + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_id
  have hprod : Tendsto (fun g : ℝ => g * (g + 2)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ hden
  have hfactor : Tendsto (fun g : ℝ => g ^ 2 / (g * (g + 2))) atTop (nhds 1) := by
    have hsub : Tendsto (fun g : ℝ => 1 - 2 / (g + 2)) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    apply hsub.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    field_simp [hg.ne']
    ring
  have hcore : Tendsto (fun g : ℝ =>
      (g * (g + 2)) * Real.log (1 + 1 / (g * (g + 2)))) atTop (nhds 1) :=
    (Real.tendsto_mul_log_one_add_div_atTop 1).comp hprod
  have hnormalized : Tendsto (fun g : ℝ =>
      g ^ 2 * Real.log (1 + 1 / (g * (g + 2)))) atTop (nhds 1) := by
    have hmul : Tendsto (fun g : ℝ =>
        (g ^ 2 / (g * (g + 2))) *
          ((g * (g + 2)) * Real.log (1 + 1 / (g * (g + 2))))) atTop (nhds 1) := by
      simpa only [one_mul] using hfactor.mul hcore
    apply hmul.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    field_simp [hg.ne']
  apply hnormalized.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
  rw [log_sq_add_one_div_mul_add_two g hg]

end PercLib.Analysis
