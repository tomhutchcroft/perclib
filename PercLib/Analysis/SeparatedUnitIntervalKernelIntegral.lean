/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.InverseSquareBlock

/-!
# An inverse-square integral over separated unit intervals

This file evaluates the scalar kernel integral in the separated unit-interval
example for nearly independent walks.

## Main results

* `integral_inv_sq_separated_unit_intervals_inner` evaluates the inner integral.
* `integral_inv_sq_separated_unit_intervals` gives the logarithmic formula.
* `integral_inv_sq_separated_unit_intervals_one` gives its unit-gap value.
-/

@[expose] public section

open MeasureTheory Set intervalIntegral

namespace PercLib.Analysis

/-- The inner inverse-square integral is the difference of its endpoint reciprocals. -/
theorem integral_inv_sq_separated_unit_intervals_inner (g u : ℝ) (hg : 0 < g)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ v in 1 + g..2 + g, ((v - u) ^ 2)⁻¹) =
      (1 + g - u)⁻¹ - (2 + g - u)⁻¹ := by
  have hb : 0 < 1 + g - u := by linarith [hu.2]
  calc
    _ = ∫ y in (0 : ℝ)..1, ((1 + g + y - u) ^ 2)⁻¹ := by
      rw [show 2 + g = 1 + g + 1 by ring]
      simpa only [add_zero] using (integral_comp_add_left (a := (0 : ℝ)) (b := 1)
        (fun v : ℝ => ((v - u) ^ 2)⁻¹) (1 + g)).symm
    _ = ∫ y in (0 : ℝ)..1, 1 / ((1 + g - u) + y) ^ 2 := by
      apply integral_congr
      intro y _
      change ((1 + g + y - u) ^ 2)⁻¹ = 1 / (1 + g - u + y) ^ 2
      rw [one_div, show 1 + g + y - u = 1 + g - u + y by ring]
    _ = (1 + g - u)⁻¹ - ((1 + g - u) + 1)⁻¹ := by
      simpa only [one_div] using integral_one_div_add_sq hb zero_le_one
    _ = _ := by rw [show 1 + g - u + 1 = 2 + g - u by ring]

/-- The inverse-square kernel integrated across two unit intervals separated by a positive gap. -/
theorem integral_inv_sq_separated_unit_intervals (g : ℝ) (hg : 0 < g) :
    (∫ u in (0 : ℝ)..1, ∫ v in 1 + g..2 + g, ((v - u) ^ 2)⁻¹) =
      Real.log ((1 + g) ^ 2 / (g * (g + 2))) := by
  have hinner (u : ℝ) :
      (∫ v in 1 + g..2 + g, ((v - u) ^ 2)⁻¹) =
        ∫ y in (0 : ℝ)..1, ((g + (1 - u) + y) ^ 2)⁻¹ := by
    calc
      _ = ∫ y in (0 : ℝ)..1, ((1 + g + y - u) ^ 2)⁻¹ := by
        rw [show 2 + g = 1 + g + 1 by ring]
        simpa only [add_zero] using (integral_comp_add_left (a := (0 : ℝ)) (b := 1)
          (fun v : ℝ => ((v - u) ^ 2)⁻¹) (1 + g)).symm
      _ = _ := by
        apply integral_congr
        intro y _
        change ((1 + g + y - u) ^ 2)⁻¹ = ((g + (1 - u) + y) ^ 2)⁻¹
        rw [show 1 + g + y - u = g + (1 - u) + y by ring]
  simp_rw [hinner]
  calc
    (∫ u in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((g + (1 - u) + y) ^ 2)⁻¹) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((g + x + y) ^ 2)⁻¹ := by
      simpa only [sub_self, sub_zero] using integral_comp_sub_left
          (fun x : ℝ => ∫ y in (0 : ℝ)..1, ((g + x + y) ^ 2)⁻¹)
          (a := (0 : ℝ)) (b := 1) 1
    _ = Real.log ((g + 1) ^ 2 / (g * (g + 2 * 1))) := by
      simpa only [one_div] using
        (integral_integral_one_div_add_add_sq (a := g) (A := 1) hg zero_le_one)
    _ = Real.log ((1 + g) ^ 2 / (g * (g + 2))) := by ring_nf

/-- At unit separation, the inverse-square kernel integral is `log (4 / 3)`. -/
theorem integral_inv_sq_separated_unit_intervals_one :
    (∫ u in (0 : ℝ)..1, ∫ v in 2..3, ((v - u) ^ 2)⁻¹) = Real.log (4 / 3) := by
  convert integral_inv_sq_separated_unit_intervals 1 (by norm_num) using 1 <;> norm_num

end PercLib.Analysis
