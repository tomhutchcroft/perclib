/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Quadratic relative Riccati correction

Subtracting the constant and linear contributions from the exact profile
quotient leaves the square of the remainder divided by the same denominator.

## Main results

* `riccati_quadratic_relative_correction_limit` transfers the rescaled quadratic limit.
* `riccati_quadratic_relative_correction_limit_of_eventually_eq_rpow` gives the power-decay case.
-/

@[expose] public section

open Filter
open scoped Topology

namespace PercLib.Analysis

/-- The rescaled relative correction after subtracting the linear term has the
same limit as the rescaled square of the vanishing remainder. -/
theorem riccati_quadratic_relative_correction_limit {z q : ℝ → ℝ} {L : ℝ}
    (hz : Tendsto z atTop (𝓝 0))
    (hq : Tendsto (fun r => q r * (z r) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun r => q r * (1 / (1 - z r) - 1 - z r)) atTop (𝓝 L) := by
  have hden : Tendsto (fun r => 1 - z r) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hquot : Tendsto (fun r => q r * (z r) ^ 2 / (1 - z r)) atTop (𝓝 L) := by
    have hdiv := hq.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at hdiv
    exact hdiv.congr fun r => Pi.div_apply _ _ r
  refine hquot.congr' ?_
  filter_upwards [hden.eventually (lt_mem_nhds zero_lt_one)] with r hr
  have hne : 1 - z r ≠ 0 := hr.ne'
  have hidentity : 1 / (1 - z r) - 1 - z r = (z r) ^ 2 / (1 - z r) := by
    rw [div_sub_one hne, sub_sub_cancel]
    apply (eq_div_iff hne).2
    rw [sub_mul, div_mul_cancel₀ _ hne]
    ring
  rw [hidentity, mul_div_assoc]

/-- If the remainder is eventually `k * r ^ (-δ)`, rescaling its quadratic
correction by `r ^ (2 * δ)` yields the limit `k ^ 2`. -/
theorem riccati_quadratic_relative_correction_limit_of_eventually_eq_rpow
    {z : ℝ → ℝ} {δ k : ℝ} (hδ : 0 < δ) (hz : z =ᶠ[atTop] fun r => k * r ^ (-δ)) :
    Tendsto (fun r => r ^ (2 * δ) * (1 / (1 - z r) - 1 - z r)) atTop (𝓝 (k ^ 2)) := by
  have hmodel : Tendsto (fun r => k * r ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul k
  refine riccati_quadratic_relative_correction_limit
    (q := fun r => r ^ (2 * δ)) (hmodel.congr' hz.symm) ?_
  refine (tendsto_const_nhds (x := k ^ 2)).congr' ?_
  filter_upwards [hz, eventually_gt_atTop (0 : ℝ)] with r hrz hr
  have hpower : r ^ (2 * δ) * (r ^ (-δ)) ^ 2 = 1 := by
    rw [pow_two, ← Real.rpow_add hr (-δ) (-δ), ← Real.rpow_add hr,
      show 2 * δ + (-δ + -δ) = 0 by ring, Real.rpow_zero]
  rw [hrz, mul_pow, mul_left_comm (r ^ (2 * δ)), hpower, mul_one]

end PercLib.Analysis
