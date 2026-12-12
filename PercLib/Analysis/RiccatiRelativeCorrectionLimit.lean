/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # First-order relative Riccati correction

A vanishing normalized remainder transfers its first-order coefficient to
the relative correction of the exact profile quotient.

## Main results

* `riccati_relative_correction_limit` transfers the rescaled limit.
* `riccati_relative_correction_limit_of_eventually_eq_rpow` gives the power-decay case.
-/

@[expose] public section

open Filter
open scoped Topology

namespace PercLib.Analysis

/-- If the remainder vanishes and its rescaled value tends to `L`, the denominator
is eventually positive and the rescaled relative correction tends to `L`. -/
theorem riccati_relative_correction_limit {z q : ℝ → ℝ} {L : ℝ}
    (hz : Tendsto z atTop (𝓝 0))
    (hq : Tendsto (fun r => q r * z r) atTop (𝓝 L)) :
    (∀ᶠ r in atTop, 0 < 1 - z r) ∧
      Tendsto (fun r => q r * (1 / (1 - z r) - 1)) atTop (𝓝 L) := by
  have hden : Tendsto (fun r => 1 - z r) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hpos : ∀ᶠ r in atTop, 0 < 1 - z r :=
    hden.eventually (lt_mem_nhds zero_lt_one)
  have hquot : Tendsto (fun r => (q r * z r) / (1 - z r)) atTop (𝓝 L) := by
    have hdiv := hq.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at hdiv
    exact hdiv.congr fun r => Pi.div_apply _ _ r
  refine ⟨hpos, hquot.congr' ?_⟩
  filter_upwards [hpos] with r hr
  rw [div_sub_one hr.ne', sub_sub_cancel, mul_div_assoc]

/-- For an eventual remainder `k * r ^ (-δ)`, the relative correction rescaled by
`r ^ δ` tends to `k` for any real coefficient. -/
theorem riccati_relative_correction_limit_of_eventually_eq_rpow {z : ℝ → ℝ} {δ k : ℝ}
    (hδ : 0 < δ) (hz : z =ᶠ[atTop] fun r => k * r ^ (-δ)) :
    (∀ᶠ r in atTop, 0 < 1 - z r) ∧
      Tendsto (fun r => r ^ δ * (1 / (1 - z r) - 1)) atTop (𝓝 k) := by
  have hmodel : Tendsto (fun r => k * r ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul k
  refine riccati_relative_correction_limit (q := fun r => r ^ δ) (hmodel.congr' hz.symm) ?_
  refine (tendsto_const_nhds (x := k)).congr' ?_
  filter_upwards [hz, eventually_gt_atTop (0 : ℝ)] with r hrz hr
  rw [hrz, mul_left_comm (r ^ δ) k, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
    mul_one]

end PercLib.Analysis
