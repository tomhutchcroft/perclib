/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Monotonicity of the Riccati tail remainder

Ordering two errors almost everywhere on the positive tail orders their
normalized integrals and the corresponding profile quotients.

## Main results

* `riccati_tail_remainder_mono` orders the normalized integrals.
* `riccati_tail_remainder_congr` preserves equality for almost-everywhere equal errors.
* `riccati_tail_profile_mono` orders the profile quotients when both denominators
  are positive.
-/

@[expose] public section

open MeasureTheory Set

namespace PercLib.Analysis

/-- Ordering two integrable weighted errors by their underlying errors orders
the normalized Riccati tail integrals. -/
theorem riccati_tail_remainder_mono {h₁ h₂ : ℝ → ℝ} {α r : ℝ} (hα : 0 < α)
    (hr : 0 < r)
    (hi₁ : IntegrableOn (fun s : ℝ => h₁ s * s ^ (-α - 1)) (Ioi r))
    (hi₂ : IntegrableOn (fun s : ℝ => h₂ s * s ^ (-α - 1)) (Ioi r))
    (hord : h₁ ≤ᵐ[volume.restrict (Ioi r)] h₂) :
    α * r ^ α * (∫ s in Ioi r, h₁ s * s ^ (-α - 1)) ≤
      α * r ^ α * (∫ s in Ioi r, h₂ s * s ^ (-α - 1)) := by
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict hi₁ hi₂ ?_)
    (mul_nonneg hα.le (Real.rpow_nonneg hr.le _))
  filter_upwards [hord, ae_restrict_mem measurableSet_Ioi] with s hs hs_mem
  exact mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (hr.trans (mem_Ioi.mp hs_mem)).le _)

/-- Almost-everywhere equal tail errors give equal normalized remainders and
therefore the same quotient for any common leading profile. -/
theorem riccati_tail_remainder_congr {h₁ h₂ : ℝ → ℝ} {α r : ℝ}
    (heq : h₁ =ᵐ[volume.restrict (Ioi r)] h₂) :
    α * r ^ α * (∫ s in Ioi r, h₁ s * s ^ (-α - 1)) =
      α * r ^ α * (∫ s in Ioi r, h₂ s * s ^ (-α - 1)) := by
  refine congrArg (fun x => α * r ^ α * x) (integral_congr_ae ?_)
  filter_upwards [heq] with s hs
  rw [hs]

/-- The exact-profile quotient is monotone in the error on the positive tail. -/
theorem riccati_tail_profile_mono {h₁ h₂ : ℝ → ℝ} {α r P : ℝ} (hα : 0 < α)
    (hr : 0 < r) (hP : 0 < P)
    (hi₁ : IntegrableOn (fun s : ℝ => h₁ s * s ^ (-α - 1)) (Ioi r))
    (hi₂ : IntegrableOn (fun s : ℝ => h₂ s * s ^ (-α - 1)) (Ioi r))
    (hord : h₁ ≤ᵐ[volume.restrict (Ioi r)] h₂) :
    let z₁ := α * r ^ α * (∫ s in Ioi r, h₁ s * s ^ (-α - 1))
    let z₂ := α * r ^ α * (∫ s in Ioi r, h₂ s * s ^ (-α - 1))
    0 < 1 - z₁ → 0 < 1 - z₂ → P / (1 - z₁) ≤ P / (1 - z₂) := by
  intro z₁ z₂ _hz₁ hz₂
  have hz : z₁ ≤ z₂ := riccati_tail_remainder_mono hα hr hi₁ hi₂ hord
  exact div_le_div_of_nonneg_left hP.le hz₂ (sub_le_sub_left hz 1)

end PercLib.Analysis
