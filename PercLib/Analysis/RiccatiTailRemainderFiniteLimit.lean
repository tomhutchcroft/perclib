/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.RiccatiComparison

/-! # Finite limits of the Riccati tail remainder

The normalized kernel has mass one on every positive tail. Centering the
error at its limiting constant therefore reduces its normalized limit to
the vanishing-error case.

## Main results

* `tendsto_riccati_tail_remainder_of_tendsto` transfers the finite error limit.
* `riccati_tail_reciprocal_of_tendsto` gives eventual denominator positivity and
  the reciprocal limit when the error limit is below one.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PercLib.Analysis

/-- The normalized Riccati tail remainder has the same finite limit as the error. -/
theorem tendsto_riccati_tail_remainder_of_tendsto {h : ℝ → ℝ} {α r₀ C L : ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) (hmeas : Measurable ((Ici r₀).domRestrict h))
    (hC : ∀ s, r₀ ≤ s → |h s| ≤ C) (hlim : Tendsto h atTop (𝓝 L)) :
    Tendsto (fun r => α * r ^ α * ∫ s in Ioi r, h s * s ^ (-α - 1)) atTop (𝓝 L) := by
  have hcenter : Tendsto (fun s => h s - L) atTop (𝓝 0) := by
    simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := L))
  have hlimit : Tendsto (fun r => L + α * r ^ α *
      ∫ s in Ioi r, (h s - L) * s ^ (-α - 1)) atTop (𝓝 L) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L)).add (tendsto_rpow_mul_integral_Ioi_mul_rpow_neg hα hcenter)
  refine hlimit.congr' ?_
  filter_upwards [eventually_ge_atTop r₀] with r hr
  have hrpos : 0 < r := hr₀.trans_le hr
  have hsub : Ioi r ⊆ Ici r₀ := fun s hs => mem_Ici.mpr (hr.trans (mem_Ioi.mp hs).le)
  have hae : AEStronglyMeasurable h (volume.restrict (Ioi r)) :=
    (aestronglyMeasurable_restrict_Ici_of_measurable_domRestrict hmeas).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hhint := integrableOn_Ioi_mul_rpow_neg_of_bound hrpos hα hae
    (fun s hs => hC s (hr.trans hs))
  have hexp : -α - 1 < -1 := by linarith only [hα]
  have hcint := (integrableOn_Ioi_rpow_of_lt hexp hrpos).const_mul L
  have hsplit : (∫ s in Ioi r, (h s - L) * s ^ (-α - 1)) =
      (∫ s in Ioi r, h s * s ^ (-α - 1)) - (∫ s in Ioi r, L * s ^ (-α - 1)) := by
    rw [← integral_sub hhint hcint]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => sub_mul (h s) L _
  have hconst : α * r ^ α * (∫ s in Ioi r, L * s ^ (-α - 1)) = L := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hrpos,
      show -α - 1 + 1 = -α by ring, neg_div_neg_eq, Real.rpow_neg hrpos.le]
    field_simp [hα.ne', (Real.rpow_pos_of_pos hrpos α).ne']
  rw [hsplit, mul_sub, hconst]
  ring

/-- If the limiting error is below one, the exact-profile denominator is eventually
positive and its reciprocal tends to the reciprocal of the limiting denominator. -/
theorem riccati_tail_reciprocal_of_tendsto {h : ℝ → ℝ} {α r₀ C L : ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) (hmeas : Measurable ((Ici r₀).domRestrict h))
    (hC : ∀ s, r₀ ≤ s → |h s| ≤ C) (hlim : Tendsto h atTop (𝓝 L)) (hL : L < 1) :
    let z := fun r : ℝ => α * r ^ α * ∫ s in Ioi r, h s * s ^ (-α - 1)
    (∀ᶠ r in atTop, 0 < 1 - z r) ∧
      Tendsto (fun r => 1 / (1 - z r)) atTop (𝓝 (1 / (1 - L))) := by
  intro z
  have hz : Tendsto z atTop (𝓝 L) :=
    tendsto_riccati_tail_remainder_of_tendsto hα hr₀ hmeas hC hlim
  have hden : Tendsto (fun r => 1 - z r) atTop (𝓝 (1 - L)) :=
    (tendsto_const_nhds (x := 1)).sub hz
  have hpos : 0 < 1 - L := sub_pos.mpr hL
  refine ⟨hden.eventually (lt_mem_nhds hpos), ?_⟩
  simpa only [one_div] using hden.inv₀ hpos.ne'

end PercLib.Analysis
