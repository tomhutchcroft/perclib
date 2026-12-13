/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Riccati tail remainder for a power-decaying error

For an error proportional to `r ^ (-δ)`, the normalized remainder decays
with the same power and has an explicit coefficient.

## Main results

* `integrableOn_riccati_power_decay_tail` establishes integrability.
* `riccati_power_decay_tail_remainder` evaluates the normalized integral.
* `tendsto_riccati_power_decay_tail_remainder` gives its vanishing limit.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PercLib.Analysis

private theorem power_decay_weight_eq {α δ s : ℝ} (hs : 0 < s) (c : ℝ) :
    (c * s ^ (-δ)) * s ^ (-α - 1) = c * s ^ (-(α + δ) - 1) := by
  rw [mul_assoc, ← Real.rpow_add hs]
  congr 2
  ring

/-- A power-decaying error against the Riccati weight is integrable on a positive tail. -/
theorem integrableOn_riccati_power_decay_tail {α δ r : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (hr : 0 < r) (c : ℝ) :
    IntegrableOn (fun s : ℝ => (c * s ^ (-δ)) * s ^ (-α - 1)) (Ioi r) := by
  have hpow : IntegrableOn (fun s : ℝ => c * s ^ (-(α + δ) - 1)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith only [hα, hδ]) hr).const_mul c
  exact hpow.congr_fun (fun s hs => (power_decay_weight_eq (hr.trans (mem_Ioi.mp hs)) c).symm)
    measurableSet_Ioi

/-- The normalized tail integral is the power-decaying error times `α / (α + δ)`. -/
theorem riccati_power_decay_tail_remainder {α δ r : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (hr : 0 < r) (c : ℝ) :
    α * r ^ α * (∫ s in Ioi r, (c * s ^ (-δ)) * s ^ (-α - 1)) =
      (α / (α + δ)) * c * r ^ (-δ) := by
  have hval : (∫ s in Ioi r, (c * s ^ (-δ)) * s ^ (-α - 1)) =
      c * (r ^ (-(α + δ)) / (α + δ)) := by
    calc
      _ = ∫ s in Ioi r, c * s ^ (-(α + δ) - 1) :=
        setIntegral_congr_fun measurableSet_Ioi
          (fun s hs => power_decay_weight_eq (hr.trans (mem_Ioi.mp hs)) c)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [hα, hδ]) hr,
          sub_add_cancel, neg_div_neg_eq]
  have hpow : r ^ α * r ^ (-(α + δ)) = r ^ (-δ) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = (α / (α + δ)) * c * (r ^ α * r ^ (-(α + δ))) := by
      rw [hval]
      ring
    _ = _ := by rw [hpow]

/-- As the radius grows, the normalized remainder for a power-decaying error tends to zero. -/
theorem tendsto_riccati_power_decay_tail_remainder {α δ : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (c : ℝ) :
    Tendsto (fun r : ℝ => α * r ^ α *
      (∫ s in Ioi r, (c * s ^ (-δ)) * s ^ (-α - 1))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ => (α / (α + δ)) * c * r ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul ((α / (α + δ)) * c)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (riccati_power_decay_tail_remainder hα hδ hr c).symm

end PercLib.Analysis
