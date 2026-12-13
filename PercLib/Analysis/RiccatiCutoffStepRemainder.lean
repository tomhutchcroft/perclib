/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Riccati tail remainder for a cutoff-step error

An error equal to a constant above a cutoff and zero below it restricts the
weighted integral to the larger of the radius and the cutoff.

## Main results

* `integrableOn_riccati_cutoff_step` establishes integrability on the positive tail.
* `riccati_cutoff_step_remainder` evaluates the normalized integral.
* `riccati_cutoff_step_remainder_of_cutoff_le` and
  `riccati_cutoff_step_remainder_of_le_cutoff` give its two radius regimes.
-/

@[expose] public section

open MeasureTheory Set

namespace PercLib.Analysis

private theorem cutoff_step_weight_eq_indicator (α R c : ℝ) :
    (fun s : ℝ => (if R < s then c else 0) * s ^ (-α - 1)) =
      (Ioi R).indicator (fun s : ℝ => c * s ^ (-α - 1)) := by
  classical
  funext s
  by_cases hs : R < s <;> simp [Set.indicator, hs]

/-- The cutoff-step error against the Riccati weight is integrable on a positive tail. -/
theorem integrableOn_riccati_cutoff_step {α r R : ℝ} (hα : 0 < α) (hr : 0 < r)
    (_hR : 0 < R) (c : ℝ) :
    IntegrableOn (fun s : ℝ => (if R < s then c else 0) * s ^ (-α - 1)) (Ioi r) := by
  rw [cutoff_step_weight_eq_indicator]
  have hpower := integrableOn_Ioi_rpow_of_lt (by linarith only [hα] : -α - 1 < -1) hr
  exact (hpower.const_mul c).indicator measurableSet_Ioi

/-- The normalized tail remainder of a cutoff-step error is a scaled power of
the ratio of the radius to the larger endpoint. -/
theorem riccati_cutoff_step_remainder {α r R : ℝ} (hα : 0 < α) (hr : 0 < r)
    (_hR : 0 < R) (c : ℝ) :
    α * r ^ α * (∫ s in Ioi r, (if R < s then c else 0) * s ^ (-α - 1)) =
      c * (r / max r R) ^ α := by
  have hm : 0 < max r R := hr.trans_le (le_max_left r R)
  have hval : (∫ s in Ioi r, (if R < s then c else 0) * s ^ (-α - 1)) =
      c * ((max r R) ^ (-α) / α) := by
    rw [cutoff_step_weight_eq_indicator, setIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith only [hα] : -α - 1 < -1) hm,
      show -α - 1 + 1 = -α by ring, neg_div_neg_eq]
  rw [hval, Real.rpow_neg hm.le, Real.div_rpow hr.le hm.le]
  field_simp [hα.ne', (Real.rpow_pos_of_pos hm α).ne']

/-- A radius at or above the cutoff sees the full constant remainder. -/
theorem riccati_cutoff_step_remainder_of_cutoff_le {α r R : ℝ} (hα : 0 < α)
    (hr : 0 < r) (hR : 0 < R) (hRr : R ≤ r) (c : ℝ) :
    α * r ^ α * (∫ s in Ioi r, (if R < s then c else 0) * s ^ (-α - 1)) = c := by
  rw [riccati_cutoff_step_remainder hα hr hR, max_eq_left hRr, div_self hr.ne',
    Real.one_rpow, mul_one]

/-- A radius at or below the cutoff sees the constant attenuated by a power
of the ratio of the radius to the cutoff. -/
theorem riccati_cutoff_step_remainder_of_le_cutoff {α r R : ℝ} (hα : 0 < α)
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (c : ℝ) :
    α * r ^ α * (∫ s in Ioi r, (if R < s then c else 0) * s ^ (-α - 1)) =
      c * (r / R) ^ α := by
  rw [riccati_cutoff_step_remainder hα hr hR, max_eq_right hrR]

end PercLib.Analysis
