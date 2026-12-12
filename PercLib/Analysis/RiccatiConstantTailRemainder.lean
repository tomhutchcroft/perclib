/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Riccati tail remainder for a constant error

A constant error `c` contributes exactly `c` to the normalized tail integral.
When `c < 1`, the corresponding scalar correction to the leading profile
is the positive reciprocal of `1 - c`.

## Main results

* `integrableOn_const_mul_rpow_neg_sub_one` gives integrability of the weighted tail.
* `riccati_constant_tail_remainder` evaluates the normalized integral.
* `riccati_constant_tail_normalization` gives denominator positivity and the correction.
-/

@[expose] public section

open MeasureTheory Set

namespace PercLib.Analysis

/-- The constant-weighted power is integrable on the positive tail. -/
theorem integrableOn_const_mul_rpow_neg_sub_one {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (c : ℝ) :
    IntegrableOn (fun s : ℝ => c * s ^ (-α - 1)) (Ioi r) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith only [hα] : -α - 1 < -1) hr).const_mul c

/-- The normalized improper integral of a constant error equals that constant. -/
theorem riccati_constant_tail_remainder {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (c : ℝ) :
    α * r ^ α * (∫ s in Ioi r, c * s ^ (-α - 1)) = c := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [hα] : -α - 1 < -1) hr,
    show -α - 1 + 1 = -α by ring, neg_div_neg_eq, Real.rpow_neg hr.le]
  field_simp [hα.ne', (Real.rpow_pos_of_pos hr α).ne']

/-- With a constant error below one, the positive denominator gives the exact
reciprocal correction to the leading scale. -/
theorem riccati_constant_tail_normalization {A α r c : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hr : 0 < r) (hc : c < 1) :
    let P := (α / A) * r ^ α
    let z := α * r ^ α * (∫ s in Ioi r, c * s ^ (-α - 1))
    0 < 1 - z ∧ (P / (1 - z)) / P = 1 / (1 - c) := by
  intro P z
  have hP : 0 < P := mul_pos (div_pos hα hA) (Real.rpow_pos_of_pos hr α)
  have hz : z = c := riccati_constant_tail_remainder hα hr c
  rw [hz]
  exact ⟨sub_pos.mpr hc, by rw [div_right_comm, div_self hP.ne']⟩

end PercLib.Analysis
