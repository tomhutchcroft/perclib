/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic

/-! # Stability of the corrected Riccati profile

A uniform positive lower bound on the two denominators bounds the effect
of changing the normalized remainder.

## Main results

* `riccati_reciprocal_profile_sub` gives the exact difference.
* `abs_riccati_reciprocal_profile_sub_le` gives the absolute difference estimate.
* `abs_mul_riccati_reciprocal_profile_sub_le` gives the estimate after common scaling.
-/

@[expose] public section

namespace PercLib.Analysis

/-- The difference of the two reciprocal corrections uses the product of
their denominators. -/
theorem riccati_reciprocal_profile_sub {x y η : ℝ} (hη : 0 < η)
    (hx : η ≤ 1 - x) (hy : η ≤ 1 - y) :
    1 / (1 - x) - 1 / (1 - y) = (x - y) / ((1 - x) * (1 - y)) := by
  rw [one_div, one_div, inv_sub_inv (hη.trans_le hx).ne' (hη.trans_le hy).ne',
    sub_sub_sub_cancel_left]

/-- With both denominators bounded below by `η > 0`, their reciprocal
corrections differ by at most the change in the remainder divided by `η ^ 2`. -/
theorem abs_riccati_reciprocal_profile_sub_le {x y η : ℝ} (hη : 0 < η)
    (hx : η ≤ 1 - x) (hy : η ≤ 1 - y) :
    |1 / (1 - x) - 1 / (1 - y)| ≤ |x - y| / η ^ 2 := by
  have hxpos : 0 < 1 - x := hη.trans_le hx
  have hypos : 0 < 1 - y := hη.trans_le hy
  have hprod : η ^ 2 ≤ (1 - x) * (1 - y) := by
    rw [pow_two]
    exact mul_le_mul hx hy hη.le hxpos.le
  rw [riccati_reciprocal_profile_sub hη hx hy, abs_div, abs_of_pos (mul_pos hxpos hypos)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hη 2) hprod

/-- Common scaling multiplies the stability bound by the absolute value of
the scale. -/
theorem abs_mul_riccati_reciprocal_profile_sub_le {x y η : ℝ} (hη : 0 < η)
    (hx : η ≤ 1 - x) (hy : η ≤ 1 - y) (B : ℝ) :
    |B * (1 / (1 - x)) - B * (1 / (1 - y))| ≤ |B| * |x - y| / η ^ 2 := by
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_riccati_reciprocal_profile_sub_le hη hx hy)
    (abs_nonneg B)

end PercLib.Analysis
