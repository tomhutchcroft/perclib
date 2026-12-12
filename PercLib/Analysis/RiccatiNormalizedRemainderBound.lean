/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-! # Relative bounds for the Riccati remainder

If the normalized remainder has absolute value at most `ε < 1`, its reciprocal
correction has a positive denominator and a finite relative error.

## Main results

* `riccati_normalized_remainder_bounds` gives the reciprocal bounds and the
  relative error bound `ε / (1 - ε)`.
* `riccati_normalized_remainder_error_le_two_mul` gives the bound `2 * ε`
  for `ε ≤ 1 / 2`.
-/

@[expose] public section

namespace PercLib.Analysis

/-- A uniform bound on the normalized remainder bounds the solution ratio and
its distance from one. -/
theorem riccati_normalized_remainder_bounds {P z ε : ℝ} (hP : 0 < P)
    (hε₀ : 0 ≤ ε) (hε : ε < 1) (hz : |z| ≤ ε) :
    let f := P / (1 - z)
    0 < 1 - z ∧ 1 / (1 + ε) ≤ f / P ∧ f / P ≤ 1 / (1 - ε) ∧
      |f / P - 1| ≤ ε / (1 - ε) := by
  intro f
  have hmin : 1 - ε ≤ 1 - z := sub_le_sub_left (abs_le.mp hz).2 1
  have hmax : 1 - z ≤ 1 + ε := by linarith only [(abs_le.mp hz).1]
  have hεpos : 0 < 1 - ε := sub_pos.mpr hε
  have hden : 0 < 1 - z := hεpos.trans_le hmin
  have hratio : f / P = 1 / (1 - z) := by
    dsimp only [f]
    rw [div_right_comm, div_self hP.ne']
  rw [hratio]
  refine ⟨hden, one_div_le_one_div_of_le hden hmax,
    one_div_le_one_div_of_le hεpos hmin, ?_⟩
  have hdiff : 1 / (1 - z) - 1 = z / (1 - z) := by
    calc
      _ = (1 - z)⁻¹ - (1 : ℝ)⁻¹ := by simp only [one_div, inv_one]
      _ = _ := by rw [inv_sub_inv hden.ne' one_ne_zero, mul_one, sub_sub_cancel]
  rw [hdiff, abs_div, abs_of_pos hden]
  exact (div_le_div_of_nonneg_right hz hden.le).trans
    (div_le_div_of_nonneg_left hε₀ hεpos hmin)

/-- When the normalized remainder is at most one half in absolute value, the
relative error is at most twice its bound. -/
theorem riccati_normalized_remainder_error_le_two_mul {P z ε : ℝ} (hP : 0 < P)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hz : |z| ≤ ε) :
    |(P / (1 - z)) / P - 1| ≤ 2 * ε := by
  have hεlt : ε < 1 := by linarith only [hε]
  have hb := (riccati_normalized_remainder_bounds hP hε₀ hεlt hz).2.2.2
  have hhalf : (1 : ℝ) / 2 ≤ 1 - ε := by linarith only [hε]
  calc
    _ ≤ ε / (1 - ε) := hb
    _ ≤ ε / (1 / 2) := div_le_div_of_nonneg_left hε₀ (by norm_num) hhalf
    _ = 2 * ε := by rw [div_div_eq_mul_div, div_one, mul_comm]

end PercLib.Analysis
