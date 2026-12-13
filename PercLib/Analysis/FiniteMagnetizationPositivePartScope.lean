/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-! # Range of the positive-part magnetization coefficient

For triangle size at most one the positive part equals the ordinary
difference. For triangle size at least one it vanishes, so the coefficient
is nonpositive and the corresponding magnetization bound follows from signs.
-/

@[expose] public section

namespace PercLib.Analysis

/-- Below the threshold the coefficient is polynomial, and above it the
positive-part coefficient is nonpositive. Both conclusions include equality
at the threshold. -/
theorem finite_magnetization_positive_part_scope
    {m : ℕ} (_hm : 1 ≤ m) {p η : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1) (_hη : 0 ≤ η) :
    let c := (m.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (m - 2)
    let κ := (m : ℝ) * p * (c * (max (1 - η) 0 ^ 2 - η) - p - η)
    (η ≤ 1 → κ = (m : ℝ) * p * (c * ((1 - η) ^ 2 - η) - p - η)) ∧
      (1 ≤ η → κ ≤ 0) := by
  intro c κ
  constructor
  · intro hη₁
    simp only [κ, max_eq_left (sub_nonneg.mpr hη₁)]
  · intro hη₁
    have hclip : max (1 - η) 0 = 0 := max_eq_right (sub_nonpos.mpr hη₁)
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg p))
      (pow_nonneg (sub_nonneg.mpr hp₁.le) _)
    have hscaled : c * (-η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc (neg_nonpos.mpr (zero_le_one.trans hη₁))
    have hinner : c * (-η) - p - η ≤ 0 :=
      sub_nonpos.mpr ((sub_le_self _ hp).trans (hscaled.trans (zero_le_one.trans hη₁)))
    have houter : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
    simpa only [κ, hclip, zero_pow (by decide : 2 ≠ 0), zero_sub] using
      mul_nonpos_of_nonneg_of_nonpos houter hinner

/-- In the nonpositive regime the coefficient times the nonnegative moment
factor is bounded above by the magnetization. -/
theorem finite_magnetization_bound_of_large_triangle
    {m : ℕ} (hm : 1 ≤ m) {p η M χγ : ℝ} (hp : 0 ≤ p) (hp₁ : p < 1)
    (hη : 1 ≤ η) (hM : 0 ≤ M) (hχγ : 0 ≤ χγ) :
    let κ := (m : ℝ) * p *
      ((m.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (m - 2) * (max (1 - η) 0 ^ 2 - η) - p - η)
    κ * M ^ 2 * χγ ≤ M := by
  intro κ
  have hκ : κ ≤ 0 :=
    (finite_magnetization_positive_part_scope hm hp hp₁ (zero_le_one.trans hη)).2 hη
  have hproduct : κ * M ^ 2 * χγ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg M)) hχγ
  exact hproduct.trans hM

end PercLib.Analysis
