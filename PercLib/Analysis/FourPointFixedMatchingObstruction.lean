/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Scalar obstruction to a prescribed four-point matching

The matching that pairs the two unit entries has weight one.
The prescribed cross matching has weight of order two in the small
bond parameter, so no constant can give the proposed fixed-matching bound.
-/

@[expose] public section

namespace PercLib.Analysis

/-- For the prescribed example, the six-pair product, the selected cross
matching, and both maxima have the stated values. Each triple input and the
four-point input are `q`. -/
theorem four_point_fixed_matching_values {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    let a₁₂ : ℝ := 1
    let a₁₃ := q
    let a₁₄ := q
    let a₂₃ := q
    let a₂₄ := q
    let a₃₄ : ℝ := 1
    let D := a₁₂ * a₁₃ * a₁₄ * a₂₃ * a₂₄ * a₃₄
    let P := max (a₁₂ * q * q) (max (a₁₃ * q * q) (max (a₁₄ * q * q)
      (max (a₂₃ * q * q) (max (a₂₄ * q * q) (a₃₄ * q * q)))))
    D = q ^ 4 ∧ a₁₃ * a₂₄ = q ^ 2 ∧
      max (a₁₂ * a₃₄) (max (a₁₃ * a₂₄) (a₁₄ * a₂₃)) = 1 ∧
      P = q ^ 2 ∧ q ^ 2 ≤ 108 * P := by
  intro a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ D P
  have hcross : q * q ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hq₁.le hq₁.le hq.le zero_le_one
  have hsmall : q * q * q ≤ q * q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq₁.le (mul_nonneg hq.le hq.le)
  have hD : D = q ^ 4 := by
    dsimp [D, a₁₂, a₁₃, a₁₄, a₂₃, a₂₄, a₃₄]
    ring
  have hP : P = q ^ 2 := by
    change max (1 * q * q) (max (q * q * q) (max (q * q * q)
      (max (q * q * q) (max (q * q * q) (1 * q * q))))) = q ^ 2
    simp only [one_mul, max_eq_right hsmall, max_self, pow_two]
  refine ⟨hD, (pow_two q).symm, ?_, hP, ?_⟩
  · change max ((1 : ℝ) * 1) (max (q * q) (q * q)) = 1
    simp only [one_mul, max_self, max_eq_left hcross]
  · rw [hP]
    nlinarith only [sq_nonneg q]

/-- For every proposed nonnegative constant, a positive reciprocal gives an
example whose fourth power exceeds the prescribed matching bound. -/
theorem four_point_fixed_matching_obstruction {C : ℝ} (hC : 0 ≤ C) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ C * q ^ 6 < q ^ 4 := by
  let q : ℝ := 1 / (C + 2)
  have hden : 0 < C + 2 := by linarith
  have hq : 0 < q := one_div_pos.mpr hden
  have hq₁ : q < 1 := by
    change 1 / (C + 2) < 1
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hsmall : C * q ^ 2 < 1 := by
    dsimp [q]
    rw [div_pow, one_pow, mul_one_div]
    apply (div_lt_iff₀ (pow_pos hden 2)).mpr
    nlinarith only [sq_nonneg C, hC]
  refine ⟨q, hq, hq₁, ?_⟩
  calc
    C * q ^ 6 = (C * q ^ 2) * q ^ 4 := by ring
    _ < 1 * q ^ 4 := mul_lt_mul_of_pos_right hsmall (pow_pos hq 4)
    _ = q ^ 4 := one_mul _

end PercLib.Analysis
