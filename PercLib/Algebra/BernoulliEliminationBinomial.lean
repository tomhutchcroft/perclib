/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar coefficients for Bernoulli elimination

The coefficient of order `n + 1` has `n` factors after the factor at index zero.
-/

open scoped BigOperators

namespace PercLib.Algebra

public section

/-- Splitting out the zero-index factor aligns the signs in the scalar
coefficient of order `n + 1`. -/
theorem bernoulli_elimination_binomial_coeff (p : ℝ) (n : ℕ) :
    ((-1 : ℝ) ^ n * ∏ h ∈ Finset.range (n + 1), (p - (h : ℝ))) /
        ((n + 1).factorial : ℝ) =
      (p * ∏ h ∈ Finset.range n, ((h : ℝ) + 1 - p)) / ((n + 1).factorial : ℝ) := by
  rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero]
  congr 1
  calc
    _ = p * ((∏ _ ∈ Finset.range n, (-1 : ℝ)) *
        ∏ h ∈ Finset.range n, (p - ((h + 1 : ℕ) : ℝ))) := by
      simp only [Finset.prod_const, Finset.card_range]
      ring
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro h _
      push_cast
      ring

/-- The signed binomial coefficients of positive order are nonnegative
for a Bernoulli parameter in `[0, 1]`. -/
theorem bernoulli_elimination_binomial_coeff_nonneg {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    0 ≤ ((-1 : ℝ) ^ n * ∏ h ∈ Finset.range (n + 1), (p - (h : ℝ))) /
      ((n + 1).factorial : ℝ) := by
  rw [bernoulli_elimination_binomial_coeff]
  refine div_nonneg (mul_nonneg hp₀ (Finset.prod_nonneg fun h _ => ?_)) (by positivity)
  have hh : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  exact sub_nonneg.mpr (hp₁.trans (le_add_of_nonneg_left hh))

/-- The signed binomial coefficient of order one is the parameter itself. -/
theorem bernoulli_elimination_binomial_coeff_first (p : ℝ) :
    ((-1 : ℝ) ^ (0 : ℕ) * ∏ h ∈ Finset.range (0 + 1), (p - (h : ℝ))) /
      ((0 + 1 : ℕ).factorial : ℝ) = p := by
  rw [bernoulli_elimination_binomial_coeff]
  simp

/-- At parameter zero, all coefficients of positive order vanish. -/
theorem bernoulli_elimination_binomial_coeff_at_zero (n : ℕ) :
    ((-1 : ℝ) ^ n * ∏ h ∈ Finset.range (n + 1), (0 - (h : ℝ))) /
      ((n + 1).factorial : ℝ) = 0 := by
  rw [bernoulli_elimination_binomial_coeff, zero_mul, zero_div]

/-- At parameter one, every coefficient above order one vanishes. -/
theorem bernoulli_elimination_binomial_coeff_at_one {n : ℕ} (hn : 0 < n) :
    ((-1 : ℝ) ^ n * ∏ h ∈ Finset.range (n + 1), (1 - (h : ℝ))) /
      ((n + 1).factorial : ℝ) = 0 := by
  rw [bernoulli_elimination_binomial_coeff]
  have hprod : (∏ h ∈ Finset.range n, ((h : ℝ) + 1 - 1)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)
  rw [hprod, mul_zero, zero_div]

end

end PercLib.Algebra
