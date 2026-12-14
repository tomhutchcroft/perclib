/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-! # The numerical two-marked-cluster coefficient

Nonnegative lower bounds can be replaced by the positive part before
multiplication. The upper bound on the subtracted term follows by
summing the pointwise kernel estimate with nonnegative weights.
-/

@[expose] public section

namespace PercLib.Analysis

/-- The two lower bounds and the kernel sum give the quadratic-minus-linear
coefficient with its positive part, including when `η ≥ 1`. -/
theorem two_marked_cluster_coefficient_bound {V : Type*} [Fintype V]
    (T : V → V → ℝ) (e f : V) (_hef : e ≠ f)
    {M η E F A : ℝ} (R : V → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (hM : 0 ≤ M) (_hη : 0 ≤ η)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hElo : M * (1 - η) ≤ E) (hFlo : M * (1 - η) ≤ F)
    (hR : ∀ y, R y ≤ M * ∑ w, T e w * T w y)
    (htriangle : (∑ y, ∑ w, T e w * T w y * T f y) ≤ η)
    (hA : E * F - M * (∑ y, T f y * R y) ≤ A) :
    M ^ 2 * ((max (1 - η) 0) ^ 2 - η) ≤ A := by
  let b := max (1 - η) 0
  have hb : 0 ≤ b := le_max_right _ _
  have hElow : M * b ≤ E := by
    rw [show b = max (1 - η) 0 from rfl, mul_max_of_nonneg _ _ hM, mul_zero]
    exact max_le hElo hE
  have hFlow : M * b ≤ F := by
    rw [show b = max (1 - η) 0 from rfl, mul_max_of_nonneg _ _ hM, mul_zero]
    exact max_le hFlo hF
  have hproduct : (M * b) ^ 2 ≤ E * F := by
    rw [pow_two]
    exact mul_le_mul hElow hFlow (mul_nonneg hM hb) hE
  have hsum : (∑ y, T f y * R y) ≤ M * η := by
    calc
      (∑ y, T f y * R y) ≤ ∑ y, T f y * (M * ∑ w, T e w * T w y) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hR y) (hT f y)
      _ = M * ∑ y, ∑ w, T e w * T w y * T f y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun w _ ↦ mul_comm (T f y) (T e w * T w y)
      _ ≤ M * η := mul_le_mul_of_nonneg_left htriangle hM
  change M ^ 2 * (b ^ 2 - η) ≤ A
  calc
    M ^ 2 * (b ^ 2 - η) = (M * b) ^ 2 - M * (M * η) := by ring
    _ ≤ E * F - M * (∑ y, T f y * R y) :=
      sub_le_sub hproduct (mul_le_mul_of_nonneg_left hsum hM)
    _ ≤ A := hA

/-- The nonnegative binomial prefactor preserves the coefficient bound.
Natural subtraction gives the exponent at `m = 1`. -/
theorem two_marked_cluster_coefficient_with_prefactor
    {m : ℕ} (_hm : 1 ≤ m) {p M η A B : ℝ} (_hp : 0 ≤ p) (hp₁ : p < 1)
    (hA : M ^ 2 * ((max (1 - η) 0) ^ 2 - η) ≤ A)
    (hB : (m.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (m - 2) * A ≤ B) :
    (m.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (m - 2) *
        (M ^ 2 * ((max (1 - η) 0) ^ 2 - η)) ≤ B := by
  have hfactor : 0 ≤ (m.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (m - 2) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg p))
      (pow_nonneg (sub_nonneg.mpr hp₁.le) _)
  exact (mul_le_mul_of_nonneg_left hA hfactor).trans hB

end PercLib.Analysis
