/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Ring

/-!
# Finite sums of the five-factor kernel
-/

@[expose] public section

namespace PercLib.Percolation.Bond

variable {V : Type*} [Fintype V]

/-- Summing the two terminal indices of the five-factor kernel extracts two common row sums. -/
theorem finite_fiveFactor_sum (T : Matrix V V ℝ) (χ : ℝ)
    (hχ : ∀ a, ∑ z, T a z = χ) (x y : V) :
    (∑ z, ∑ w, ∑ a, ∑ c, T x a * T a z * T a c * T y c * T c w) =
      χ ^ 2 * ∑ a, ∑ c, T x a * T a c * T y c := by
  let F (z w a c : V) := T x a * T a z * T a c * T y c * T c w
  have hreindex :
      (∑ z, ∑ w, ∑ a, ∑ c, F z w a c) =
        ∑ a, ∑ c, ∑ z, ∑ w, F z w a c := by
    calc
      _ = ∑ z, ∑ a, ∑ w, ∑ c, F z w a c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a, ∑ z, ∑ w, ∑ c, F z w a c := Finset.sum_comm
      _ = ∑ a, ∑ z, ∑ c, ∑ w, F z w a c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  change (∑ z, ∑ w, ∑ a, ∑ c, F z w a c) = _
  rw [hreindex]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  calc
    (∑ z, ∑ w, F z w a c) =
        ∑ z, (T x a * T a c * T y c * T a z) * ∑ w, T c w := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      dsimp [F]
      ring
    _ = (T x a * T a c * T y c * ∑ z, T a z) * χ := by
      simp only [hχ c, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = χ ^ 2 * (T x a * T a c * T y c) := by rw [hχ a]; ring

/-- For a symmetric kernel, the remaining two sums give the matrix cube. -/
theorem finite_fiveFactor_sum_eq_cube [DecidableEq V] (T : Matrix V V ℝ) (χ : ℝ)
    (hχ : ∀ a, ∑ z, T a z = χ) (hsym : T.IsSymm) (x y : V) :
    (∑ z, ∑ w, ∑ a, ∑ c, T x a * T a z * T a c * T y c * T c w) =
      χ ^ 2 * (T ^ 3) x y := by
  rw [finite_fiveFactor_sum T χ hχ]
  congr 1
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, pow_two]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [hsym.apply c y, mul_assoc]

end PercLib.Percolation.Bond
