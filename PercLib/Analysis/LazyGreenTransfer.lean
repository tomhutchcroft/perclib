/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Analysis.DiscreteConvolution
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convolution powers and the Green series under lazification

A holding step gives binomial weights for the original convolution powers.

## Main results

* `convPow_lazy_eq_sum_choose` gives the finite binomial identity.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace PercLib.Analysis

private theorem sum_choose_succ (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ≥0∞) * f k) =
      (∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * f k) +
        ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * f (k + 1) := by
  have hshift : f 0 + (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ≥0∞) * f (k + 1)) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * f k := by
    have hs : f 0 + (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ≥0∞) * f (k + 1)) =
        ∑ k ∈ range (n + 2), (n.choose k : ℝ≥0∞) * f k := by
      conv_rhs => rw [sum_range_succ']
      simp [add_comm]
    rw [hs, sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp
  calc
    _ = f 0 + ∑ k ∈ range (n + 1),
          ((n.choose k : ℝ≥0∞) + (n.choose (k + 1) : ℝ≥0∞)) * f (k + 1) := by
      conv_lhs => rw [sum_range_succ']
      simp [Nat.choose_succ_succ', add_comm]
    _ = (f 0 + (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ≥0∞) * f (k + 1))) +
        ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * f (k + 1) := by
      simp_rw [add_mul, sum_add_distrib]
      ac_rfl
    _ = _ := by rw [hshift]

variable {Γ : Type*} [Group Γ]

open Classical in
/-- The lazy walk's (n)-step kernel is the binomial mixture of the original kernels. -/
theorem convPow_lazy_eq_sum_choose (p : Γ → ℝ≥0∞) (n : ℕ) (x : Γ) :
    let δ : Γ → ℝ≥0∞ := fun y ↦ if y = 1 then 1 else 0
    let P (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * p (y⁻¹ * z)) k
    let q (y : Γ) := (1 / 2 : ℝ≥0∞) * (δ y + p y)
    let Q (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * q (y⁻¹ * z)) k
    Q n x = ∑ k ∈ range (n + 1), ((n.choose k : ℝ≥0∞) * (1 / 2) ^ n) * P k x := by
  classical
  let δ : Γ → ℝ≥0∞ := fun y ↦ if y = 1 then 1 else 0
  let P (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * p (y⁻¹ * z)) k
  let q (y : Γ) := (1 / 2 : ℝ≥0∞) * (δ y + p y)
  let Q (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * q (y⁻¹ * z)) k
  let c : ℝ≥0∞ := 1 / 2
  change Q n x = ∑ k ∈ range (n + 1), ((n.choose k : ℝ≥0∞) * c ^ n) * P k x
  simp_rw [mul_comm (_ : ℝ≥0∞) (c ^ n), mul_assoc]
  rw [← mul_sum]
  induction n generalizing x with
  | zero => simp [P, Q]
  | succ n ih =>
      have hstep (f : Γ → ℝ≥0∞) :
          (∑' y : Γ, ((∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * P k y) * f (y⁻¹ * x))) =
            ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * (∑' y, P k y * f (y⁻¹ * x)) := by
        simp_rw [sum_mul, mul_assoc]
        rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        simp_rw [ENNReal.tsum_mul_left]
      calc
        Q (n + 1) x = ∑' y, Q n y * q (y⁻¹ * x) := rfl
        _ = c ^ (n + 1) * (∑' y : Γ,
            ((∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * P k y) *
              (δ (y⁻¹ * x) + p (y⁻¹ * x)))) := by
          rw [← ENNReal.tsum_mul_left, pow_succ]
          refine tsum_congr fun y ↦ ?_
          rw [ih]
          change c ^ n * _ * (c * _) = (c ^ n * c) * _
          ac_rfl
        _ = c ^ (n + 1) *
            ((∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * P k x) +
              ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * P (k + 1) x) := by
          congr 1
          simp_rw [mul_add]
          rw [tsum_add, hstep δ, hstep p]
          simp_rw [show ∀ k : ℕ, (∑' y : Γ, P k y * δ (y⁻¹ * x)) = P k x
            from fun k ↦ conv_indicator_one (P k) x]
          rfl
        _ = _ := by rw [sum_choose_succ]

end PercLib.Analysis
