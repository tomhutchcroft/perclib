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
Each original time has total weight two in the lazy Green series.

## Main results

* `convPow_lazy_eq_sum_choose` gives the finite binomial identity.
* `tsum_convPow_lazy` transfers the Green series pointwise.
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
/-- The lazy walk's `n`-step kernel is the binomial mixture of the original kernels. -/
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

private theorem tsum_choose_mul_half_pow (k : ℕ) :
    (∑' n : ℕ, (n.choose k : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n) = 2 := by
  let f (n : ℕ) := (n.choose k : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n
  have hzero : ∑ n ∈ range k, f n = 0 := by
    refine sum_eq_zero fun n hn ↦ ?_
    simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  have hshift : (∑' n, f n) = ∑' j : ℕ, f (j + k) := by
    have hs := CompleteLattice.summable.sum_add_tsum_nat_add' (f := f) (k := k)
    rw [hzero, zero_add] at hs
    exact hs.symm
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  let g (j : ℕ) : ℝ := ((j + k).choose k : ℝ) * (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k
  have hg₀ (j : ℕ) : 0 ≤ g j := by positivity
  have he (j : ℕ) : f (j + k) = ENNReal.ofReal (g j) := by
    dsimp only [f, g]
    rw [pow_add, ← hhalf, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hg : HasSum g 2 := by
    have hseries := (hasSum_choose_mul_geometric_of_norm_lt_one k
      (r := (1 / 2 : ℝ)) (by norm_num)).mul_right ((1 / 2 : ℝ) ^ k)
    convert hseries using 1
    have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h, pow_succ]
    field_simp
  change ∑' n, f n = _
  rw [hshift]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hg₀ hg.summable, hg.tsum_eq, ENNReal.ofReal_ofNat]

open Classical in
/-- The Green series of the lazy kernel is twice the original Green series, including
when the Green masses are infinite. -/
theorem tsum_convPow_lazy (p : Γ → ℝ≥0∞) (x : Γ) :
    let δ : Γ → ℝ≥0∞ := fun y ↦ if y = 1 then 1 else 0
    let P (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * p (y⁻¹ * z)) k
    let q (y : Γ) := (1 / 2 : ℝ≥0∞) * (δ y + p y)
    let Q (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * q (y⁻¹ * z)) k
    (∑' n, Q n x) = 2 * ∑' k, P k x := by
  classical
  let δ : Γ → ℝ≥0∞ := fun y ↦ if y = 1 then 1 else 0
  let P (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * p (y⁻¹ * z)) k
  let q (y : Γ) := (1 / 2 : ℝ≥0∞) * (δ y + p y)
  let Q (k : ℕ) : Γ → ℝ≥0∞ := Nat.rec δ (fun _ ν z ↦ ∑' y, ν y * q (y⁻¹ * z)) k
  have hind (n : ℕ) : Q n x =
      ∑' k : ℕ, ((n.choose k : ℝ≥0∞) * (1 / 2) ^ n) * P k x := by
    rw [tsum_eq_sum (s := range (n + 1))]
    · exact convPow_lazy_eq_sum_choose p n x
    · intro k hk
      have hn : n < k := by
        simpa only [mem_range, not_lt, Nat.succ_le_iff] using hk
      simp [Nat.choose_eq_zero_of_lt hn]
  change (∑' n, Q n x) = 2 * ∑' k, P k x
  simp_rw [hind]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, tsum_choose_mul_half_pow, ENNReal.tsum_mul_left]

end PercLib.Analysis
