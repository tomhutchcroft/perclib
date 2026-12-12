/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! # Infinite length sums for bicyclic templates

The sum of the positive-length weights is the geometric sum
`(1 - ε) / ε`. The two- and three-length sums are its square and cube.

## Main results

* `hasSum_bicyclic_length`, `hasSum_bicyclic_double_length`, and
  `hasSum_bicyclic_triple_length` give summability and evaluate the sums.
* `bicyclic_template_infinite_length_sum_le` bounds the scaled total.
-/

@[expose] public section

namespace PercLib.Analysis

/-- The sum of the positive-length weights for one length. -/
theorem hasSum_bicyclic_length {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    HasSum (fun i : ℕ ↦ (1 - ε) ^ (i + 1)) ((1 - ε) / ε) := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hε₁.le)
    (sub_lt_self 1 hε)).mul_left (1 - ε)
  simpa only [← pow_succ', sub_sub_cancel, div_eq_mul_inv] using h

/-- The countable sum over pairs of positive lengths is the square of the one-length sum. -/
theorem hasSum_bicyclic_double_length {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (1 - ε) ^ (p.1 + p.2 + 2)) (((1 - ε) / ε) ^ 2) := by
  have h := hasSum_bicyclic_length hε hε₁
  have hnonneg : ∀ i : ℕ, 0 ≤ (1 - ε) ^ (i + 1) :=
    fun _ ↦ pow_nonneg (sub_nonneg.mpr hε₁.le) _
  have hfactor : (fun p : ℕ × ℕ ↦ (1 - ε) ^ (p.1 + p.2 + 2)) =
      (fun p : ℕ × ℕ ↦ (1 - ε) ^ (p.1 + 1) * (1 - ε) ^ (p.2 + 1)) := by
    funext p
    rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by omega, pow_add]
  rw [hfactor, pow_two]
  exact h.mul h (h.summable.mul_of_nonneg h.summable hnonneg hnonneg)

/-- The countable sum over triples of positive lengths is the cube of the one-length sum. -/
theorem hasSum_bicyclic_triple_length {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    HasSum (fun p : ℕ × ℕ × ℕ ↦ (1 - ε) ^ (p.1 + p.2.1 + p.2.2 + 3))
      (((1 - ε) / ε) ^ 3) := by
  have h₁ := hasSum_bicyclic_length hε hε₁
  have h₂ := hasSum_bicyclic_double_length hε hε₁
  have hc : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁.le
  have hfactor : (fun p : ℕ × ℕ × ℕ ↦ (1 - ε) ^ (p.1 + p.2.1 + p.2.2 + 3)) =
      (fun p : ℕ × ℕ × ℕ ↦ (1 - ε) ^ (p.1 + 1) * (1 - ε) ^ (p.2.1 + p.2.2 + 2)) := by
    funext p
    rw [show p.1 + p.2.1 + p.2.2 + 3 = (p.1 + 1) + (p.2.1 + p.2.2 + 2) by omega, pow_add]
  rw [hfactor, pow_succ' ((1 - ε) / ε) 2]
  exact h₁.mul h₂ (h₁.summable.mul_of_nonneg h₂.summable
    (fun _ ↦ pow_nonneg hc _) (fun _ ↦ pow_nonneg hc _))

/-- The total length weight, scaled by the reciprocal vertex count, is at most
`3 / (N * ε ^ 3)`. -/
theorem bicyclic_template_infinite_length_sum_le {ε N : ℝ} (hε : 0 < ε)
    (hε₁ : ε < 1) (hN : 0 < N) :
    let c := 1 - ε
    (1 / N) * (2 * (∑' p : ℕ × ℕ × ℕ, c ^ (p.1 + p.2.1 + p.2.2 + 3)) +
      (∑' p : ℕ × ℕ, c ^ (p.1 + p.2 + 2))) ≤ 3 / (N * ε ^ 3) := by
  dsimp only
  rw [(hasSum_bicyclic_triple_length hε hε₁).tsum_eq,
    (hasSum_bicyclic_double_length hε hε₁).tsum_eq]
  have hS₀ : 0 ≤ (1 - ε) / ε := div_nonneg (sub_nonneg.mpr hε₁.le) hε.le
  have hS : (1 - ε) / ε ≤ 1 / ε :=
    div_le_div_of_nonneg_right (sub_le_self 1 hε.le) hε.le
  have hInv : 1 ≤ 1 / ε := (le_div_iff₀ hε).2 (by simpa using hε₁.le)
  have hSquare : (1 / ε) ^ 2 ≤ (1 / ε) ^ 3 := by
    rw [pow_succ (1 / ε) 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hInv
  have hTotal : 2 * ((1 - ε) / ε) ^ 3 + ((1 - ε) / ε) ^ 2 ≤ 3 / ε ^ 3 := by
    calc
      _ ≤ 2 * (1 / ε) ^ 3 + (1 / ε) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ hS 3) (by norm_num))
          (pow_le_pow_left₀ hS₀ hS 2)
      _ ≤ 3 * (1 / ε) ^ 3 := by linarith only [hSquare]
      _ = 3 / ε ^ 3 := by rw [div_pow, one_pow, mul_one_div]
  calc
    _ ≤ (1 / N) * (3 / ε ^ 3) := mul_le_mul_of_nonneg_left hTotal (one_div_nonneg.mpr hN.le)
    _ = _ := by rw [div_mul_div_comm, one_mul]

end PercLib.Analysis
