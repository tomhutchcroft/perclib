/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! # Finite length sums for bicyclic templates

A cutoff on the positive lengths gives a finite geometric sum. The two-length
and three-length contributions factor as its square and cube, respectively.

## Main results

* `bicyclic_length_sum_bounds` bounds the one-variable length sum.
* `bicyclic_double_length_sum` and `bicyclic_triple_length_sum` factor the nested sums.
* `bicyclic_template_length_sum_le` gives the scaled bound for the three templates.
-/

@[expose] public section

open Finset

namespace PercLib.Analysis

/-- The finite positive-length geometric sum lies between zero and the reciprocal gap. -/
theorem bicyclic_length_sum_bounds {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (L : ℕ) :
    0 ≤ (∑ i ∈ range L, (1 - ε) ^ (i + 1)) ∧
      (∑ i ∈ range L, (1 - ε) ^ (i + 1)) ≤ 1 / ε := by
  have hc : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hc₁ : 1 - ε ≤ 1 := sub_le_self 1 hε.le
  refine ⟨sum_nonneg fun i _ ↦ pow_nonneg hc _, (le_div_iff₀ hε).2 ?_⟩
  calc
    (∑ i ∈ range L, (1 - ε) ^ (i + 1)) * ε
        ≤ (∑ i ∈ range L, (1 - ε) ^ i) * ε := by
          apply mul_le_mul_of_nonneg_right _ hε.le
          exact sum_le_sum fun i _ ↦ by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hc _) hc₁
    _ = 1 - (1 - ε) ^ L := by
      simpa using geom_sum_mul_neg (1 - ε) L
    _ ≤ 1 := sub_le_self _ (pow_nonneg hc _)

/-- The double sum over positive lengths is the square of the one-variable sum. -/
theorem bicyclic_double_length_sum (c : ℝ) (L : ℕ) :
    (∑ i ∈ range L, ∑ j ∈ range L, c ^ (i + j + 2)) =
      (∑ i ∈ range L, c ^ (i + 1)) ^ 2 := by
  rw [pow_two, sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show i + j + 2 = (i + 1) + (j + 1) by omega, pow_add]

/-- The triple sum over positive lengths is the cube of the one-variable sum. -/
theorem bicyclic_triple_length_sum (c : ℝ) (L : ℕ) :
    (∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, c ^ (i + j + k + 3)) =
      (∑ i ∈ range L, c ^ (i + 1)) ^ 3 := by
  rw [pow_succ' (∑ i ∈ range L, c ^ (i + 1)) 2, ← bicyclic_double_length_sum, sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [show i + j + k + 3 = (i + 1) + (j + k + 2) by omega, pow_add]

/-- The sum of two cubic contributions and one quadratic contribution is at most
three times the reciprocal gap cubed. -/
theorem bicyclic_length_sum_power_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (L : ℕ) :
    let S := ∑ i ∈ range L, (1 - ε) ^ (i + 1)
    2 * S ^ 3 + S ^ 2 ≤ 3 / ε ^ 3 := by
  dsimp only
  obtain ⟨hS₀, hS⟩ := bicyclic_length_sum_bounds hε hε₁ L
  have hInv : 1 ≤ 1 / ε := (le_div_iff₀ hε).2 (by simpa using hε₁)
  have hSquare : (1 / ε) ^ 2 ≤ (1 / ε) ^ 3 := by
    rw [pow_succ (1 / ε) 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hInv
  calc
    _ ≤ 2 * (1 / ε) ^ 3 + (1 / ε) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ hS 3) (by norm_num))
        (pow_le_pow_left₀ hS₀ hS 2)
    _ ≤ 3 * (1 / ε) ^ 3 := by linarith only [hSquare]
    _ = 3 / ε ^ 3 := by rw [div_pow, one_pow, mul_one_div]

/-- The length sums of the two three-length templates and the one two-length template,
scaled by the reciprocal of the vertex count. -/
theorem bicyclic_template_length_sum_le {ε N : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hN : 0 < N) (L : ℕ) :
    let c := 1 - ε
    (1 / N) * (2 * (∑ i ∈ range L, ∑ j ∈ range L, ∑ k ∈ range L, c ^ (i + j + k + 3)) +
      (∑ i ∈ range L, ∑ j ∈ range L, c ^ (i + j + 2))) ≤ 3 / (N * ε ^ 3) := by
  dsimp only
  rw [bicyclic_triple_length_sum, bicyclic_double_length_sum]
  calc
    _ ≤ (1 / N) * (3 / ε ^ 3) :=
      mul_le_mul_of_nonneg_left (bicyclic_length_sum_power_bound hε hε₁ L)
        (one_div_nonneg.mpr hN.le)
    _ = _ := by rw [div_mul_div_comm, one_mul]

end PercLib.Analysis
