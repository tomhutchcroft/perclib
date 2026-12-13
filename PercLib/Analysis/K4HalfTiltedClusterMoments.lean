/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! # Tilted cluster moments of the half-density complete graph on four vertices

The four cluster weights give the susceptibility and tilted moments by
finite summation. The two-point matrix has a constant diagonal and a constant
off-diagonal, so its cubic entries reduce to sums over four indices.
-/

@[expose] public section

open scoped BigOperators

namespace PercLib.Analysis

/-- Normalization, susceptibility, magnetization and tilted susceptibility
for the specified cluster-size law, with index `i` representing size `i + 1`. -/
theorem k4_half_tilted_cluster_moments :
    let p : Fin 4 → ℝ := ![4 / 32, 3 / 32, 6 / 32, 19 / 32]
    (∑ i, p i) = 1 ∧
      (∑ i, ((i.val + 1 : ℕ) : ℝ) * p i) = 13 / 4 ∧
      1 - (∑ i, (1 / 2 : ℝ) ^ (i.val + 1) * p i) = 437 / 512 ∧
      (∑ i, ((i.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (i.val + 1) * p i) = 21 / 64 := by
  norm_num [Fin.sum_univ_four]

/-- The cubic diagonal correction and the off-diagonal entry of the specified
two-point matrix, together with their maximum. -/
theorem k4_half_two_point_cube :
    let T : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j ↦ if i = j then 1 else 3 / 4)
    (∀ i, (T ^ 3) i i - 1 = 243 / 32) ∧
      (∀ i j, i ≠ j → (T ^ 3) i j = 549 / 64) ∧
      max ((T ^ 3) 0 0 - 1) ((T ^ 3) 0 1) = 549 / 64 := by
  intro T
  have hdiag (i : Fin 4) : (T ^ 3) i i - 1 = 243 / 32 := by
    rw [pow_succ, pow_two]
    fin_cases i <;> norm_num [T, Matrix.mul_apply, Fin.sum_univ_four]
  have hoff (i j : Fin 4) (hij : i ≠ j) : (T ^ 3) i j = 549 / 64 := by
    rw [pow_succ, pow_two]
    fin_cases i <;> fin_cases j <;>
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_four] at *
  refine ⟨hdiag, hoff, ?_⟩
  rw [hdiag, hoff 0 1 (by decide), max_eq_right (by norm_num)]

end PercLib.Analysis
