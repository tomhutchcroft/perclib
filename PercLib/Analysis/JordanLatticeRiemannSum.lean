/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lattice Riemann sums on Jordan measurable sets

We use the half-open cells given by the coordinatewise floor at scale `R`.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PercLib.Analysis

private theorem floor_cell_eq_pi_Ico {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z} =
      univ.pi (fun i => Ico ((z i : ℝ) / R) (((z i : ℝ) + 1) / R)) := by
  ext u
  simp only [mem_ofPred_eq, funext_iff, Int.floor_eq_iff, mem_univ_pi, mem_Ico]
  apply forall_congr'
  intro i
  rw [div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm (u i) R]

private theorem volume_floor_cell {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    (volume {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z}).toReal = (R ^ n)⁻¹ := by
  rw [floor_cell_eq_pi_Ico hR, Real.volume_pi_Ico_toReal (fun i =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR.le)]
  calc
    _ = ∏ _ : Fin n, R⁻¹ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← sub_div, add_sub_cancel_left, one_div]
    _ = _ := by simp

private theorem volume_floor_cell_ne_top {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    volume {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z} ≠ ∞ := by
  rw [floor_cell_eq_pi_Ico hR, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

private theorem measurableSet_floor_cell {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    MeasurableSet {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z} := by
  rw [floor_cell_eq_pi_Ico hR]
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)

end PercLib.Analysis
