/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Local quadratic bound for the centered lattice log moment-generating function

For a bounded centered finite sum, cancellation of the linear exponential term
bounds the log moment-generating function by the second moment. Finite
Cauchy–Schwarz gives the corresponding uniform bound on lattice tilts.
-/

public section

namespace PercLib.Analysis

/-- A centered finite distribution with values in `[-1, 1]` has a positive
moment-generating sum whose logarithm is at most its second moment. -/
theorem finite_centered_log_mgf_le_second_moment {ι : Type*}
    (S : Finset ι) (p u : ι → ℝ) (hp : ∀ z ∈ S, 0 ≤ p z)
    (hsum : ∑ z ∈ S, p z = 1) (hcenter : ∑ z ∈ S, p z * u z = 0)
    (hsmall : ∀ z ∈ S, |u z| ≤ 1) :
    let M := ∑ z ∈ S, p z * Real.exp (u z)
    0 < M ∧ Real.log M ≤ ∑ z ∈ S, p z * (u z) ^ 2 := by
  intro M
  obtain ⟨z, hz, hpz⟩ := (Finset.sum_pos_iff_of_nonneg hp).mp
    (show 0 < ∑ z ∈ S, p z by rw [hsum]; exact zero_lt_one)
  have hM : 0 < M :=
    Finset.sum_pos' (fun x hx ↦ mul_nonneg (hp x hx) (Real.exp_pos _).le)
      ⟨z, hz, mul_pos hpz (Real.exp_pos _)⟩
  have hsumExp : M ≤ 1 + ∑ z ∈ S, p z * (u z) ^ 2 := by
    calc
      M ≤ ∑ z ∈ S, p z * (1 + u z + (u z) ^ 2) := by
        refine Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left ?_ (hp z hz)
        have hremainder := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hsmall z hz))
        linarith
      _ = 1 + ∑ z ∈ S, p z * (u z) ^ 2 := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum, hcenter, add_zero]
  exact ⟨hM, (Real.log_le_sub_one_of_pos hM).trans (by linarith)⟩

/-- If the supported centered lattice steps have squared norm at most `L^2`,
the log moment-generating function is bounded by `L^2` times the squared norm
of the tilt, whenever that product is at most one. -/
theorem lattice_step_centered_log_mgf_le {d : ℕ} (S : Finset (Fin d → ℤ))
    (p : (Fin d → ℤ) → ℝ) (tilt : Fin d → ℝ) (L : ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1)
    (hcenter : ∀ i, ∑ z ∈ S, p z * (z i : ℝ) = 0)
    (hstep : ∀ z ∈ S, ∑ i, (z i : ℝ) ^ 2 ≤ L ^ 2)
    (hsmall : L ^ 2 * ∑ i, (tilt i) ^ 2 ≤ 1) :
    Real.log (∑ z ∈ S, p z * Real.exp (∑ i, tilt i * (z i : ℝ))) ≤
      L ^ 2 * ∑ i, (tilt i) ^ 2 := by
  let u (z : Fin d → ℤ) := ∑ i, tilt i * (z i : ℝ)
  let B : ℝ := L ^ 2 * ∑ i, (tilt i) ^ 2
  have hdot (z : Fin d → ℤ) (hz : z ∈ S) : (u z) ^ 2 ≤ B := by
    calc
      (u z) ^ 2 ≤ (∑ i, (tilt i) ^ 2) * ∑ i, (z i : ℝ) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ tilt (fun i ↦ (z i : ℝ))
      _ ≤ B := by
        change _ ≤ L ^ 2 * ∑ i, (tilt i) ^ 2
        rw [mul_comm (L ^ 2)]
        exact mul_le_mul_of_nonneg_left (hstep z hz) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hu (z : Fin d → ℤ) (hz : z ∈ S) : |u z| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa only [sq_abs, one_pow] using (hdot z hz).trans hsmall
  have huCenter : ∑ z ∈ S, p z * u z = 0 := by
    calc
      ∑ z ∈ S, p z * u z = ∑ i, ∑ z ∈ S, tilt i * (p z * (z i : ℝ)) := by
        simp only [u, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
      _ = ∑ i, tilt i * ∑ z ∈ S, p z * (z i : ℝ) := by simp_rw [Finset.mul_sum]
      _ = 0 := by simp [hcenter]
  calc
    Real.log (∑ z ∈ S, p z * Real.exp (u z)) ≤ ∑ z ∈ S, p z * (u z) ^ 2 :=
      (finite_centered_log_mgf_le_second_moment S p u hp hsum huCenter hu).2
    _ ≤ ∑ z ∈ S, p z * B :=
      Finset.sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left (hdot z hz) (hp z hz)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

end PercLib.Analysis
