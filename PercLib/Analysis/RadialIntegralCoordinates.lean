/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticePowerSums
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar coordinates on plain finite-dimensional coordinates

This file transports Mathlib's polar-coordinate formula from Euclidean space to
functions `Fin d → ℝ`, with the Euclidean radius written as a square-root of a sum of
squares. It also records the explicit constant in even dimensions.

## Main results

* `integrable_and_integral_fun_sqrt_sum_sq` gives the integrability criterion and polar
  integral formula in dimension `d`.
* `integral_fun_sqrt_sum_sq_even` identifies the polar constant in dimension `2 * k`.
-/

@[expose] public section

open Finset MeasureTheory Set WithLp
open scoped BigOperators ENNReal

namespace PercLib.Analysis

/-- Polar coordinates for a radial real-valued function on `Fin d → ℝ`. -/
theorem integrable_and_integral_fun_sqrt_sum_sq (d : ℕ) (hd : 1 ≤ d) (f : ℝ → ℝ) :
    (Integrable (fun w : Fin d → ℝ => f (Real.sqrt (∑ i, w i ^ 2))) ↔
      IntegrableOn (fun r : ℝ => r ^ (d - 1) * f r) (Ioi 0)) ∧
    (∫ w : Fin d → ℝ, f (Real.sqrt (∑ i, w i ^ 2))) =
      d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫ r : ℝ in Ioi 0, r ^ (d - 1) * f r := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpres : MeasurePreserving e :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have he_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : e x i = x i := by
    rfl
  have hcomp :
      (fun w : Fin d → ℝ => f (Real.sqrt (∑ i, w i ^ 2))) ∘ e =
        fun x : EuclideanSpace ℝ (Fin d) => f ‖x‖ := by
    funext x
    simp only [Function.comp_apply, he_apply, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hint : Integrable (fun w : Fin d → ℝ => f (Real.sqrt (∑ i, w i ^ 2))) ↔
      Integrable (fun x : EuclideanSpace ℝ (Fin d) => f ‖x‖) := by
    rw [← hcomp]
    exact (hpres.integrable_comp_emb e.measurableEmbedding).symm
  have hintegral : (∫ w : Fin d → ℝ, f (Real.sqrt (∑ i, w i ^ 2))) =
      ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ := by
    rw [← hcomp]
    exact (hpres.integral_comp e.measurableEmbedding
      (fun w : Fin d → ℝ => f (Real.sqrt (∑ i, w i ^ 2)))).symm
  constructor
  · rw [hint, integrable_fun_norm_addHaar volume]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  · rw [hintegral, integral_fun_norm_addHaar volume f]
    simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
    ring

/-- In dimension `2 * k`, the polar-coordinate constant is
`2 * π ^ k / (k - 1)!`. -/
theorem integral_fun_sqrt_sum_sq_even (k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ) :
    (∫ w : Fin (2 * k) → ℝ, f (Real.sqrt (∑ i, w i ^ 2))) =
      2 * Real.pi ^ k / (k - 1).factorial *
        ∫ r : ℝ in Ioi 0, r ^ (2 * k - 1) * f r := by
  let _ : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  rw [(integrable_and_integral_fun_sqrt_sum_sq (2 * k) (by omega) f).2]
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * k))) 1) =
      Real.pi ^ k / k.factorial := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := k) (by simp)]
    simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal]
    positivity
  rw [hvol]
  have hfactorial : (k.factorial : ℝ) = k * (k - 1).factorial := by
    exact_mod_cast (show k.factorial = k * (k - 1).factorial by
      nth_rewrite 1 [← Nat.sub_add_cancel hk]
      rw [Nat.factorial_succ, Nat.sub_add_cancel hk])
  rw [hfactorial]
  field_simp
  push_cast
  ring

end PercLib.Analysis
