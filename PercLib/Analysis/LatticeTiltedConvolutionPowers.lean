/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Analysis.LatticeFourier.Basic

/-!
# Convolution powers under an exponential tilt

The weights contributed by successive displacements combine into the weight
of the total displacement.

## Main results

* `latticeConvolutionPow_eq_mul_of_exponentialTilt`: the change of weights
  for all convolution powers, including the unit mass at time zero.
-/

@[expose] public section

open Finset

namespace PercLib.Analysis

/-- An exponential change of weights multiplies the (n)-step convolution
power by the endpoint weight and the (n)-th power of the normalizer. -/
theorem latticeConvolutionPow_eq_mul_of_exponentialTilt {d : ℕ}
    (p q : (Fin d → ℤ) → ℝ) (tilt : Fin d → ℝ) {M : ℝ} (hM : 0 < M) :
    let D := fun z : Fin d → ℤ => ∑ i, tilt i * (z i : ℝ)
    (∀ z, q z = p z * Real.exp (D z) / M) →
    ∀ (n : ℕ) (x : Fin d → ℤ),
      latticeConvolutionPow (fun z => (p z : ℂ)) n x =
        ((Real.exp (-D x) * M ^ n : ℝ) : ℂ) *
          latticeConvolutionPow (fun z => (q z : ℂ)) n x := by
  intro D h
  have hp (z : Fin d → ℤ) :
      (p z : ℂ) = ((Real.exp (-D z) * M : ℝ) : ℂ) * (q z : ℂ) := by
    have hr : p z = Real.exp (-D z) * M * q z := by
      rw [h z, Real.exp_neg]
      field_simp [hM.ne', (Real.exp_pos (D z)).ne']
    exact_mod_cast hr
  have hD (x y : Fin d → ℤ) : D y + D (x - y) = D x := by
    change (∑ i, tilt i * (y i : ℝ)) + (∑ i, tilt i * ((x - y) i : ℝ)) = _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
  intro n
  induction n with
  | zero =>
    intro x
    by_cases hx : x = 0
    · subst x
      simp [latticeConvolutionPow, D]
    · simp [latticeConvolutionPow, hx]
  | succ n ih =>
    intro x
    change (∑' y, latticeConvolutionPow (fun z => (p z : ℂ)) n y * (p (x - y) : ℂ)) =
      ((Real.exp (-D x) * M ^ (n + 1) : ℝ) : ℂ) *
        ∑' y, latticeConvolutionPow (fun z => (q z : ℂ)) n y * (q (x - y) : ℂ)
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [ih y, hp (x - y)]
    have hfactor : (Real.exp (-D y) * M ^ n) * (Real.exp (-D (x - y)) * M) =
        Real.exp (-D x) * M ^ (n + 1) := by
      calc
        _ = (Real.exp (-D y) * Real.exp (-D (x - y))) * (M ^ n * M) := by ring
        _ = _ := by rw [← Real.exp_add, ← neg_add, hD x y, pow_succ]
    let left := latticeConvolutionPow (fun z => (q z : ℂ)) n y
    let right := (q (x - y) : ℂ)
    change (((Real.exp (-D y) * M ^ n : ℝ) : ℂ) * left) *
        (((Real.exp (-D (x - y)) * M : ℝ) : ℂ) * right) = _
    calc
      _ = (((Real.exp (-D y) * M ^ n : ℝ) : ℂ) *
          ((Real.exp (-D (x - y)) * M : ℝ) : ℂ)) * (left * right) := by ring
      _ = _ := by rw [← Complex.ofReal_mul, hfactor]

end PercLib.Analysis
