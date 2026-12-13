/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Ring

/-! # Linearizing the normalized marginal ODE

Raising the normalized unknown to a negative power converts its nonlinear
differential equation into a linear one. The within derivative applies at the
initial endpoint as well as in the interior.

## Main results

* `hasDerivWithinAt_marginal_ode_reciprocal_power` derives the transformed derivative.
-/

@[expose] public section

namespace PercLib.Analysis

/-- A reciprocal power of the normalized unknown satisfies the linear
derivative identity. Positivity of the unknown is needed at the evaluation
point. -/
theorem hasDerivWithinAt_marginal_ode_reciprocal_power {u : ℝ → ℝ} {S : Set ℝ}
    {t a γ c d : ℝ} (_ht : t ∈ S) (_ha : 0 < a) (_hγ : 0 < γ) (hu : 0 < u t)
    (hderiv : HasDerivWithinAt u (a * u t * (d - c * u t ^ γ)) S t) :
    HasDerivWithinAt (fun s ↦ u s ^ (-γ)) (a * γ * (c - d * u t ^ (-γ))) S t := by
  have hstep : u t ^ (-γ - 1) * u t = u t ^ (-γ) := by
    calc
      _ = u t ^ (-γ - 1) * u t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu, sub_add_cancel]
  have hcancel : u t ^ (-γ) * u t ^ γ = 1 := by
    rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
  have hprod : u t ^ (-γ) * (c * u t ^ γ) = c := by
    rw [mul_left_comm, hcancel, mul_one]
  have hscalar : (a * u t * (d - c * u t ^ γ)) * (-γ) * u t ^ (-γ - 1) =
      a * γ * (c - d * u t ^ (-γ)) := by
    calc
      _ = a * (-γ) * (u t ^ (-γ) * (d - c * u t ^ γ)) := by rw [← hstep]; ring
      _ = _ := by rw [mul_sub, hprod]; ring
  rw [← hscalar]
  exact hderiv.rpow_const (p := -γ) (Or.inl hu.ne')

end PercLib.Analysis
