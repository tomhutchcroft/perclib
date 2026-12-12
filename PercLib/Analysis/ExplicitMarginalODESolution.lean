/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# An explicit positive solution of the marginal ODE

This file verifies the explicit unperturbed solution occurring in the marginal
ordinary differential equation.

## Main result

* `explicit_marginal_ode_solution` gives the initial value, positivity and derivative formula.
-/

@[expose] public section

open Set

namespace PercLib.Analysis

/-- The explicit positive solution of the unperturbed marginal ODE. -/
theorem explicit_marginal_ode_solution (a γ C g₀ r₀ : ℝ) (ha : 0 < a) (hγ : 0 < γ)
    (hC : 0 < C) (hg₀ : 0 < g₀) (hr₀ : 1 < r₀) :
    let B : ℝ → ℝ := fun r => r₀ ^ (a * γ) * g₀ ^ (-γ) + a * γ * C * Real.log (r / r₀)
    let G : ℝ → ℝ := fun r => r ^ a * (B r) ^ (-1 / γ)
    G r₀ = g₀ ∧
      (∀ r, r₀ ≤ r → 0 < G r) ∧
      ∀ r, r₀ ≤ r → HasDerivAt G
        ((a / r) * (1 - C * (r ^ (-a) * G r) ^ γ) * G r) r := by
  let B : ℝ → ℝ := fun r => r₀ ^ (a * γ) * g₀ ^ (-γ) + a * γ * C * Real.log (r / r₀)
  let G : ℝ → ℝ := fun r => r ^ a * (B r) ^ (-1 / γ)
  change G r₀ = g₀ ∧
    (∀ r, r₀ ≤ r → 0 < G r) ∧
    ∀ r, r₀ ≤ r → HasDerivAt G
      ((a / r) * (1 - C * (r ^ (-a) * G r) ^ γ) * G r) r
  have hr₀pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hB₀ : B r₀ = r₀ ^ (a * γ) * g₀ ^ (-γ) := by
    simp only [B]
    rw [div_self hr₀pos.ne', Real.log_one, mul_zero, add_zero]
  have hinit : G r₀ = g₀ := by
    have he₁ : a * γ * (-1 / γ) = -a := by
      field_simp
    have he₂ : -γ * (-1 / γ) = 1 := by field_simp
    have hp₁ : (r₀ ^ (a * γ)) ^ (-1 / γ) = r₀ ^ (-a) := by
      rw [← Real.rpow_mul hr₀pos.le, he₁]
    have hp₂ : (g₀ ^ (-γ)) ^ (-1 / γ) = g₀ := by
      rw [← Real.rpow_mul hg₀.le, he₂, Real.rpow_one]
    simp only [G]
    rw [hB₀, Real.mul_rpow (Real.rpow_nonneg hr₀pos.le _) (Real.rpow_nonneg hg₀.le _),
      hp₁, hp₂, Real.rpow_neg hr₀pos.le]
    field_simp [(Real.rpow_pos_of_pos hr₀pos a).ne']
  have hBpos : ∀ r, r₀ ≤ r → 0 < B r := by
    intro r hr
    have hrpos : 0 < r := hr₀pos.trans_le hr
    have hratio : 1 ≤ r / r₀ := (le_div_iff₀ hr₀pos).2 (by simpa using hr)
    have hlog : 0 ≤ Real.log (r / r₀) := Real.log_nonneg hratio
    simp only [B]
    positivity
  have hGpos : ∀ r, r₀ ≤ r → 0 < G r := by
    intro r hr
    have hrpos : 0 < r := hr₀pos.trans_le hr
    simp only [G]
    exact mul_pos (Real.rpow_pos_of_pos hrpos a)
      (Real.rpow_pos_of_pos (hBpos r hr) (-1 / γ))
  refine ⟨hinit, hGpos, ?_⟩
  intro r hr
  have hrpos : 0 < r := hr₀pos.trans_le hr
  have hBrpos : 0 < B r := hBpos r hr
  have hlogder : HasDerivAt (fun x : ℝ => Real.log (x / r₀)) (1 / r) r := by
    have h := ((hasDerivAt_id r).div_const r₀).log (div_ne_zero hrpos.ne' hr₀pos.ne')
    convert h using 1
    · ext x
      rfl
    · simp only [id_eq]
      field_simp [hrpos.ne', hr₀pos.ne']
  have hBder : HasDerivAt B (a * γ * C / r) r := by
    simp only [B]
    convert (hasDerivAt_const r (r₀ ^ (a * γ) * g₀ ^ (-γ))).add
      (hlogder.const_mul (a * γ * C)) using 1
    ring
  have hrpowder : HasDerivAt (fun x : ℝ => x ^ a) (a * r ^ (a - 1)) r := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id r).rpow_const (Or.inl hrpos.ne')
  have hBpowder : HasDerivAt (fun x : ℝ => (B x) ^ (-1 / γ))
      ((a * γ * C / r) * (-1 / γ) * (B r) ^ (-1 / γ - 1)) r :=
    hBder.rpow_const (Or.inl hBrpos.ne')
  have hGraw : HasDerivAt G ((a / r - a * C / (r * B r)) * G r) r := by
    convert hrpowder.mul hBpowder using 1
    · simp only [G]
      rw [Real.rpow_sub_one hrpos.ne', Real.rpow_sub_one hBrpos.ne']
      field_simp [hrpos.ne', hγ.ne', hBrpos.ne']
      ring
  have hscale : r ^ (-a) * G r = (B r) ^ (-1 / γ) := by
    simp only [G]
    rw [Real.rpow_neg hrpos.le, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hrpos a).ne', one_mul]
  have hpower : (r ^ (-a) * G r) ^ γ = (B r)⁻¹ := by
    rw [hscale, ← Real.rpow_mul hBrpos.le]
    rw [show -1 / γ * γ = -1 by field_simp, Real.rpow_neg_one]
  convert hGraw using 1
  rw [hpower]
  field_simp [hrpos.ne', hBrpos.ne']

end PercLib.Analysis
