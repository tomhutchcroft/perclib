/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Sharpness of the Riccati comparison

The power profile `(α / A) * r ^ α` attains the comparison bound and satisfies
the differential equation with equality. The constant profile one satisfies
the reversed differential inequality and eventually lies below the proposed
lower bound.

## Main results

* `riccati_comparison_power_profile` gives the equality profile and its growth.
* `riccati_comparison_constant_counterexample` checks the constant profile and
  shows why the reversed comparison needs divergence.
-/

@[expose] public section

open Filter Set

namespace PercLib.Analysis

/-- The comparison profile is positive and solves the Riccati equation on the closed
initial half-line. Its growth realizes equality in the divergent case as well. -/
theorem riccati_comparison_power_profile {A α r₀ : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hr₀ : 0 < r₀) :
    let f := fun r : ℝ => (α / A) * r ^ α
    Tendsto f atTop atTop ∧
      ∀ r ∈ Ici r₀, 0 < f r ∧ HasDerivWithinAt f
        (A * r ^ (-α - 1) * (f r) ^ 2) (Ici r₀) r := by
  intro f
  refine ⟨(tendsto_rpow_atTop hα).const_mul_atTop (div_pos hα hA), ?_⟩
  intro r hr
  have hpos : 0 < r := hr₀.trans_le (mem_Ici.mp hr)
  refine ⟨mul_pos (div_pos hα hA) (Real.rpow_pos_of_pos hpos α), ?_⟩
  have hderiv := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')).const_mul (α / A)
  have hpow : r ^ (-α - 1) * (r ^ α) ^ 2 = r ^ (α - 1) := by
    rw [pow_two, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1
    ring
  have heq : A * r ^ (-α - 1) * (f r) ^ 2 = (α / A) * (α * r ^ (α - 1)) := by
    calc
      A * r ^ (-α - 1) * (f r) ^ 2 =
          (A * (α / A) ^ 2) * (r ^ (-α - 1) * (r ^ α) ^ 2) := by
            dsimp only [f]
            ring
      _ = (α / A) * (α * r ^ (α - 1)) := by
        rw [hpow]
        field_simp [hA.ne']
  rw [heq]
  exact hderiv.hasDerivWithinAt

/-- The constant profile satisfies the reversed differential inequality and
violates the proposed lower bound when divergence is omitted. -/
theorem riccati_comparison_constant_counterexample {A α r₀ : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hr₀ : 0 < r₀) :
    (∀ r ∈ Ici r₀, 0 < (1 : ℝ) ∧
      HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Ici r₀) r ∧
      0 ≤ A * r ^ (-α - 1) * (1 : ℝ) ^ 2) ∧
    (∃ r ∈ Ici r₀, (1 : ℝ) < (α / A) * r ^ α) ∧
    ¬ Tendsto (fun _ : ℝ => (1 : ℝ)) atTop atTop := by
  refine ⟨?_, ?_, not_tendsto_const_atTop 1 atTop⟩
  · intro r hr
    have hpos : 0 < r := hr₀.trans_le (mem_Ici.mp hr)
    exact ⟨zero_lt_one, (hasDerivAt_const r (1 : ℝ)).hasDerivWithinAt,
      mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hpos.le _)) (sq_nonneg _)⟩
  · have hlim := (tendsto_rpow_atTop hα).const_mul_atTop (div_pos hα hA)
    exact ((eventually_ge_atTop r₀).and (hlim.eventually_gt_atTop 1)).exists

end PercLib.Analysis
