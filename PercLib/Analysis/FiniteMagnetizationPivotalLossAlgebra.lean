/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-! # Combining the finite magnetization pivotal losses

The given two-arm lower bound is multiplied by its nonnegative prefactor.
Subtracting the two upper bounds yields the coefficient with its positive part.
-/

@[expose] public section

namespace PercLib.Analysis

/-- The numerical two-arm estimate and the two pivotal loss bounds give the
finite magnetization coefficient. The two-arm lower bound can have either sign. -/
theorem finite_magnetization_pivotal_loss_algebra
    {m : ℕ} (_hm : 1 ≤ m) {p M χγ η L X₁ X₂ X₃ : ℝ}
    (hp : 0 ≤ p) (_hp₁ : p < 1) (_hM : 0 ≤ M) (hχγ : 0 ≤ χγ) (_hη : 0 ≤ η) :
    let b := max (1 - η) 0
    let c := (m.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (m - 2)
    c * M ^ 2 * (b ^ 2 - η) ≤ L →
    X₁ = (m : ℝ) * p * χγ * L →
    X₂ ≤ (m : ℝ) * p ^ 2 * χγ * M ^ 2 →
    X₃ ≤ (m : ℝ) * p * η * χγ * M ^ 2 →
    X₁ - X₂ - X₃ ≤ M →
    ((m : ℝ) * p * (c * (b ^ 2 - η) - p - η)) * M ^ 2 * χγ ≤ M := by
  intro b c hL hX₁ hX₂ hX₃ hdecomp
  have hfactor : 0 ≤ (m : ℝ) * p * χγ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hχγ
  have hfirst : (m : ℝ) * p * χγ * (c * M ^ 2 * (b ^ 2 - η)) ≤ X₁ := by
    rw [hX₁]
    exact mul_le_mul_of_nonneg_left hL hfactor
  calc
    ((m : ℝ) * p * (c * (b ^ 2 - η) - p - η)) * M ^ 2 * χγ =
        (m : ℝ) * p * χγ * (c * M ^ 2 * (b ^ 2 - η)) -
          (m : ℝ) * p ^ 2 * χγ * M ^ 2 - (m : ℝ) * p * η * χγ * M ^ 2 := by ring
    _ ≤ X₁ - X₂ - X₃ := sub_le_sub (sub_le_sub hfirst hX₂) hX₃
    _ ≤ M := hdecomp

end PercLib.Analysis
