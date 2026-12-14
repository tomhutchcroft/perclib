/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Conditional four-point matching bounds

Squaring one pair contribution produces the product of all six pair values
times the matching containing that pair. Bounding all six contributions
retains the maximum over the three matchings. Nonnegativity then gives
the corresponding sum bound.
-/

@[expose] public section

namespace PercLib.Analysis

private theorem matching_pair_sq_le {a b c x y : ℝ}
    (hb : b ^ 2 ≤ 8 * x) (hc : c ^ 2 ≤ 8 * y) :
    (a * b * c) ^ 2 ≤ 64 * (a ^ 2 * x * y) := by
  have h := mul_le_mul hb hc (sq_nonneg c) ((sq_nonneg b).trans hb)
  calc
    (a * b * c) ^ 2 = a ^ 2 * (b ^ 2 * c ^ 2) := by ring
    _ ≤ a ^ 2 * (8 * x * (8 * y)) := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    _ = _ := by ring

private theorem matching_max_sq_le {x y B : ℝ} (hx : x ^ 2 ≤ B) (hy : y ^ 2 ≤ B) :
    (max x y) ^ 2 ≤ B := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- The four assumed triple-square bounds and the assumed maximum bound imply
the four-point estimates using the maximum and sum of the three matching weights. -/
theorem four_point_matching_algebra {u a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ b₁₂₃ b₁₂₄ b₁₃₄ b₂₃₄ : ℝ}
    (_hu : 0 ≤ u) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃) (ha₁₄ : 0 ≤ a₁₄)
    (ha₂₃ : 0 ≤ a₂₃) (ha₂₄ : 0 ≤ a₂₄) (ha₃₄ : 0 ≤ a₃₄)
    (_hb₁₂₃ : 0 ≤ b₁₂₃) (_hb₁₂₄ : 0 ≤ b₁₂₄) (_hb₁₃₄ : 0 ≤ b₁₃₄) (_hb₂₃₄ : 0 ≤ b₂₃₄)
    (h₁₂₃ : b₁₂₃ ^ 2 ≤ 8 * (a₁₂ * a₁₃ * a₂₃))
    (h₁₂₄ : b₁₂₄ ^ 2 ≤ 8 * (a₁₂ * a₁₄ * a₂₄))
    (h₁₃₄ : b₁₃₄ ^ 2 ≤ 8 * (a₁₃ * a₁₄ * a₃₄))
    (h₂₃₄ : b₂₃₄ ^ 2 ≤ 8 * (a₂₃ * a₂₄ * a₃₄)) :
    let P₁₂ := a₁₂ * b₁₃₄ * b₂₃₄
    let P₁₃ := a₁₃ * b₁₂₄ * b₂₃₄
    let P₁₄ := a₁₄ * b₁₂₃ * b₂₃₄
    let P₂₃ := a₂₃ * b₁₂₄ * b₁₃₄
    let P₂₄ := a₂₄ * b₁₂₃ * b₁₃₄
    let P₃₄ := a₃₄ * b₁₂₃ * b₁₂₄
    let P := max P₁₂ (max P₁₃ (max P₁₄ (max P₂₃ (max P₂₄ P₃₄))))
    let D := a₁₂ * a₁₃ * a₁₄ * a₂₃ * a₂₄ * a₃₄
    let M := max (a₁₂ * a₃₄) (max (a₁₃ * a₂₄) (a₁₄ * a₂₃))
    u ^ 2 ≤ 108 * P →
      u ^ 4 ≤ 746496 * D * M ∧
        u ^ 4 ≤ 746496 * D * (a₁₂ * a₃₄ + a₁₃ * a₂₄ + a₁₄ * a₂₃) := by
  intro P₁₂ P₁₃ P₁₄ P₂₃ P₂₄ P₃₄ P D M hfour
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM₁ : a₁₂ * a₃₄ ≤ M := le_max_left _ _
  have hM₂ : a₁₃ * a₂₄ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃ : a₁₄ * a₂₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have raise_to_max {p m : ℝ} (h : p ^ 2 ≤ 64 * D * m) (hm : m ≤ M) :
      p ^ 2 ≤ 64 * D * M :=
    h.trans (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) hD))
  have hP₁₂ : P₁₂ ^ 2 ≤ 64 * D * M := raise_to_max (m := a₁₂ * a₃₄) (by
    calc
      P₁₂ ^ 2 ≤ _ := matching_pair_sq_le (a := a₁₂) h₁₃₄ h₂₃₄
      _ = _ := by dsimp [D]; ring) hM₁
  have hP₁₃ : P₁₃ ^ 2 ≤ 64 * D * M := raise_to_max (m := a₁₃ * a₂₄) (by
    calc
      P₁₃ ^ 2 ≤ _ := matching_pair_sq_le (a := a₁₃) h₁₂₄ h₂₃₄
      _ = _ := by dsimp [D]; ring) hM₂
  have hP₁₄ : P₁₄ ^ 2 ≤ 64 * D * M := raise_to_max (m := a₁₄ * a₂₃) (by
    calc
      P₁₄ ^ 2 ≤ _ := matching_pair_sq_le (a := a₁₄) h₁₂₃ h₂₃₄
      _ = _ := by dsimp [D]; ring) hM₃
  have hP₂₃ : P₂₃ ^ 2 ≤ 64 * D * M := raise_to_max (m := a₁₄ * a₂₃) (by
    calc
      P₂₃ ^ 2 ≤ _ := matching_pair_sq_le (a := a₂₃) h₁₂₄ h₁₃₄
      _ = _ := by dsimp [D]; ring) hM₃
  have hP₂₄ : P₂₄ ^ 2 ≤ 64 * D * M := raise_to_max (m := a₁₃ * a₂₄) (by
    calc
      P₂₄ ^ 2 ≤ _ := matching_pair_sq_le (a := a₂₄) h₁₂₃ h₁₃₄
      _ = _ := by dsimp [D]; ring) hM₂
  have hP₃₄ : P₃₄ ^ 2 ≤ 64 * D * M := raise_to_max (m := a₁₂ * a₃₄) (by
    calc
      P₃₄ ^ 2 ≤ _ := matching_pair_sq_le (a := a₃₄) h₁₂₃ h₁₂₄
      _ = _ := by dsimp [D]; ring) hM₁
  have hP : P ^ 2 ≤ 64 * D * M :=
    matching_max_sq_le hP₁₂ (matching_max_sq_le hP₁₃ (matching_max_sq_le hP₁₄
      (matching_max_sq_le hP₂₃ (matching_max_sq_le hP₂₄ hP₃₄))))
  have hmain : u ^ 4 ≤ 746496 * D * M := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ ≤ (108 * P) ^ 2 := pow_le_pow_left₀ (sq_nonneg u) hfour 2
      _ = 108 ^ 2 * P ^ 2 := by ring
      _ ≤ 108 ^ 2 * (64 * D * M) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
      _ = _ := by ring
  have hsum : M ≤ a₁₂ * a₃₄ + a₁₃ * a₂₄ + a₁₄ * a₂₃ := by
    have h₁ : 0 ≤ a₁₂ * a₃₄ := mul_nonneg ha₁₂ ha₃₄
    have h₂ : 0 ≤ a₁₃ * a₂₄ := mul_nonneg ha₁₃ ha₂₄
    have h₃ : 0 ≤ a₁₄ * a₂₃ := mul_nonneg ha₁₄ ha₂₃
    dsimp [M]
    simp only [max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hD))⟩

end PercLib.Analysis
