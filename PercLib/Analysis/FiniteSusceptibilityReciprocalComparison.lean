/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reciprocal comparison for finite susceptibility

Quadratic derivative bounds imply affine bounds for the reciprocal on a
closed interval. Its positive endpoint value is retained when inverting
these bounds.
-/

public section

open Set

namespace PercLib.Analysis

/-- Integrating the derivative bounds for the reciprocal gives the two affine comparisons.
Continuity on the closed interval allows both endpoints. -/
theorem finite_susceptibility_inv_bounds {χ : ℝ → ℝ} {p_c m a p : ℝ}
    (hχ : ContinuousOn χ (Icc 0 p_c)) (hpos : ∀ x ∈ Icc 0 p_c, 0 < χ x)
    (hdiff : ∀ x ∈ Ioo 0 p_c, DifferentiableAt ℝ χ x)
    (hderiv : ∀ x ∈ Ioo 0 p_c,
      m * (1 - a) * χ x ^ 2 ≤ deriv χ x ∧ deriv χ x ≤ m * χ x ^ 2)
    (hp : p ∈ Icc 0 p_c) :
    (χ p_c)⁻¹ + (1 - a) * (m * (p_c - p)) ≤ (χ p)⁻¹ ∧
      (χ p)⁻¹ ≤ (χ p_c)⁻¹ + m * (p_c - p) := by
  have hpc : p_c ∈ Icc 0 p_c := ⟨hp.1.trans hp.2, le_rfl⟩
  let g (x : ℝ) := (χ x)⁻¹
  have hg : ContinuousOn g (Icc 0 p_c) := hχ.inv₀ fun x hx => (hpos x hx).ne'
  have hgderiv (x : ℝ) (hx : x ∈ Ioo 0 p_c) :
      HasDerivAt g (-deriv χ x / χ x ^ 2) x :=
    (hdiff x hx).hasDerivAt.inv (hpos x (Ioo_subset_Icc_self hx)).ne'
  have hgdiff : DifferentiableOn ℝ g (interior (Icc 0 p_c)) := by
    rw [interior_Icc]
    exact fun x hx => (hgderiv x hx).differentiableAt.differentiableWithinAt
  have hbounds : ∀ x ∈ interior (Icc 0 p_c),
      -m ≤ deriv g x ∧ deriv g x ≤ -(m * (1 - a)) := by
    rw [interior_Icc]
    intro x hx
    rw [(hgderiv x hx).deriv]
    have hs : 0 < χ x ^ 2 := pow_pos (hpos x (Ioo_subset_Icc_self hx)) _
    exact ⟨(le_div_iff₀ hs).2 (by simpa only [neg_mul] using neg_le_neg (hderiv x hx).2),
      (div_le_iff₀ hs).2 (by simpa only [neg_mul] using neg_le_neg (hderiv x hx).1)⟩
  have hlo := (convex_Icc (0 : ℝ) p_c).mul_sub_le_image_sub_of_le_deriv hg hgdiff
    (fun x hx => (hbounds x hx).1) p hp p_c hpc hp.2
  have hhi := (convex_Icc (0 : ℝ) p_c).image_sub_le_mul_sub_of_deriv_le hg hgdiff
    (fun x hx => (hbounds x hx).2) p hp p_c hpc hp.2
  dsimp [g] at hlo hhi
  constructor <;> nlinarith only [hlo, hhi]

/-- Positive denominators allow inversion of the affine reciprocal bounds. -/
theorem finite_susceptibility_comparison {χ : ℝ → ℝ} {p_c m a p : ℝ}
    (hm : 0 < m) (ha : a < 1) (hχ : ContinuousOn χ (Icc 0 p_c))
    (hpos : ∀ x ∈ Icc 0 p_c, 0 < χ x)
    (hdiff : ∀ x ∈ Ioo 0 p_c, DifferentiableAt ℝ χ x)
    (hderiv : ∀ x ∈ Ioo 0 p_c,
      m * (1 - a) * χ x ^ 2 ≤ deriv χ x ∧ deriv χ x ≤ m * χ x ^ 2)
    (hp : p ∈ Icc 0 p_c) :
    ((χ p_c)⁻¹ + m * (p_c - p))⁻¹ ≤ χ p ∧
      χ p ≤ ((χ p_c)⁻¹ + (1 - a) * (m * (p_c - p)))⁻¹ := by
  obtain ⟨hlo, hhi⟩ := finite_susceptibility_inv_bounds hχ hpos hdiff hderiv hp
  have hrec := inv_pos.mpr (hpos p hp)
  have hpc := inv_pos.mpr (hpos p_c ⟨hp.1.trans hp.2, le_rfl⟩)
  have heps := mul_nonneg hm.le (sub_nonneg.mpr hp.2)
  have hden := add_pos_of_pos_of_nonneg hpc (mul_nonneg (sub_nonneg.mpr ha.le) heps)
  constructor
  · simpa only [inv_inv] using (inv_le_inv₀ (hrec.trans_le hhi) hrec).2 hhi
  · simpa only [inv_inv] using (inv_le_inv₀ hrec hden).2 hlo

/-- The comparison at zero bounds the product of the degree and the endpoint parameter. -/
theorem finite_susceptibility_endpoint_bounds {χ : ℝ → ℝ} {p_c m a : ℝ}
    (hpc : 0 ≤ p_c) (ha : a < 1) (hχ₀ : χ 0 = 1)
    (hχ : ContinuousOn χ (Icc 0 p_c)) (hpos : ∀ x ∈ Icc 0 p_c, 0 < χ x)
    (hdiff : ∀ x ∈ Ioo 0 p_c, DifferentiableAt ℝ χ x)
    (hderiv : ∀ x ∈ Ioo 0 p_c,
      m * (1 - a) * χ x ^ 2 ≤ deriv χ x ∧ deriv χ x ≤ m * χ x ^ 2) :
    1 - (χ p_c)⁻¹ ≤ m * p_c ∧ m * p_c ≤ (1 - (χ p_c)⁻¹) / (1 - a) := by
  obtain ⟨hlo, hhi⟩ := finite_susceptibility_inv_bounds hχ hpos hdiff hderiv
    (show (0 : ℝ) ∈ Icc 0 p_c from ⟨le_rfl, hpc⟩)
  simp only [hχ₀, inv_one, sub_zero] at hlo hhi
  exact ⟨by linarith, (le_div_iff₀ (sub_pos.mpr ha)).2 (by linarith)⟩

/-- A relative displacement from the endpoint has degree-normalized size `m * p_c * δ`. -/
theorem finite_susceptibility_relative_displacement (m p_c δ : ℝ) :
    m * (p_c - p_c * (1 - δ)) = m * p_c * δ := by
  ring

end PercLib.Analysis
