/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Marginal cross-intensity sums

The uniform tail error of a displacement kernel controls the difference
between a finite cross-intensity sum and its rescaled Euclidean power-law sum.

## Main results

* `abs_sum_marginal_cross_intensity_sub_le`: the finite error bound.
* `tendsto_sum_marginal_cross_intensity_sub`: the error tends to zero at large scales.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace PercLib.Models.LongRange

variable {d : ℕ}

/-- For separated finite lattice sets, divide the uniform tail error by the
displacement power and sum over all cross pairs. -/
theorem abs_sum_marginal_cross_intensity_sub_le (J : (Fin d → ℤ) → ℝ)
    (U W : Finset (Fin d → ℤ)) {c R a M η : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hη : 0 ≤ η)
    (hcard : ((U.product W).card : ℝ) ≤ M * R ^ (2 * d)) :
    let v := fun z : Fin d → ℤ =>
      (WithLp.toLp 2 (fun i => (z i : ℝ)) : EuclideanSpace ℝ (Fin d))
    (∀ p ∈ U.product W, a * R ≤ ‖v (p.2 - p.1)‖) →
    (∀ p ∈ U.product W, |J (p.2 - p.1) * ‖v (p.2 - p.1)‖ ^ (2 * d) - c| ≤ η) →
    |(∑ p ∈ U.product W, J (p.2 - p.1)) -
      c * (R ^ (2 * d))⁻¹ *
        ∑ p ∈ U.product W, (‖R⁻¹ • v (p.2 - p.1)‖ ^ (2 * d))⁻¹| ≤ M * η / a ^ (2 * d) := by
  intro v hsep htail
  let n := 2 * d
  let J₀ (p : (Fin d → ℤ) × (Fin d → ℤ)) := J (p.2 - p.1)
  let V (p : (Fin d → ℤ) × (Fin d → ℤ)) := v (p.2 - p.1)
  let K (p : (Fin d → ℤ) × (Fin d → ℤ)) := (‖R⁻¹ • V p‖ ^ n)⁻¹
  let C := c * (R ^ n)⁻¹
  have hlow : 0 < (a * R) ^ n := pow_pos (mul_pos ha hR) _
  have hpoint (p : (Fin d → ℤ) × (Fin d → ℤ)) (hp : p ∈ U.product W) :
      |J₀ p - C * K p| ≤ η / (a * R) ^ n := by
    have hdist : a * R ≤ ‖V p‖ := hsep p hp
    have hdpos : 0 < ‖V p‖ ^ n := pow_pos ((mul_pos ha hR).trans_le hdist) _
    have hscale : C * K p = c / ‖V p‖ ^ n := by
      change c * (R ^ n)⁻¹ * (‖R⁻¹ • V p‖ ^ n)⁻¹ = _
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hR.le), mul_pow, inv_pow]
      field_simp
    calc
      |J₀ p - C * K p| = |J₀ p * ‖V p‖ ^ n - c| / ‖V p‖ ^ n := by
        calc
          _ = |(J₀ p * ‖V p‖ ^ n - c) / ‖V p‖ ^ n| := by
            rw [hscale, sub_div, mul_div_cancel_right₀ _ hdpos.ne']
          _ = _ := by rw [abs_div, abs_of_pos hdpos]
      _ ≤ η / ‖V p‖ ^ n := div_le_div_of_nonneg_right (htail p hp) hdpos.le
      _ ≤ η / (a * R) ^ n :=
        div_le_div_of_nonneg_left hη hlow (pow_le_pow_left₀ (mul_nonneg ha.le hR.le) hdist _)
  change |(∑ p ∈ U.product W, J₀ p) - C * ∑ p ∈ U.product W, K p| ≤ M * η / a ^ n
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ U.product W, |J₀ p - C * K p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ U.product W, η / (a * R) ^ n := sum_le_sum hpoint
    _ = ((U.product W).card : ℝ) * (η / (a * R) ^ n) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (M * R ^ n) * (η / (a * R) ^ n) :=
      mul_le_mul_of_nonneg_right hcard (div_nonneg hη hlow.le)
    _ = M * η / a ^ n := by
      rw [mul_pow]
      field_simp

/-- The finite cross-pair count cancels the scale in the pointwise tail
error, so the kernel replacement error tends to zero. -/
theorem tendsto_sum_marginal_cross_intensity_sub (J : (Fin d → ℤ) → ℝ)
    (U W : ℝ → Finset (Fin d → ℤ)) {c a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    let v := fun z : Fin d → ℤ =>
      (WithLp.toLp 2 (fun i => (z i : ℝ)) : EuclideanSpace ℝ (Fin d))
    (∀ η > 0, ∃ L : ℝ, ∀ z, L ≤ ‖v z‖ → |J z * ‖v z‖ ^ (2 * d) - c| ≤ η) →
    (∀ᶠ R in atTop, ∀ p ∈ (U R).product (W R), a * R ≤ ‖v (p.2 - p.1)‖) →
    (∀ᶠ R in atTop, (((U R).product (W R)).card : ℝ) ≤ M * R ^ (2 * d)) →
    Tendsto (fun R =>
      (∑ p ∈ (U R).product (W R), J (p.2 - p.1)) -
        c * (R ^ (2 * d))⁻¹ *
          ∑ p ∈ (U R).product (W R), (‖R⁻¹ • v (p.2 - p.1)‖ ^ (2 * d))⁻¹) atTop (𝓝 0) := by
  intro v htail hsep hcard
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε * a ^ (2 * d) / (2 * (M + 1))
  have hden : 0 < 2 * (M + 1) := by positivity
  have hη : 0 < η := div_pos (mul_pos hε (pow_pos ha _)) hden
  obtain ⟨L, hL⟩ := htail η hη
  have hsmall : M * η / a ^ (2 * d) < ε := by
    calc
      _ = ε * (M / (2 * (M + 1))) := by
        dsimp [η]
        field_simp
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hden).2 (by linarith)) hε
      _ = ε := mul_one _
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (L / a), hsep, hcard]
    with R hR hLR hsepR hcardR
  rw [Real.dist_eq, sub_zero]
  refine (abs_sum_marginal_cross_intensity_sub_le J (U R) (W R)
    (zero_lt_one.trans_le hR) ha hη.le hcardR hsepR ?_).trans_lt hsmall
  intro p hp
  apply hL
  exact ((div_le_iff₀ ha).mp hLR).trans (mul_comm R a ▸ hsepR p hp)

end PercLib.Models.LongRange
