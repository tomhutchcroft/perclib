/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Basic
public import PercLib.Analysis.SpreadOutWalk.Defs
public import PercLib.Analysis.SpreadOutWalk.Symbol
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Estimates for the uniform box walk

The integral of the squared Fourier symbol is the reciprocal of the number of allowed
steps. This supplies the volume factor when bounding the contribution away from the
maxima of the Fourier symbol.
-/

public section

open MeasureTheory

namespace PercLib.Analysis

/-- The squared masses of the uniform box law sum to one step's mass. -/
theorem tsum_boxStep_sq {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ∑' z, boxStep d L z ^ 2 = (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
  classical
  have h (z : Fin d → ℤ) :
      boxStep d L z ^ 2 = boxStep d L z * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
    rw [boxStep_apply]
    split_ifs <;> simp [pow_two]
  simp_rw [h]
  rw [tsum_mul_right, tsum_boxStep hd hL, one_mul]

private theorem norm_boxStep_complex (d L : ℕ) (z : Fin d → ℤ) :
    ‖(boxStep d L z : ℂ)‖ = boxStep d L z := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (boxStep_nonneg d L z)]

private theorem summable_norm_boxStep_complex {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    Summable (fun z => ‖(boxStep d L z : ℂ)‖) := by
  simp only [norm_boxStep_complex]
  by_contra hn
  have hm := tsum_boxStep hd hL
  rw [tsum_eq_zero_of_not_summable hn] at hm
  exact zero_ne_one hm

/-- Plancherel for the normalized punctured-box symbol on the radian frequency box. -/
theorem boxStep_symbol_sq_integral {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ((2 * Real.pi) ^ d)⁻¹ •
      (∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖ ^ 2) =
        (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
  have hs := summable_norm_boxStep_complex hd hL
  have hp := hasSum_sq_norm_latticeFourierRadians (f := fun z => (boxStep d L z : ℂ))
    hs
  simpa only [norm_boxStep_complex, Fintype.card_fin, tsum_boxStep_sq hd hL] using hp.tsum_eq.symm

/-- On a frequency set where the box symbol is bounded by `ρ`, Plancherel retains
the inverse box-volume factor in the bound on its higher powers. -/
theorem boxStep_symbol_pow_integral_le_of_norm_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ∀ k ∈ s, ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖ ≤ ρ)
    (m : ℕ) :
    ((2 * Real.pi) ^ d)⁻¹ *
      (∫ k in s, ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖ ^ (m + 2)) ≤
        ρ ^ m * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
  let F : (Fin d → ℝ) → ℝ := fun k =>
    ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi)
  let c : ℝ := ((2 * Real.pi) ^ d)⁻¹
  change c * (∫ k in s, F k ^ (m + 2)) ≤ _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF : Continuous F :=
    (continuous_latticeFourierRadians (summable_norm_boxStep_complex hd hL)).norm
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IntegrableOn (fun k => F k ^ 2) B :=
    (hF.pow 2).continuousOn.integrableOn_compact hB
  have hm : IntegrableOn (fun k => F k ^ (m + 2)) B :=
    (hF.pow (m + 2)).continuousOn.integrableOn_compact hB
  have hcomp : (∫ k in s, F k ^ (m + 2)) ≤ ∫ k in s, ρ ^ m * F k ^ 2 := by
    refine setIntegral_mono_on (hm.mono_set hsub) ((h2.mono_set hsub).const_mul _) hs ?_
    intro k hk
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hρ k hk) m) (sq_nonneg _)
  have hmono : (∫ k in s, ρ ^ m * F k ^ 2) ≤ ∫ k in B, ρ ^ m * F k ^ 2 := by
    refine setIntegral_mono_set (h2.const_mul _) (Filter.Eventually.of_forall ?_)
      (Filter.Eventually.of_forall hsub)
    intro k
    exact mul_nonneg (pow_nonneg hρ₀ _) (sq_nonneg (F k))
  calc
    _ ≤ c * (∫ k in B, ρ ^ m * F k ^ 2) := mul_le_mul_of_nonneg_left (hcomp.trans hmono) hc
    _ = _ := by
      rw [integral_const_mul, mul_left_comm]
      congr 1
      exact boxStep_symbol_sq_integral hd hL

/-- The Gaussian integral in lattice frequency coordinates, with the dimension in
the exponent. -/
theorem integral_exp_neg_mul_sum_sq (d : ℕ) (b : ℝ) :
    (∫ k : Fin d → ℝ, Real.exp (-b * ∑ i, k i ^ 2)) =
      Real.sqrt (Real.pi / b) ^ d := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin d) (fun x : ℝ => Real.exp (-b * x ^ 2)),
    integral_gaussian, Fintype.card_fin]

/-- A coordinate of one box step has the exponential moment bound of a centered
random variable supported in `[-L,L]`. -/
theorem tsum_boxStep_mul_exp_coordinate_le {d L : ℕ} (hL : 1 ≤ L) (i : Fin d) (t : ℝ) :
    (∑' z, boxStep d L z * Real.exp (t * (z i : ℝ))) ≤
      Real.exp ((t * (L : ℝ)) ^ 2 / 2) := by
  classical
  let B := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ))
  have hB (z : Fin d → ℤ) : z ∈ B ↔ ∀ j, |z j| ≤ (L : ℤ) := by
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hout (z : Fin d → ℤ) (hz : z ∉ B) : boxStep d L z = 0 := by
    rw [boxStep_apply]
    exact ite_eq_right fun h => hz ((hB z).2 h.2)
  have hsum (g : (Fin d → ℤ) → ℝ) : Summable (fun z => boxStep d L z * g z) :=
    summable_of_ne_finset_zero (s := B) (fun z hz => by simp [hout z hz])
  have hreindex :
      (∑' z, boxStep d L z * Real.exp (-(t * (z i : ℝ)))) =
        ∑' z, boxStep d L z * Real.exp (t * (z i : ℝ)) := by
    simpa only [Equiv.neg_apply, boxStep_neg, Pi.neg_apply, Int.cast_neg, mul_neg] using
      (Equiv.neg (Fin d → ℤ)).tsum_eq (fun z => boxStep d L z * Real.exp (t * (z i : ℝ)))
  have havg :
      (∑' z, boxStep d L z * Real.cosh (t * (z i : ℝ))) =
        ∑' z, boxStep d L z * Real.exp (t * (z i : ℝ)) := by
    simp_rw [Real.cosh_eq, ← mul_div_assoc, mul_add]
    rw [tsum_div_const, (hsum _).tsum_add (hsum _), hreindex, add_self_div_two]
  rw [← havg]
  calc
    _ ≤ ∑' z, boxStep d L z * Real.exp ((t * (L : ℝ)) ^ 2 / 2) := by
      apply (hsum _).tsum_le_tsum _ (hsum _)
      intro z
      by_cases hz : z ∈ B
      · have hi : |(z i : ℝ)| ≤ (L : ℝ) := by exact_mod_cast (hB z).1 hz i
        have ht : |t * (z i : ℝ)| ≤ |t * (L : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]
          exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (boxStep_nonneg d L z)
        refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
        exact div_le_div_of_nonneg_right (sq_le_sq.mpr ht) (by norm_num)
      · simp [hout z hz]
    _ = _ := by
      rw [tsum_mul_right, tsum_boxStep (by have hi := i.isLt; omega : 1 ≤ d) hL, one_mul]

/-- A uniform exponential envelope for the absolute Fourier symbol away from the
period-two exception. -/
theorem norm_boxStep_symbol_pow_le_exp (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > 0, ∀ L : ℕ, 1 ≤ L → (d ≠ 1 ∨ L ≠ 1) →
      ∀ k : Fin d → ℝ, (∀ i, |k i| ≤ Real.pi) → ∀ n : ℕ,
      ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖ ^ n ≤
        Real.exp (-((n : ℝ) * c * min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1)) := by
  obtain ⟨c, hc, hgap⟩ := abs_boxStep_symbol_le d hd
  refine ⟨c, hc, ?_⟩
  intro L hL hex k hk n
  let a := c * min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1
  have hsym :
      ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖ ≤ 1 - a := by
    have hs : Summable (fun z => ‖boxStep d L z‖) := by
      simpa only [Complex.norm_real] using (summable_norm_boxStep_complex hd hL)
    have hcos := latticeFourierRadians_eq_cosine_tsum
      (u := boxStep d L) hs (boxStep_neg d L) k
    rw [hcos]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs]
    exact hgap L hL hex k hk
  have hexp : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  calc
    _ ≤ Real.exp (-a) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hsym.trans hexp) n
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [a]; ring

end PercLib.Analysis
