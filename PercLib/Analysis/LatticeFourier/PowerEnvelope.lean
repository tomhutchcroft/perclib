/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Basic

import PercLib.Analysis.SpreadOutWalk.Green

/-! # Fourier envelopes for lattice convolution powers

Fourier inversion bounds every coefficient of a convolution power by one normalized
integral over the radian fundamental box. Gaussian and uniform complementary envelopes
then give a Gaussian-plus-geometric bound.

## Main results

* `norm_latticeConvolutionPow_le_radian_integral` gives the general inversion bound.
* `norm_latticeConvolutionPow_le_gaussian_add_geometric` integrates a two-piece envelope.
-/

@[expose] public section

open MeasureTheory

namespace PercLib.Analysis

/-- Fourier inversion bounds every convolution-power coefficient by the same normalized
integral over the radian fundamental box. -/
theorem norm_latticeConvolutionPow_le_radian_integral {d : ℕ}
    {f : (Fin d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖) (n : ℕ) (x : Fin d → ℤ) :
    ‖latticeConvolutionPow f n x‖ ≤
      ((2 * Real.pi) ^ d)⁻¹ *
        (∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          ‖latticeFourierRadians f k‖ ^ n) := by
  rw [latticeFourierRadians_inversion (latticeFourier_convolutionPow hf n).1 x,
    Fintype.card_fin, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with k
  rw [latticeFourierRadians_convolutionPow hf n, norm_mul, norm_pow]
  have hre : (∑ i, (k i : ℂ) * (x i : ℂ)) =
      ((∑ i, k i * (x i : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hre, neg_mul, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A Gaussian envelope on a measurable part of the radian box and a uniform strict
envelope on its complement give a Gaussian-plus-geometric coefficient bound. -/
theorem norm_latticeConvolutionPow_le_gaussian_add_geometric {d : ℕ}
    {f : (Fin d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖)
    {U : Set (Fin d → ℝ)} (hU : MeasurableSet U)
    (hUB : U ⊆ Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi))
    {c ρ : ℝ} (hc : 0 < c) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hnear : ∀ k ∈ U,
      ‖latticeFourierRadians f k‖ ≤ Real.exp (-c * ∑ i, k i ^ 2))
    (hfar : ∀ k ∈ Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi) \ U,
      ‖latticeFourierRadians f k‖ ≤ ρ)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin d → ℤ) :
    ‖latticeConvolutionPow f n x‖ ≤
      ((2 * Real.pi) ^ d)⁻¹ *
          Real.sqrt (Real.pi / ((n : ℝ) * c)) ^ d +
        ρ ^ n := by
  refine (norm_latticeConvolutionPow_le_radian_integral hf n x).trans ?_
  let F : (Fin d → ℝ) → ℝ := fun k => ‖latticeFourierRadians f k‖
  let B : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi)
  let N : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let b : ℝ := (n : ℝ) * c
  let G : (Fin d → ℝ) → ℝ := fun k => Real.exp (-b * ∑ i, k i ^ 2)
  change N * (∫ k in B, F k ^ n) ≤ N * Real.sqrt (Real.pi / b) ^ d + ρ ^ n
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hF : Continuous F := (continuous_latticeFourierRadians hf).norm
  have hI : IntegrableOn (fun k => F k ^ n) B :=
    (hF.pow n).continuousOn.integrableOn_compact hB
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  have hb : 0 < b := by
    dsimp [b]
    exact mul_pos hnpos hc
  have hG : Integrable G := by
    dsimp [G]
    simp_rw [Finset.mul_sum, Real.exp_sum]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hb)
  have hnear' : (∫ k in U, F k ^ n) ≤ Real.sqrt (Real.pi / b) ^ d := by
    calc
      _ ≤ ∫ k in U, G k := by
        refine setIntegral_mono_on (hI.mono_set hUB) hG.integrableOn hU
          (fun k hk => ?_)
        calc
          F k ^ n ≤ Real.exp (-c * ∑ i, k i ^ 2) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (hnear k hk) n
          _ = G k := by
            rw [← Real.exp_nat_mul]
            congr 1
            dsimp [G, b]
            push_cast
            ring
      _ ≤ ∫ k, G k := setIntegral_le_integral hG
        (Filter.Eventually.of_forall fun k => (Real.exp_pos _).le)
      _ = _ := integral_exp_neg_mul_sum_sq d b
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hBU : MeasurableSet (B \ U) := hB.measurableSet.diff hU
  have hdiff : B \ U ⊆ B := Set.diff_subset
  have hC : IntegrableOn (fun _ : Fin d → ℝ => ρ ^ n) B :=
    continuous_const.continuousOn.integrableOn_compact hB
  have hfarIntegral : (∫ k in B \ U, F k ^ n) ≤ ∫ k in B, ρ ^ n := by
    calc
      _ ≤ ∫ k in B \ U, ρ ^ n := by
        refine setIntegral_mono_on (hI.mono_set hdiff) (hC.mono_set hdiff) hBU
          (fun k hk => ?_)
        exact pow_le_pow_left₀ (norm_nonneg _) (hfar k hk) n
      _ ≤ ∫ k in B, ρ ^ n := by
        refine setIntegral_mono_set hC (Filter.Eventually.of_forall ?_)
          (Filter.Eventually.of_forall hdiff)
        intro k
        exact pow_nonneg hρ₀ n
  have hvol : N * (∫ k in B, (1 : ℝ)) = 1 := by
    have h := integral_torus_eq_radian_box (d := Fin d)
      (fun _ : UnitAddTorus (Fin d) => (1 : ℝ))
    calc
      N * (∫ k in B, (1 : ℝ)) =
          ∫ _ : UnitAddTorus (Fin d), (1 : ℝ) := by
            simpa only [N, B, Fintype.card_fin, smul_eq_mul] using h.symm
      _ = 1 := by simp
  have hfar' : N * (∫ k in B \ U, F k ^ n) ≤ ρ ^ n := by
    calc
      _ ≤ N * (∫ k in B, ρ ^ n) :=
        mul_le_mul_of_nonneg_left hfarIntegral hN
      _ = ρ ^ n * (N * (∫ k in B, (1 : ℝ))) := by
        rw [show (fun _ : Fin d → ℝ => ρ ^ n) =
          fun _ => ρ ^ n * (1 : ℝ) by rfl, integral_const_mul]
        ring
      _ = _ := by rw [hvol, mul_one]
  have hsplit := setIntegral_sdiff hU hI hUB
  linarith only [mul_le_mul_of_nonneg_left hnear' hN, hfar',
    congrArg (fun t : ℝ => N * t) hsplit]

end PercLib.Analysis
