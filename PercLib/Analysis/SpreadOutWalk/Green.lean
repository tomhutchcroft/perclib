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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import PercLib.Models.LongRange.PowerLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Data.Nat.Choose.Central

/-!
# Estimates for the uniform box walk

The integral of the squared Fourier symbol is the reciprocal of the number of allowed
steps. This supplies the volume factor when bounding the contribution away from the
maxima of the Fourier symbol.
-/

public section

open MeasureTheory
open scoped Interval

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

/-- The contribution near zero is bounded by the Gaussian integral, and the remaining
frequencies retain the inverse box-volume factor. -/
theorem boxStep_symbol_pow_integral_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > 0, ∀ L : ℕ, 1 ≤ L → (d ≠ 1 ∨ L ≠ 1) → ∀ m : ℕ,
      ((2 * Real.pi) ^ d)⁻¹ *
        (∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖ ^ (m + 2)) ≤
      ((2 * Real.pi) ^ d)⁻¹ *
          Real.sqrt (Real.pi / (((m : ℝ) + 2) * c * (L : ℝ) ^ 2)) ^ d +
        Real.exp (-c) ^ m * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨c, hc, henv⟩ := norm_boxStep_symbol_pow_le_exp d hd
  refine ⟨c, hc, ?_⟩
  intro L hL hex m
  let F : (Fin d → ℝ) → ℝ := fun k =>
    ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi)
  let Q : (Fin d → ℝ) → ℝ := fun k => (L : ℝ) ^ 2 * ∑ i, k i ^ 2
  let S := B ∩ {k | Q k ≤ 1}
  let N : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let b : ℝ := ((m : ℝ) + 2) * c * (L : ℝ) ^ 2
  let G : (Fin d → ℝ) → ℝ := fun k => Real.exp (-b * ∑ i, k i ^ 2)
  change N * (∫ k in B, F k ^ (m + 2)) ≤ _
  have hQ : Continuous Q := by dsimp [Q]; fun_prop
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hS : MeasurableSet S := hB.measurableSet.inter
    (measurableSet_le hQ.measurable measurable_const)
  have hSB : S ⊆ B := Set.inter_subset_left
  have hF : Continuous F :=
    (continuous_latticeFourierRadians (summable_norm_boxStep_complex hd hL)).norm
  have hI : IntegrableOn (fun k => F k ^ (m + 2)) B :=
    (hF.pow _).continuousOn.integrableOn_compact hB
  have hk (k : Fin d → ℝ) (hkB : k ∈ B) : ∀ i, |k i| ≤ Real.pi := by
    intro i
    exact abs_le.mpr (hkB i (Set.mem_univ i))
  have hfar : N * (∫ k in B \ S, F k ^ (m + 2)) ≤
      Real.exp (-c) ^ m * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
    refine boxStep_symbol_pow_integral_le_of_norm_le hd hL (hB.measurableSet.diff hS)
      Set.sdiff_subset (Real.exp_pos _).le (fun k hk' => ?_) m
    have hkQ : 1 ≤ Q k := le_of_lt (lt_of_not_ge fun h => hk'.2 ⟨hk'.1, h⟩)
    dsimp [Q] at hkQ
    simpa only [pow_one, Nat.cast_one, one_mul, mul_one, min_eq_right hkQ] using
      henv L hL hex k (hk k hk'.1) 1
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hb : 0 < b := by dsimp [b]; positivity
  have hG : Integrable G := by
    dsimp [G]
    simp_rw [Finset.mul_sum, Real.exp_sum]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hb)
  have hnear : (∫ k in S, F k ^ (m + 2)) ≤ Real.sqrt (Real.pi / b) ^ d := by
    calc
      _ ≤ ∫ k in S, G k := by
        refine setIntegral_mono_on (hI.mono_set hSB) hG.integrableOn hS (fun k hk' => ?_)
        have h := henv L hL hex k (hk k hk'.1) (m + 2)
        rw [Nat.cast_add, Nat.cast_ofNat, min_eq_left hk'.2] at h
        convert h using 2
        dsimp [G, b, Q]
        ring
      _ ≤ ∫ k, G k := setIntegral_le_integral hG
        (Filter.Eventually.of_forall fun k => (Real.exp_pos _).le)
      _ = _ := integral_exp_neg_mul_sum_sq d b
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hsplit := setIntegral_sdiff hS hI hSB
  linarith only [mul_le_mul_of_nonneg_left hnear hN, hfar,
    congrArg (fun t : ℝ => N * t) hsplit]

/-- Fourier inversion bounds every convolution coefficient by the same normalized integral. -/
theorem norm_boxStep_convolutionPow_le_symbol_integral {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (n : ℕ) (x : Fin d → ℤ) :
    ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖ ≤
      ((2 * Real.pi) ^ d)⁻¹ *
        (∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          ‖latticeFourierRadians (fun z => (boxStep d L z : ℂ)) k‖ ^ n) := by
  have hs := summable_norm_boxStep_complex hd hL
  rw [latticeFourierRadians_inversion (latticeFourier_convolutionPow hs n).1 x,
    Fintype.card_fin, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with k
  rw [latticeFourierRadians_convolutionPow hs n, norm_mul, norm_pow]
  have hre : (∑ i, (k i : ℂ) * (x i : ℂ)) =
      ((∑ i, k i * (x i : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hre, neg_mul, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Fourier bound for every coefficient of order at least two, outside the period-two case. -/
theorem norm_boxStep_convolutionPow_le_gaussian_add_geometric (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > 0, ∀ L : ℕ, 1 ≤ L → (d ≠ 1 ∨ L ≠ 1) → ∀ (m : ℕ) (x : Fin d → ℤ),
      ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) (m + 2) x‖ ≤
        ((2 * Real.pi) ^ d)⁻¹ *
            Real.sqrt (Real.pi / (((m : ℝ) + 2) * c * (L : ℝ) ^ 2)) ^ d +
          Real.exp (-c) ^ m * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨c, hc, h⟩ := boxStep_symbol_pow_integral_le d hd
  exact ⟨c, hc, fun L hL hex m x =>
    (norm_boxStep_convolutionPow_le_symbol_integral hd hL (m + 2) x).trans (h L hL hex m)⟩

/-- A local bound uniform in box size outside the period-two case. -/
theorem norm_boxStep_convolutionPow_le_of_nonexception (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ L : ℕ, 1 ≤ L → (d ≠ 1 ∨ L ≠ 1) → ∀ (m : ℕ) (x : Fin d → ℤ),
      ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) (m + 2) x‖ ≤
        C * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt ((m : ℝ) + 2) ^ d)⁻¹ := by
  obtain ⟨c, hc, h⟩ := norm_boxStep_convolutionPow_le_gaussian_add_geometric d hd
  let A := (3 * Real.sqrt (Real.pi / c) / (2 * Real.pi)) ^ d
  let H := (d.factorial : ℝ) * Real.exp (2 * c) / c ^ d
  refine ⟨A + H, by dsimp [A, H]; positivity, ?_⟩
  intro L hL hex m x
  let D : ℝ := (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)
  let n : ℝ := (m : ℝ) + 2
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  have hn : 1 ≤ n := by dsimp [n]; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hnp : 0 < n := by linarith
  have hdpos : 0 < (2 * L + 1) ^ d - 1 := by
    have hp := one_lt_pow₀ (show 1 < 2 * L + 1 by omega) (show d ≠ 0 by omega)
    omega
  have hDpos : 0 < D := by dsimp [D]; exact_mod_cast hdpos
  have hD : D ≤ (3 * (L : ℝ)) ^ d := by
    calc
      D ≤ (((2 * L + 1) ^ d : ℕ) : ℝ) := by
        dsimp [D]
        exact_mod_cast (Nat.sub_le ((2 * L + 1) ^ d) 1)
      _ ≤ _ := by
        push_cast
        apply pow_le_pow_left₀ (by positivity)
        linarith
  have hnear : ((2 * Real.pi) ^ d)⁻¹ *
      Real.sqrt (Real.pi / (n * c * (L : ℝ) ^ 2)) ^ d ≤
        A * D⁻¹ * (Real.sqrt n ^ d)⁻¹ := by
    have hsqrt : Real.sqrt (Real.pi / (n * c * (L : ℝ) ^ 2)) =
        Real.sqrt (Real.pi / c) / (Real.sqrt n * L) := by
      rw [show Real.pi / (n * c * (L : ℝ) ^ 2) =
        (Real.pi / c) / (n * (L : ℝ) ^ 2) by field_simp]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hnp.le, Real.sqrt_sq hLp.le]
    have hi : ((3 * (L : ℝ)) ^ d)⁻¹ ≤ D⁻¹ :=
      inv_anti₀ hDpos hD
    calc
      _ = A * ((3 * (L : ℝ)) ^ d)⁻¹ * (Real.sqrt n ^ d)⁻¹ := by
        rw [hsqrt]
        dsimp [A]
        simp only [div_pow, mul_pow]
        have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnp
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi (by dsimp [A]; positivity)) (by positivity)
  have hfar : Real.exp (-c) ^ m ≤ H * (Real.sqrt n ^ d)⁻¹ := by
    have hs : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left hnp.le]
      nlinarith only [hn]
    have hp := Real.pow_div_factorial_le_exp (c * n) (by positivity) d
    have hpow : (Real.sqrt n) ^ d ≤ n ^ d := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs d
    have haux : (c ^ d * n ^ d) ≤ (d.factorial : ℝ) * Real.exp (c * n) := by
      rw [← mul_pow]
      exact ((div_le_iff₀ (show (0 : ℝ) < (d.factorial : ℝ) by positivity)).1 hp).trans_eq
        (mul_comm _ _)
    rw [← Real.exp_nat_mul, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < Real.sqrt n ^ d)).2
    calc
      _ ≤ Real.exp ((m : ℝ) * -c) * n ^ d := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ Real.exp ((m : ℝ) * -c) * ((d.factorial : ℝ) * Real.exp (c * n) / c ^ d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using haux)
      _ = H := by
        dsimp [H, n]
        rw [← mul_div_assoc, mul_left_comm, ← Real.exp_add]
        congr 3
        ring
  refine (h L hL hex m x).trans ?_
  change _ ≤ (A + H) * D⁻¹ * (Real.sqrt n ^ d)⁻¹
  have hf := mul_le_mul_of_nonneg_right hfar (show 0 ≤ D⁻¹ by positivity)
  calc
    _ ≤ A * D⁻¹ * (Real.sqrt n ^ d)⁻¹ + (H * (Real.sqrt n ^ d)⁻¹) * D⁻¹ :=
      add_le_add hnear hf
    _ = _ := by ring

private theorem boxStep_period_two_symbol (k : Fin 1 → ℝ) :
    latticeFourierRadians (fun z => (boxStep 1 1 z : ℂ)) k = (Real.cos (k 0) : ℂ) := by
  have hs : Summable (fun z => ‖boxStep 1 1 z‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (boxStep_nonneg 1 1 _)]
    by_contra hn
    have h := tsum_boxStep (d := 1) (L := 1) (by omega) (by omega)
    rw [tsum_eq_zero_of_not_summable hn] at h
    exact zero_ne_one h
  rw [latticeFourierRadians_eq_cosine_tsum hs (boxStep_neg 1 1)]
  norm_cast
  rw [boxStep_symbol_eq_prod]
  norm_num [Fin.sum_univ_succ]
  have hI : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hI]
  simp [Real.cos_neg]
  ring

private theorem integral_abs_cos_pow_eq (n : ℕ) :
    (∫ x in (-Real.pi)..Real.pi, |Real.cos x| ^ n) =
      2 * ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n := by
  let f : ℝ → ℝ := fun x => |Real.cos x| ^ n
  have hf : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    (Real.continuous_cos.abs.pow n).intervalIntegrable a b
  have hneg : (∫ x in (-Real.pi)..0, f x) = ∫ x in 0..Real.pi, f x := by
    calc
      _ = ∫ x in (0 : ℝ)..Real.pi, f (-x) := by
        simpa only [neg_zero] using
          (intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro x _
        simp [f, Real.cos_neg]
  have hhalf : (∫ x in (0 : ℝ)..Real.pi, f x) =
      2 * ∫ x in (0 : ℝ)..Real.pi / 2, Real.cos x ^ n := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 (Real.pi / 2))
      (hf (Real.pi / 2) Real.pi)]
    have hright : (∫ x in Real.pi / 2..Real.pi, f x) =
        ∫ x in (0 : ℝ)..Real.pi / 2, Real.cos x ^ n := by
      calc
        _ = ∫ x in (0 : ℝ)..Real.pi / 2, f (Real.pi - x) := by
          simpa only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using
            (intervalIntegral.integral_comp_sub_left (f := f) (a := 0)
              (b := Real.pi / 2) Real.pi).symm
        _ = _ := by
          apply intervalIntegral.integral_congr
          intro x hx
          have hx' : x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2) := hx
          rw [Set.uIcc_of_le (by positivity)] at hx'
          have hcos : Real.cos (Real.pi - x) = -Real.cos x := by
            rw [Real.cos_pi_sub]
          simp only [f, hcos, abs_neg]
          rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
            ⟨(neg_nonpos.mpr (by positivity : 0 ≤ Real.pi / 2)).trans hx'.1, hx'.2⟩)]
    rw [hright, two_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2) := hx
    rw [Set.uIcc_of_le (by positivity)] at hx'
    simp only [f]
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr (by positivity : 0 ≤ Real.pi / 2)).trans hx'.1, hx'.2⟩)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-Real.pi) 0) (hf 0 Real.pi),
    hneg, hhalf, EulerSine.integral_cos_pow_eq]
  ring

private theorem integral_sin_pow_even_eq_centralBinom (q : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * q)) =
      Real.pi * (q.centralBinom : ℝ) / 4 ^ q := by
  rw [integral_sin_pow_even]
  have hprod : ∏ i ∈ Finset.range q, (2 * (i : ℝ) + 1) / (2 * i + 2) =
      (q.centralBinom : ℝ) / 4 ^ q := by
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Finset.prod_range_succ, ih, pow_succ]
        have hrec := congrArg (fun n : ℕ => (n : ℝ)) (Nat.succ_mul_centralBinom_succ q)
        push_cast at hrec
        field_simp
        nlinarith
  rw [hprod]
  ring

private theorem integral_sin_pow_le_inv_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n) ≤
      Real.pi * (Real.sqrt n)⁻¹ := by
  let q := n / 2
  have hfloor : 2 * q ≤ n := by dsimp [q]; omega
  have hceil : n ≤ 2 * q + 1 := by
    dsimp [q]
    omega
  have hmono := integral_sin_pow_antitone hfloor
  change (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n) ≤
    ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * q) at hmono
  rw [integral_sin_pow_even_eq_centralBinom] at hmono
  have hcb := Nat.centralBinom_mul_sqrt_le_four_pow q
  have hfour : (0 : ℝ) < 4 ^ q := by positivity
  have hqroot : 0 < Real.sqrt (2 * (q : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hratio : (q.centralBinom : ℝ) / 4 ^ q ≤
      (Real.sqrt (2 * (q : ℝ) + 1))⁻¹ := by
    rw [div_le_iff₀ hfour, le_inv_mul_iff₀ hqroot]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hcb
  have hnroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (q : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hceil
  have hinv : (Real.sqrt (2 * (q : ℝ) + 1))⁻¹ ≤ (Real.sqrt n)⁻¹ :=
    inv_anti₀ hnroot hsqrt
  calc
    _ ≤ Real.pi * ((q.centralBinom : ℝ) / 4 ^ q) := by
      simpa only [div_eq_mul_inv, mul_assoc] using hmono
    _ ≤ _ := mul_le_mul_of_nonneg_left (hratio.trans hinv) Real.pi_pos.le

private theorem integral_fin_one_abs_cos_pow (n : ℕ) :
    (∫ k : Fin 1 → ℝ in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
      |Real.cos (k 0)| ^ n) =
      ∫ x in Set.Icc (-Real.pi) Real.pi, |Real.cos x| ^ n := by
  have hB : MeasurableSet (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-Real.pi) Real.pi)) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  rw [← integral_indicator hB]
  have hpoint : (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-Real.pi) Real.pi)).indicator
      (fun k : Fin 1 → ℝ => |Real.cos (k 0)| ^ n) =
      fun k => ∏ i, (Set.Icc (-Real.pi) Real.pi).indicator
        (fun x => |Real.cos x| ^ n) (k i) := by
    funext k
    by_cases hk : k ∈ Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-Real.pi) Real.pi)
    · simp only [Set.indicator_of_mem hk]
      simp [hk 0 (Set.mem_univ 0)]
    · rw [Set.indicator_of_notMem hk]
      have h0 : k 0 ∉ Set.Icc (-Real.pi) Real.pi := by
        intro h0
        apply hk
        intro i _
        simpa [Subsingleton.elim i 0] using h0
      simp [h0]
  rw [hpoint, integral_fintype_prod_volume_eq_prod]
  simp [← integral_indicator measurableSet_Icc]

/-- In the period-two case, splitting the two Fourier maxima gives the local
coefficient bound with the same diffusive exponent as in the aperiodic cases. -/
theorem norm_boxStep_convolutionPow_le_period_two (m : ℕ) (x : Fin 1 → ℤ) :
    ‖latticeConvolutionPow (fun z => (boxStep 1 1 z : ℂ)) (m + 2) x‖ ≤
      (Real.sqrt ((m : ℝ) + 2))⁻¹ := by
  let n := m + 2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hfourier := norm_boxStep_convolutionPow_le_symbol_integral
    (d := 1) (L := 1) (by omega) (by omega) n x
  simp_rw [boxStep_period_two_symbol, Complex.norm_real, Real.norm_eq_abs] at hfourier
  rw [integral_fin_one_abs_cos_pow] at hfourier
  have hset_interval :
      (∫ t in Set.Icc (-Real.pi) Real.pi, |Real.cos t| ^ n) =
        ∫ t in (-Real.pi)..Real.pi, |Real.cos t| ^ n := by
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (a := -Real.pi) (b := Real.pi)
        (f := fun t => |Real.cos t| ^ n) hpi]
  rw [hset_interval, integral_abs_cos_pow_eq] at hfourier
  have hsine := integral_sin_pow_le_inv_sqrt n hn
  have hnonneg : 0 ≤ ((2 * Real.pi) ^ (1 : ℕ))⁻¹ := by positivity
  calc
    _ ≤ ((2 * Real.pi) ^ (1 : ℕ))⁻¹ *
        (2 * ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ n) := hfourier
    _ ≤ ((2 * Real.pi) ^ (1 : ℕ))⁻¹ *
        (2 * (Real.pi * (Real.sqrt n)⁻¹)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsine (by positivity)) hnonneg
    _ = (Real.sqrt n)⁻¹ := by
      field_simp [Real.pi_ne_zero]
    _ = _ := by congr 2; dsimp [n]; norm_num

/-- At time one, every coefficient is at most the mass of an allowed step. -/
theorem norm_boxStep_convolutionPow_one_le (d L : ℕ) (x : Fin d → ℤ) :
    ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) 1 x‖ ≤
      (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
  classical
  have h : latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) 1 x =
      (boxStep d L x : ℂ) := by
    simp only [latticeConvolutionPow]
    rw [tsum_eq_single 0]
    · simp
    · intro y hy
      simp [hy]
  rw [h, Complex.norm_real, Real.norm_of_nonneg (boxStep_nonneg d L x), boxStep_apply]
  split_ifs
  · rfl
  · positivity

/-- The local coefficient bound at every positive time, uniformly over box sizes. -/
theorem norm_boxStep_convolutionPow_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ L : ℕ, 1 ≤ L → ∀ n : ℕ, 1 ≤ n → ∀ x : Fin d → ℤ,
      ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖ ≤
        C * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (n : ℝ) ^ d)⁻¹ := by
  obtain ⟨C, hC, h⟩ := norm_boxStep_convolutionPow_le_of_nonexception d hd
  refine ⟨C + 2, by positivity, ?_⟩
  intro L hL n hn x
  by_cases h1 : n = 1
  · subst n
    simpa only [Nat.cast_one, Real.sqrt_one, one_pow, inv_one, mul_one] using
      (norm_boxStep_convolutionPow_one_le d L x).trans
        (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ C + 2))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.cast_add, Nat.cast_ofNat]
  by_cases he : d ≠ 1 ∨ L ≠ 1
  · refine (h L hL he m x).trans ?_
    gcongr
    linarith
  · push Not at he
    obtain ⟨rfl, rfl⟩ := he
    refine (norm_boxStep_convolutionPow_le_period_two m x).trans ?_
    norm_num
    have hs : 0 ≤ (Real.sqrt ((m : ℝ) + 2))⁻¹ := by positivity
    exact (le_mul_of_one_le_left hs (by linarith : 1 ≤ (C + 2) * (1 / 2 : ℝ)))

section Concentration

variable {d : Type*} [Fintype d]

private theorem latticeConvolutionPow_mul_exp (f : (d → ℤ) → ℂ) (a : (d → ℤ) →+ ℝ)
    (n : ℕ) (x : d → ℤ) :
    latticeConvolutionPow (fun z => f z * (Real.exp (a z) : ℂ)) n x =
      latticeConvolutionPow f n x * (Real.exp (a x) : ℂ) := by
  classical
  induction n generalizing x with
  | zero =>
      by_cases hx : x = 0
      · simp [hx, latticeConvolutionPow]
      · simp [hx, latticeConvolutionPow]
  | succ n ih =>
      rw [latticeConvolutionPow, latticeConvolutionPow, ← tsum_mul_right]
      apply tsum_congr
      intro y
      rw [ih]
      have h : (Real.exp (a y) : ℂ) * (Real.exp (a (x - y)) : ℂ) =
          (Real.exp (a x) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, ← map_add]
        congr 3
        abel
      rw [← h]
      ring

private theorem tsum_latticeConvolutionPow_mul_exp (f : (d → ℤ) → ℂ) (a : (d → ℤ) →+ ℝ)
    (hf : Summable fun z => ‖f z * (Real.exp (a z) : ℂ)‖) (n : ℕ) :
    (∑' z, latticeConvolutionPow f n z * (Real.exp (a z) : ℂ)) =
      (∑' z, f z * (Real.exp (a z) : ℂ)) ^ n := by
  simp_rw [← latticeConvolutionPow_mul_exp f a n]
  simpa only [latticeFourier_zero] using (latticeFourier_convolutionPow hf n).2 0

private theorem latticeConvolutionPow_eq_ofReal_of_nonneg
    (u : (d → ℤ) → ℝ) (hu : ∀ x, 0 ≤ u x) (n : ℕ) :
    ∀ x, ∃ p : ℝ, 0 ≤ p ∧ latticeConvolutionPow (fun z => (u z : ℂ)) n x = (p : ℂ) := by
  classical
  induction n with
  | zero =>
      intro x
      by_cases hx : x = 0
      · exact ⟨1, zero_le_one, by simp [latticeConvolutionPow, hx]⟩
      · exact ⟨0, le_rfl, by simp [latticeConvolutionPow, hx]⟩
  | succ n ih =>
      choose p hp he using ih
      intro x
      refine ⟨∑' y, p y * u (x - y), tsum_nonneg fun y => mul_nonneg (hp y) (hu _), ?_⟩
      rw [latticeConvolutionPow, Complex.ofReal_tsum]
      simp only [he, Complex.ofReal_mul]

private theorem tsum_norm_latticeConvolutionPow_mul_exp
    (u : (d → ℤ) → ℝ) (hu : ∀ x, 0 ≤ u x) (a : (d → ℤ) →+ ℝ)
    (h : Summable fun z => ‖(u z : ℂ) * (Real.exp (a z) : ℂ)‖) (n : ℕ) :
    (∑' z, ‖latticeConvolutionPow (fun x => (u x : ℂ)) n z‖ * Real.exp (a z)) =
      (∑' z, u z * Real.exp (a z)) ^ n := by
  have hnorm (z : d → ℤ) :
      (‖latticeConvolutionPow (fun x => (u x : ℂ)) n z‖ : ℂ) =
        latticeConvolutionPow (fun x => (u x : ℂ)) n z := by
    obtain ⟨p, hp, he⟩ := latticeConvolutionPow_eq_ofReal_of_nonneg u hu n z
    rw [he, Complex.norm_real, Real.norm_of_nonneg hp]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow, hnorm]
  exact tsum_latticeConvolutionPow_mul_exp _ a h n

private theorem latticeConvolutionPow_add_of_summable (f : (d → ℤ) → ℂ)
    (hf : Summable fun x => ‖f x‖) (m n : ℕ) :
    latticeConvolutionPow f (m + n) =
      fun x => ∑' y, latticeConvolutionPow f m y * latticeConvolutionPow f n (x - y) := by
  have hm := latticeFourier_convolutionPow hf m
  have hn := latticeFourier_convolutionPow hf n
  have hsum := latticeFourier_convolution hm.1 hn.1
  apply eq_of_latticeFourier_ae_eq (latticeFourier_convolutionPow hf (m + n)).1 hsum.1
  filter_upwards with θ
  rw [(latticeFourier_convolutionPow hf (m + n)).2 θ, hsum.2.1 θ, hm.2 θ, hn.2 θ, pow_add]

private theorem tsum_boxStep_convolutionPow_coordinate_tail_le_exp {r t : ℝ}
    {d L : ℕ} (hL : 1 ≤ L) (i : Fin d) (n : ℕ) (ht : 0 ≤ t) :
    (∑' z, if r ≤ (z i : ℝ) then
      ‖latticeConvolutionPow (fun x => (boxStep d L x : ℂ)) n z‖ else 0) ≤
      Real.exp ((n : ℝ) * ((t * (L : ℝ)) ^ 2 / 2) - t * r) := by
  classical
  let u := boxStep d L
  let a : (Fin d → ℤ) →+ ℝ :=
    { toFun := fun z => t * (z i : ℝ)
      map_zero' := by simp
      map_add' := by intro x y; simp [Int.cast_add, mul_add] }
  let P := latticeConvolutionPow (fun z => (u z : ℂ)) n
  let B := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ))
  have hB (z : Fin d → ℤ) : z ∈ B ↔ ∀ j, |z j| ≤ (L : ℤ) := by
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hout (z : Fin d → ℤ) (hz : z ∉ B) : u z = 0 := by
    rw [show u z = boxStep d L z from rfl, boxStep_apply]
    exact ite_eq_right fun h => hz ((hB z).2 h.2)
  have hf (g : (Fin d → ℤ) → ℂ) :
      Summable fun z => ‖(u z : ℂ) * g z‖ :=
    summable_of_ne_finset_zero (s := B) (fun z hz => by simp [hout z hz])
  have hP : Summable fun z => ‖P z‖ := by
    have hu : Summable fun z => ‖(u z : ℂ)‖ := by simpa using hf (fun _ => 1)
    exact (latticeFourier_convolutionPow hu n).1
  have htilt : Summable fun z => ‖P z‖ * Real.exp (a z) := by
    convert (latticeFourier_convolutionPow (hf (fun z => Real.exp (a z))) n).1 using 1
    funext z
    rw [latticeConvolutionPow_mul_exp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have htail : Summable fun z => if r ≤ (z i : ℝ) then ‖P z‖ else 0 :=
    Summable.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
      (fun z => by split_ifs <;> first | rfl | positivity) hP
  change (∑' z, if r ≤ (z i : ℝ) then ‖P z‖ else 0) ≤ _
  calc
    _ ≤ ∑' z, (‖P z‖ * Real.exp (a z)) * Real.exp (-(t * r)) := by
      apply htail.tsum_le_tsum _ (htilt.mul_right _)
      intro z
      split_ifs with hz
      · rw [mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right (norm_nonneg _) ?_
        apply Real.one_le_exp_iff.mpr
        change 0 ≤ t * (z i : ℝ) + -(t * r)
        linarith [mul_le_mul_of_nonneg_left hz ht]
      · positivity
    _ = (∑' z, u z * Real.exp (a z)) ^ n * Real.exp (-(t * r)) := by
      rw [tsum_mul_right]
      exact congrArg (fun x : ℝ => x * Real.exp (-(t * r)))
        (tsum_norm_latticeConvolutionPow_mul_exp u (boxStep_nonneg d L) a (hf _) n)
    _ ≤ Real.exp ((n : ℝ) * ((t * (L : ℝ)) ^ 2 / 2) - t * r) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ n) (Real.exp_pos _).le
      · exact tsum_nonneg fun z => mul_nonneg (boxStep_nonneg d L z) (Real.exp_pos _).le
      · exact tsum_boxStep_mul_exp_coordinate_le hL i t

/-- The mass beyond a nonnegative coordinate threshold satisfies the Gaussian tail bound. -/
theorem tsum_boxStep_convolutionPow_coordinate_tail_le {r : ℝ} (hr : 0 ≤ r)
    {d L : ℕ} (hL : 1 ≤ L) (i : Fin d) {n : ℕ} (hn : 1 ≤ n) :
    (∑' z, if r ≤ (z i : ℝ) then
      ‖latticeConvolutionPow (fun x => (boxStep d L x : ℂ)) n z‖ else 0) ≤
      Real.exp (-r ^ 2 / (2 * (n : ℝ) * (L : ℝ) ^ 2)) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t := r / ((n : ℝ) * (L : ℝ) ^ 2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine (tsum_boxStep_convolutionPow_coordinate_tail_le_exp hL i n ht).trans_eq ?_
  congr 1
  dsimp [t]
  field_simp
  ring

private theorem norm_boxStep_convolutionPow_add_le_coordinate {d L : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (i : Fin d)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : Fin d → ℤ)
    {r A B : ℝ} (hr : 0 ≤ r) (hx : 2 * r ≤ (x i : ℝ))
    (hA : ∀ y, ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) m y‖ ≤ A)
    (hB : ∀ y, ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n y‖ ≤ B) :
    ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) (m + n) x‖ ≤
      B * Real.exp (-r ^ 2 / (2 * (m : ℝ) * (L : ℝ) ^ 2)) +
      A * Real.exp (-r ^ 2 / (2 * (n : ℝ) * (L : ℝ) ^ 2)) := by
  let f : (Fin d → ℤ) → ℂ := fun z => boxStep d L z
  let P := latticeConvolutionPow f m
  let Q := latticeConvolutionPow f n
  have hf : Summable fun z => ‖f z‖ := by
    have hs : Summable (boxStep d L) := by
      by_contra h
      have he := tsum_boxStep hd hL
      rw [tsum_eq_zero_of_not_summable h] at he
      exact zero_ne_one he
    simpa only [f, Complex.norm_real, Real.norm_eq_abs,
      fun z => abs_of_nonneg (boxStep_nonneg d L z)] using hs
  have hP := (latticeFourier_convolutionPow hf m).1
  have hQ := (latticeFourier_convolutionPow hf n).1
  have hA₀ := (norm_nonneg (P 0)).trans (hA 0)
  have hB₀ := (norm_nonneg (Q 0)).trans (hB 0)
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun y => x - y
      invFun := fun y => x - y
      left_inv := fun y => sub_sub_cancel x y
      right_inv := fun y => sub_sub_cancel x y }
  let p := fun y => if r ≤ (y i : ℝ) then ‖P y‖ else 0
  let q := fun y => if r ≤ (y i : ℝ) then ‖Q y‖ else 0
  have hp : Summable p := Summable.of_nonneg_of_le
    (fun y => by dsimp [p]; split_ifs <;> positivity)
    (fun y => by dsimp [p]; split_ifs <;> first | rfl | positivity) hP
  have hq : Summable q := Summable.of_nonneg_of_le
    (fun y => by dsimp [q]; split_ifs <;> positivity)
    (fun y => by dsimp [q]; split_ifs <;> first | rfl | positivity) hQ
  have hprod : Summable fun y => ‖P y * Q (x - y)‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hP.mul_right B)
    intro y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  rw [latticeConvolutionPow_add_of_summable f hf]
  refine (norm_tsum_le_tsum_norm hprod).trans ?_
  calc
    _ ≤ tsum (fun y => B * p y + A * q (e y)) := by
      apply hprod.tsum_le_tsum _ ((hp.mul_left B).add ((e.summable_iff.mpr hq).mul_left A))
      intro y
      rw [norm_mul]
      change ‖P y‖ * ‖Q (x - y)‖ ≤ B * p y + A * q (x - y)
      by_cases hy : r ≤ (y i : ℝ)
      · dsimp [p]
        rw [ite_eq_left hy]
        have hb : ‖P y‖ * ‖Q (x - y)‖ ≤ B * ‖P y‖ := by
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
        exact hb.trans (le_add_of_nonneg_right (by dsimp [q]; split_ifs <;> positivity))
      · have hy' : r ≤ ((x - y) i : ℝ) := by
          simp only [Pi.sub_apply, Int.cast_sub]
          linarith
        change r ≤ ((x i - y i : ℤ) : ℝ) at hy'
        dsimp [q]
        rw [ite_eq_left hy']
        have ha : ‖P y‖ * ‖Q (x - y)‖ ≤ A * ‖Q (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hA y) (norm_nonneg _)
        exact ha.trans (le_add_of_nonneg_left (by simp [p, hy]))
    _ = B * (∑' y, p y) + A * ∑' y, q y := by
      have hqe : Summable (fun y => q (e y)) := e.summable_iff.mpr hq
      rw [(hp.mul_left B).tsum_add (hqe.mul_left A), tsum_mul_left, tsum_mul_left, e.tsum_eq q]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (tsum_boxStep_convolutionPow_coordinate_tail_le hr hL i hm) hB₀)
      (mul_le_mul_of_nonneg_left (tsum_boxStep_convolutionPow_coordinate_tail_le hr hL i hn) hA₀)

private theorem latticeConvolutionPow_even (f : (d → ℤ) → ℂ) (hf : Function.Even f)
    (n : ℕ) : Function.Even (latticeConvolutionPow f n) := by
  classical
  induction n with
  | zero => intro x; simp [latticeConvolutionPow]
  | succ n ih =>
      intro x
      simp only [latticeConvolutionPow]
      rw [← (Equiv.neg (d → ℤ)).tsum_eq
        (fun y => latticeConvolutionPow f n y * f (-x - y))]
      apply tsum_congr
      intro y
      simp only [Equiv.neg_apply]
      rw [ih y]
      rw [show -x - -y = -(x - y) by abel, hf]

/-- Split a convolution into two times. If a coordinate is large at the endpoint,
 at least one factor contributes a large displacement in its direction. -/
theorem norm_boxStep_convolutionPow_add_le_abs_coordinate {d L : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (i : Fin d)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : Fin d → ℤ)
    {r A B : ℝ} (hr : 0 ≤ r) (hx : 2 * r ≤ |(x i : ℝ)|)
    (hA : ∀ y, ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) m y‖ ≤ A)
    (hB : ∀ y, ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n y‖ ≤ B) :
    ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) (m + n) x‖ ≤
      B * Real.exp (-r ^ 2 / (2 * (m : ℝ) * (L : ℝ) ^ 2)) +
      A * Real.exp (-r ^ 2 / (2 * (n : ℝ) * (L : ℝ) ^ 2)) := by
  by_cases h : 0 ≤ (x i : ℝ)
  · exact norm_boxStep_convolutionPow_add_le_coordinate hd hL i hm hn x hr
      (by simpa only [abs_of_nonneg h] using hx) hA hB
  · have he : Function.Even (fun z => (boxStep d L z : ℂ)) :=
      fun z => congrArg Complex.ofReal (boxStep_neg d L z)
    rw [← latticeConvolutionPow_even _ he (m + n) x]
    exact norm_boxStep_convolutionPow_add_le_coordinate hd hL i hm hn (-x) hr
      (by simpa only [Pi.neg_apply, Int.cast_neg, abs_of_neg (lt_of_not_ge h)] using hx) hA hB

end Concentration

private theorem sqrt_inv_pow_le_of_le_three_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≤ 3 * b) (d : ℕ) :
    (Real.sqrt b ^ d)⁻¹ ≤ 3 ^ d * (Real.sqrt a ^ d)⁻¹ := by
  have hs : Real.sqrt a ≤ 3 * Real.sqrt b := by
    calc
      _ ≤ Real.sqrt (3 * b) := Real.sqrt_le_sqrt h
      _ = Real.sqrt 3 * Real.sqrt b := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_left]) (Real.sqrt_nonneg _)
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs d
  rw [mul_pow] at hpow
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (Real.sqrt b ^ d)⁻¹ * (3 ^ d * Real.sqrt b ^ d) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by field_simp

private theorem exists_coordinate_sq_ge_average (d : ℕ) (hd : 1 ≤ d) (x : Fin d → ℤ) :
    ∃ i : Fin d, (∑ j, (x j : ℝ) ^ 2) ≤ (d : ℝ) * (x i : ℝ) ^ 2 := by
  have hi : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d => (x j : ℝ) ^ 2) hi
  refine ⟨i, ?_⟩
  calc
    _ ≤ ∑ _j : Fin d, (x i : ℝ) ^ 2 := Finset.sum_le_sum fun j hj => hi j hj
    _ = _ := by simp

/-- The off-diagonal Gaussian bound for the punctured box walk, with the squared Euclidean
distance written as a coordinate sum. The constants depend only on the dimension. -/
theorem norm_boxStep_convolutionPow_le_gaussian (d : ℕ) (hd : 1 ≤ d) :
    ∃ K > 0, ∀ (L n : ℕ), 1 ≤ L → 1 ≤ n → ∀ x : Fin d → ℤ,
      ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖ ≤
        K * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (n : ℝ) ^ d)⁻¹ *
          Real.exp (-(∑ i, (x i : ℝ) ^ 2) / (8 * (d : ℝ) * (n : ℝ) * (L : ℝ) ^ 2)) := by
  classical
  obtain ⟨C, hC, hloc⟩ := norm_boxStep_convolutionPow_le d hd
  let K : ℝ := 2 * C * 3 ^ d + Real.exp 1
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro L n hL hn x
  let D : ℝ := (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹
  let S : ℝ := ∑ i, (x i : ℝ) ^ 2
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change _ ≤ K * D * (Real.sqrt (n : ℝ) ^ d)⁻¹ *
    Real.exp (-S / (8 * (d : ℝ) * (n : ℝ) * (L : ℝ) ^ 2))
  by_cases h1 : n = 1
  · subst n
    have hpow : latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) 1 x =
        (boxStep d L x : ℂ) := by
      simp only [latticeConvolutionPow]
      rw [tsum_eq_single 0]
      · simp
      · intro y hy
        simp [hy]
    rw [hpow, Complex.norm_real, Real.norm_of_nonneg (boxStep_nonneg d L x)]
    simp only [Nat.cast_one, Real.sqrt_one, one_pow, inv_one, mul_one]
    rw [boxStep_apply]
    split_ifs with hs
    · have hS : S ≤ (d : ℝ) * (L : ℝ) ^ 2 := by
        calc
          S ≤ ∑ _i : Fin d, (L : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have h : |(x i : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hs.2 i
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg hL'.le] using h)
          _ = _ := by simp
      have he : -1 ≤ -S / (8 * (d : ℝ) * 1 * (L : ℝ) ^ 2) := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith only [hS, mul_nonneg hd'.le (sq_nonneg (L : ℝ))]
      change D ≤ K * D * _
      have hK : Real.exp 1 ≤ K := le_add_of_nonneg_left (by positivity)
      calc
        D = Real.exp 1 * D * Real.exp (-1) := by
          rw [mul_right_comm, ← Real.exp_add]
          norm_num
        _ ≤ _ := by gcongr; simpa only [mul_one] using he
    · positivity
  have hn' : 2 ≤ n := by omega
  let a := n / 2
  let b := n - a
  have hab : a + b = n := by dsimp [a, b]; omega
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [b, a]; omega
  have han : n ≤ 3 * a := by dsimp [a]; omega
  have hbn : n ≤ 3 * b := by dsimp [b, a]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let P : ℝ := C * D * (3 ^ d * (Real.sqrt (n : ℝ) ^ d)⁻¹)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hlocal (m : ℕ) (hm : 1 ≤ m) (hm' : n ≤ 3 * m) (y : Fin d → ℤ) :
      ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) m y‖ ≤ P := by
    refine (hloc L hL m hm y).trans ?_
    exact mul_le_mul_of_nonneg_left
      (sqrt_inv_pow_le_of_le_three_mul hnR (by exact_mod_cast (show 0 < m by omega))
        (by exact_mod_cast hm') d) (by positivity)
  obtain ⟨i, hi⟩ := exists_coordinate_sq_ge_average d hd x
  let r : ℝ := |(x i : ℝ)| / 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hx : 2 * r ≤ |(x i : ℝ)| := by dsimp [r]; linarith
  let E := -S / (8 * (d : ℝ) * (n : ℝ) * (L : ℝ) ^ 2)
  have hexp (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
      Real.exp (-r ^ 2 / (2 * (m : ℝ) * (L : ℝ) ^ 2)) ≤ Real.exp E := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hrSq : r ^ 2 = (x i : ℝ) ^ 2 / 4 := by dsimp [r]; rw [div_pow, sq_abs]; norm_num
    apply Real.exp_le_exp.mpr
    dsimp [E]
    rw [hrSq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hmul : S * (m : ℝ) ≤ (d : ℝ) * (x i : ℝ) ^ 2 * (n : ℝ) :=
      mul_le_mul hi hmnR hmR.le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hmul (sq_nonneg (L : ℝ))]
  have hsplit :=
    norm_boxStep_convolutionPow_add_le_abs_coordinate hd hL i ha hb x hr hx
      (hlocal a ha han) (hlocal b hb hbn)
  rw [hab] at hsplit
  calc
    _ ≤ P * Real.exp E + P * Real.exp E :=
      hsplit.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hexp a ha (by omega)) hP)
        (mul_le_mul_of_nonneg_left (hexp b hb (by omega)) hP))
    _ = (2 * C * 3 ^ d) * D * (Real.sqrt (n : ℝ) ^ d)⁻¹ * Real.exp E := by
      dsimp [P]
      ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right (Real.exp_pos _).le

section GreenSummation

open Set MeasureTheory Filter
open scoped Topology

private theorem shiftedPowerSum {p b : ℝ} (hp : 1 < p) (hb : 0 < b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + b) ^ (-p)) ∧
      (∑' n : ℕ, ((n : ℝ) + 1 + b) ^ (-p)) ≤ b ^ (1 - p) / (p - 1) := by
  let f (x : ℝ) := (x + b) ^ (-p)
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp hx])
      (add_le_add_left hxy b) (by linarith)
  have hint : IntegrableOn f (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)
  have hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t :=
    fun t ht ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + b) ^ (1 - p) / (1 - p)) (f x) x := by
    intro x hx
    have hpos : 0 < x + b := by linarith [mem_Ici.mp hx]
    convert (((hasDerivAt_id x).add_const b).rpow_const (p := 1 - p)
      (Or.inl hpos.ne')).div_const (1 - p) using 1
    · rfl
    · change (x + b) ^ (-p) = (1 * (1 - p)) * (x + b) ^ (1 - p - 1) / (1 - p)
      rw [one_mul, show 1 - p - 1 = -p by ring, mul_comm,
        mul_div_cancel_right₀ _ (by linarith : 1 - p ≠ 0)]
  have hlim : Tendsto (fun t : ℝ ↦ (t + b) ^ (1 - p) / (1 - p)) atTop (𝓝 0) := by
    rw [show 1 - p = -(p - 1) by ring]
    simpa using (((tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp
      (tendsto_atTop_add_const_right _ b tendsto_id)).div_const (-(p - 1)))
  have hi : (∫ x in Ioi (0 : ℝ), f x) = b ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim, zero_add, zero_sub,
      ← div_neg, neg_sub]
  constructor
  · have hs : Summable (fun n : ℕ ↦ f n) := hanti.summable_of_integrableOn_Ioi_zero hint hn
    have ht := hs.comp_injective (i := fun n : ℕ ↦ n + 1) (fun _ _ h ↦ Nat.add_right_cancel h)
    simpa [f, Function.comp_def, Nat.cast_add] using ht
  · simpa [f, Nat.cast_add, hi] using hanti.tsum_add_one_le_integral hint hn

private theorem gaussianSumTerm {p a x : ℝ} {k : ℕ} (hp : 0 ≤ p) (hk : p ≤ k)
    (ha : 0 ≤ a) (hx : 1 ≤ x) :
    x ^ (-p) * Real.exp (-a / x) ≤
      ((k.factorial : ℝ) * Real.exp 2) * (x + (1 + a)) ^ (-p) := by
  have hxpos : 0 < x := by linarith
  have hbpos : 0 < x + (1 + a) := by linarith
  have hratio : (x + (1 + a)) / x ≤ 2 + a / x := by
    apply (div_le_iff₀ hxpos).mpr
    rw [add_mul, div_mul_cancel₀ _ hxpos.ne']
    linarith
  have hexp : (2 + a / x) ^ p ≤ (k.factorial : ℝ) * Real.exp (2 + a / x) := by
    have hone : 1 ≤ 2 + a / x := by linarith [div_nonneg ha hxpos.le]
    calc
      _ ≤ (2 + a / x) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hone hk
      _ ≤ _ := by
        rw [Real.rpow_natCast]
        exact (mul_comm (Real.exp (2 + a / x)) _).le.trans'
          ((div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
            (Real.pow_div_factorial_le_exp (2 + a / x) (by linarith) k))
  have h := (Real.rpow_le_rpow (div_nonneg hbpos.le hxpos.le) hratio hp).trans hexp
  rw [Real.div_rpow hbpos.le hxpos.le, Real.exp_add] at h
  rw [Real.rpow_neg hxpos.le, Real.rpow_neg hbpos.le, neg_div, Real.exp_neg]
  have hxpow : 0 < x ^ p := Real.rpow_pos_of_pos hxpos _
  have hbpow : 0 < (x + (1 + a)) ^ p := Real.rpow_pos_of_pos hbpos _
  have he : 0 < Real.exp (a / x) := Real.exp_pos _
  rw [← mul_inv, ← one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos hxpow he) hbpow).mpr
  have hh := (div_le_iff₀ hxpow).mp h
  nlinarith only [hh]

private theorem gaussianSum {p a : ℝ} {k : ℕ} (hp : 1 < p) (hk : p ≤ k) (ha : 0 ≤ a) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p) * Real.exp (-a / ((n : ℝ) + 1))) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) ^ (-p) * Real.exp (-a / ((n : ℝ) + 1))) ≤
        ((k.factorial : ℝ) * Real.exp 2) * ((1 + a) ^ (1 - p) / (p - 1)) := by
  obtain ⟨hs, hsum⟩ := shiftedPowerSum hp (by linarith : 0 < 1 + a)
  let c : ℝ := (k.factorial : ℝ) * Real.exp 2
  have hpos : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ (-p) * Real.exp (-a / ((n : ℝ) + 1)) :=
    fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hle (n : ℕ) := gaussianSumTerm (by linarith : 0 ≤ p) hk ha (x := (n : ℝ) + 1) (by simp)
  have hmajor := hs.mul_left c
  have hg := Summable.of_nonneg_of_le hpos hle hmajor
  refine ⟨hg, (hg.tsum_le_tsum hle hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)


private theorem boxWalkNormSum (d : ℕ) (hd : 3 ≤ d) :
    ∃ K > 0, ∀ (L : ℕ), 1 ≤ L → ∀ x : Fin d → ℤ,
      let f := fun n : ℕ ↦ ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) (n + 1) x‖
      let a := (∑ i, (x i : ℝ) ^ 2) / (8 * (d : ℝ) * (L : ℝ) ^ 2)
      Summable f ∧
        (∑' n, f n) ≤ K * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ *
          (1 + a) ^ (1 - (d : ℝ) / 2) := by
  obtain ⟨C, hC, hbound⟩ := norm_boxStep_convolutionPow_le_gaussian d (by omega)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / 2
  have hp : 1 < p := by dsimp [p]; linarith
  let c : ℝ := (d.factorial : ℝ) * Real.exp 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C * (c / (p - 1)), by positivity, ?_⟩
  intro L hL x
  dsimp only
  let a : ℝ := (∑ i, (x i : ℝ) ^ 2) / (8 * (d : ℝ) * (L : ℝ) ^ 2)
  let D : ℝ := (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨hs, hsum⟩ := gaussianSum hp (by dsimp [p]; linarith : p ≤ d) ha
  have hle (n : ℕ) :
      ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) (n + 1) x‖ ≤
        (C * D) * (((n : ℝ) + 1) ^ (-p) * Real.exp (-a / ((n : ℝ) + 1))) := by
    have h := hbound L (n + 1) hL (by omega) x
    have he : -(∑ i, (x i : ℝ) ^ 2) / (8 * (d : ℝ) * ((n : ℝ) + 1) * (L : ℝ) ^ 2) =
        -a / ((n : ℝ) + 1) := by
      dsimp [a]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      field_simp
    rw [Nat.cast_add, Nat.cast_one, he, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (by positivity), show (1 / 2 : ℝ) * d = p by dsimp [p]; ring,
      ← Real.rpow_neg (by positivity), mul_assoc] at h
    exact h
  have hm := hs.mul_left (C * D)
  have hf := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hm
  refine ⟨hf, (hf.tsum_le_tsum hle hm).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hsum (by dsimp [D]; positivity)).trans_eq ?_
  change C * D * (c * ((1 + a) ^ (1 - p) / (p - 1))) =
    C * (c / (p - 1)) * D * (1 + a) ^ (1 - p)
  ring

private theorem boxWalkDecay (d : ℕ) (hd : 3 ≤ d) :
    ∃ K > 0, ∀ (L : ℕ), 1 ≤ L → ∀ x : Fin d → ℤ,
      let f := fun n : ℕ ↦ ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) (n + 1) x‖
      Summable f ∧ (∑' n, f n) ≤
        K * (L : ℝ) ^ (-2 : ℝ) *
          (max (Real.sqrt (∑ i, (x i : ℝ) ^ 2)) (L : ℝ)) ^ (2 - (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := boxWalkNormSum d hd
  let A : ℝ := 8 * d
  let q : ℝ := 1 - (d : ℝ) / 2
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hq : q ≤ 0 := by dsimp [q]; linarith
  refine ⟨C / A ^ q, by positivity, ?_⟩
  intro L hL x
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let S : ℝ := ∑ i, (x i : ℝ) ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let r : ℝ := max (Real.sqrt S) (L : ℝ)
  have hr : 0 < r := hL'.trans_le (le_max_right _ _)
  let a : ℝ := S / (8 * (d : ℝ) * (L : ℝ) ^ 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hscale : A * (L : ℝ) ^ 2 * (1 + a) = A * (L : ℝ) ^ 2 + S := by
    have hdenom : A * (L : ℝ) ^ 2 ≠ 0 := by positivity
    change A * (L : ℝ) ^ 2 * (1 + S / (A * (L : ℝ) ^ 2)) = _
    rw [mul_add, mul_one, mul_div_cancel₀ _ hdenom]
  have hsq : r ^ 2 ≤ A * (L : ℝ) ^ 2 * (1 + a) := by
    rw [hscale]
    rcases le_total (Real.sqrt S) (L : ℝ) with h | h
    · dsimp [r]
      rw [max_eq_right h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg (L : ℝ)), hS]
    · dsimp [r]
      rw [max_eq_left h, Real.sq_sqrt hS]
      have hn : 0 ≤ A * (L : ℝ) ^ 2 := by positivity
      linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < r ^ 2 by positivity) hsq hq
  rw [Real.mul_rpow (by positivity : 0 ≤ A * (L : ℝ) ^ 2) (by linarith : 0 ≤ 1 + a),
    Real.mul_rpow (by positivity : 0 ≤ A) (sq_nonneg _),
    ← Real.rpow_natCast_mul hL'.le, ← Real.rpow_natCast_mul hr.le] at hpow
  norm_num at hpow
  have hD : (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ ≤ (L : ℝ) ^ (-(d : ℝ)) := by
    have hlt : L ^ d < (2 * L + 1) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [Real.rpow_neg hL'.le, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (by exact_mod_cast (show L ^ d ≤ (2 * L + 1) ^ d - 1 by omega))
  obtain ⟨hs, hsum⟩ := hbound L hL x
  refine ⟨hs, hsum.trans ?_⟩
  change C * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ * (1 + a) ^ q ≤
    C / A ^ q * (L : ℝ) ^ (-2 : ℝ) * r ^ (2 - (d : ℝ))
  calc
    _ ≤ C * (L : ℝ) ^ (-(d : ℝ)) * (1 + a) ^ q := by gcongr
    _ = C / A ^ q * (L : ℝ) ^ (-2 : ℝ) *
        (A ^ q * (L : ℝ) ^ (2 * q) * (1 + a) ^ q) := by
      rw [show -(d : ℝ) = -2 + 2 * q by dsimp [q]; ring, Real.rpow_add hL']
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show 2 - (d : ℝ) = 2 * q by dsimp [q]; ring]
      exact hpow

open Classical in
/-- The Green series with killing parameter `μ ∈ [0,1]` is summable in dimension at least three.
The coefficients are nonnegative real numbers by positivity of the step weights, so their
complex norms are their real values. The zero-step contribution is written separately. -/
theorem boxStep_weighted_green_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ K > 0, ∀ (L : ℕ), 1 ≤ L → ∀ (μ : ℝ), 0 ≤ μ → μ ≤ 1 → ∀ x : Fin d → ℤ,
      let f := fun n : ℕ ↦ μ ^ n * ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖
      Summable f ∧ (∑' n, f n) ≤ (if x = 0 then 1 else 0) +
        K * (L : ℝ) ^ (-2 : ℝ) *
          (max (Real.sqrt (∑ i, (x i : ℝ) ^ 2)) (L : ℝ)) ^ (2 - (d : ℝ)) := by
  obtain ⟨K, hK, hbound⟩ := boxWalkDecay d hd
  refine ⟨K, hK, ?_⟩
  intro L hL μ hμ hμ₁ x
  let p := fun n : ℕ ↦ ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖
  obtain ⟨hp', htail⟩ := hbound L hL x
  have hp : Summable p := (summable_nat_add_iff 1).mp hp'
  have h0 : p 0 = (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0 <;> simp [p, latticeConvolutionPow, hx]
  have hcompare (n : ℕ) : μ ^ n * p n ≤ p n := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show μ ^ n ≤ 1 from pow_le_one₀ hμ hμ₁)
        (show 0 ≤ p n from norm_nonneg _)
  have hf := Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hμ _) (norm_nonneg _))
    hcompare hp
  refine ⟨hf, (hf.tsum_le_tsum hcompare hp).trans ?_⟩
  rw [← hp.sum_add_tsum_nat_add 1, Finset.sum_range_one, h0]
  exact add_le_add_right htail _

open Classical in
/-- The unrestricted Green series is finite and has the spatial decay of the killed bound
at parameter one. -/
theorem boxStep_green_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ K > 0, ∀ (L : ℕ), 1 ≤ L → ∀ x : Fin d → ℤ,
      let f := fun n : ℕ ↦ ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖
      Summable f ∧ (∑' n, f n) ≤ (if x = 0 then 1 else 0) +
        K * (L : ℝ) ^ (-2 : ℝ) *
          (max (Real.sqrt (∑ i, (x i : ℝ) ^ 2)) (L : ℝ)) ^ (2 - (d : ℝ)) := by
  obtain ⟨K, hK, hbound⟩ := boxStep_weighted_green_le d hd
  exact ⟨K, hK, fun L hL x ↦ by simpa using hbound L hL 1 zero_le_one le_rfl x⟩

open PercLib.Models.LongRange

private theorem norm_intPi_le_sqrt_sq {d : ℕ} (z : Fin d → ℤ) :
    ‖z‖ ≤ Real.sqrt (∑ i, (z i : ℝ) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
  rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i ↦ (z i : ℝ) ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i))

private theorem shellWeight_le {d n L : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) :
    (Nat.card {z : Fin d → ℤ // ‖z‖ = n} : ℝ) *
        (max (n : ℝ) (L : ℝ)) ^ (2 - (d : ℝ)) ≤
      (2 * (d : ℝ) * 3 ^ (d - 1)) * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hcard : (Nat.card {z : Fin d → ℤ // ‖z‖ = n} : ℝ) ≤
      2 * (d : ℝ) * 3 ^ (d - 1) * (n : ℝ) ^ (d - 1) := by
    exact_mod_cast (card_norm_eq_le_le (d := d) (by omega) hn).2
  calc
    _ ≤ (2 * (d : ℝ) * 3 ^ (d - 1) * (n : ℝ) ^ (d - 1)) *
        (n : ℝ) ^ (2 - (d : ℝ)) := by
      exact mul_le_mul hcard
        (Real.rpow_le_rpow_of_nonpos hn' (le_max_left _ _) (by linarith : 2 - (d : ℝ) ≤ 0))
        (Real.rpow_nonneg (hn'.le.trans (le_max_left _ _)) _) (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) (d - 1), ← Real.rpow_add hn',
        Nat.cast_sub (by omega), Nat.cast_one,
        show (d : ℝ) - 1 + (2 - (d : ℝ)) = 1 by ring, Real.rpow_one]

private theorem radialBoxSum {d : ℕ} (hd : 3 ≤ d) {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) :
    (∑ z ∈ Finset.Icc (fun _ : Fin d => -(N : ℤ)) (fun _ => (N : ℤ)),
      (max ‖z‖ (L : ℝ)) ^ (2 - (d : ℝ))) ≤
      (1 + 4 * (d : ℝ) * 3 ^ (d - 1)) * (N : ℝ) ^ 2 := by
  classical
  let B := Finset.Icc (fun _ : Fin d => -(N : ℤ)) (fun _ => (N : ℤ))
  let shell (n : ℕ) := B.filter (fun z ↦ ⌊‖z‖⌋₊ = n)
  let w (n : ℕ) := (max (n : ℝ) (L : ℝ)) ^ (2 - (d : ℝ))
  let M : ℝ := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hmap (z : Fin d → ℤ) (hz : z ∈ B) : ⌊‖z‖⌋₊ ∈ Finset.range (N + 1) := by
    apply Finset.mem_range.mpr
    have h := Nat.floor_le_floor ((mem_Icc_iff_norm_le z N).mp hz)
    exact Nat.lt_succ_of_le (by simpa using h)
  have hcard (n : ℕ) : (shell n).card ≤ Nat.card {z : Fin d → ℤ // ‖z‖ = n} := by
    let f : (shell n) → {z : Fin d → ℤ // ‖z‖ = n} :=
      fun z ↦ ⟨z.val, (floor_norm_eq_iff z.val n).mp (by
        have hz := z.property
        change z.val ∈ B.filter (fun x ↦ ⌊‖x‖⌋₊ = n) at hz
        exact (Finset.mem_filter.mp hz).2)⟩
    rw [← Nat.card_eq_finsetCard]
    have hfinite : Set.Finite {z : Fin d → ℤ | ‖z‖ = n} :=
      (finite_norm_le (d := d) n).subset (fun z hz ↦ le_of_eq hz)
    have : Finite {z : Fin d → ℤ // ‖z‖ = n} := hfinite.to_subtype
    apply Nat.card_le_card_of_injective f
    intro x y h
    apply Subtype.ext
    exact congrArg (fun a : {z : Fin d → ℤ // ‖z‖ = n} ↦ a.val) h
  have hz : ((shell 0).card : ℝ) * w 0 ≤ 1 := by
    have hzcard : (shell 0).card ≤ 1 := by
      have hsub : shell 0 ⊆ {0} := by
        intro z hz
        exact Finset.mem_singleton.mpr
          ((floor_norm_eq_zero_iff z).mp (Finset.mem_filter.mp hz).2)
      simpa using Finset.card_le_card hsub
    have hw : w 0 ≤ 1 := by
      dsimp [w]
      rw [Nat.cast_zero, max_eq_right (by linarith : (0 : ℝ) ≤ L), ← Real.one_rpow (2 - (d : ℝ))]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_one hL' (by linarith)
    exact (mul_le_mul (by exact_mod_cast hzcard) hw (by dsimp [w]; positivity) zero_le_one).trans_eq
      (one_mul 1)
  have hshell (n : ℕ) (hn : n ∈ Finset.range N) :
      ((shell (n + 1)).card : ℝ) * w (n + 1) ≤ M * N := by
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_range.mp hn)
    calc
      _ ≤ (Nat.card {z : Fin d → ℤ // ‖z‖ = (n + 1 : ℕ)} : ℝ) * w (n + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard (n + 1)) (by dsimp [w]; positivity)
      _ ≤ M * (n + 1 : ℕ) := shellWeight_le hd (by omega)
      _ ≤ M * N := mul_le_mul_of_nonneg_left (by simpa using hnN) (by dsimp [M]; positivity)
  change (∑ z ∈ B, _) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfiber (n : ℕ) :
      (∑ z ∈ shell n, (max ‖z‖ (L : ℝ)) ^ (2 - (d : ℝ))) = ((shell n).card : ℝ) * w n := by
    rw [Finset.sum_congr rfl (fun z hz ↦ ?_), Finset.sum_const, nsmul_eq_mul]
    rw [(floor_norm_eq_iff z n).mp (Finset.mem_filter.mp hz).2]
  change (∑ n ∈ Finset.range (N + 1), ∑ z ∈ shell n, _) ≤ _
  simp_rw [hfiber]
  rw [Finset.sum_range_succ']
  calc
    _ ≤ (∑ n ∈ Finset.range N, M * (N : ℝ)) + 1 :=
      add_le_add (Finset.sum_le_sum hshell) hz
    _ = (N : ℝ) * (M * N) + 1 := by simp
    _ ≤ _ := by
      dsimp [M]
      have hM : 0 ≤ 2 * (d : ℝ) * 3 ^ (d - 1) := by positivity
      nlinarith only [mul_nonneg hM (sq_nonneg (N : ℝ)), sq_nonneg ((N : ℝ) - 1), hN']


/-- The Green mass of any finite subset of the Euclidean ball of radius `R ≥ L` is at most
a dimension-dependent constant times `L⁻² R²`. The estimate includes the origin. -/
theorem boxStep_green_sum_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ K > 0, ∀ (L : ℕ), 1 ≤ L → ∀ R : ℝ, (L : ℝ) ≤ R →
      ∀ s : Finset (Fin d → ℤ), (∀ x ∈ s, Real.sqrt (∑ i, (x i : ℝ) ^ 2) ≤ R) →
        (∑ x ∈ s, ∑' n, ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖) ≤
          K * (L : ℝ) ^ (-2 : ℝ) * R ^ 2 := by
  classical
  obtain ⟨C, hC, hGreen⟩ := boxStep_green_le d hd
  let M : ℝ := 1 + 4 * (d : ℝ) * 3 ^ (d - 1)
  refine ⟨1 + C * M, by dsimp [M]; positivity, ?_⟩
  intro L hL R hR s hs
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR' : 0 ≤ R := by linarith
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let N := ⌊R⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hL'.trans hR)
  have hNR : (N : ℝ) ≤ R := Nat.floor_le hR'
  let B := Finset.Icc (fun _ : Fin d => -(N : ℤ)) (fun _ => (N : ℤ))
  have hsub : s ⊆ B := by
    intro x hx
    apply (mem_Icc_iff_norm_le x N).mpr
    rw [← natCast_floor_norm x, Nat.cast_le]
    exact Nat.le_floor ((natCast_floor_norm x).le.trans ((norm_intPi_le_sqrt_sq x).trans (hs x hx)))
  have h1 : (∑ x ∈ s, if x = 0 then (1 : ℝ) else 0) ≤ 1 := by
    simp only [Finset.sum_ite_eq']
    split <;> norm_num
  have hw (x : Fin d → ℤ) :
      (max (Real.sqrt (∑ i, (x i : ℝ) ^ 2)) (L : ℝ)) ^ (2 - (d : ℝ)) ≤
        (max ‖x‖ (L : ℝ)) ^ (2 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le (by linarith : 0 < (L : ℝ)) (le_max_right _ _))
      (max_le_max_right _ (norm_intPi_le_sqrt_sq x)) (by linarith)
  have hLpos : (0 : ℝ) < L := by linarith
  have horigin : 1 ≤ (L : ℝ) ^ (-2 : ℝ) * R ^ 2 := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_two, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hLpos.le hR _
  calc
    _ ≤ ∑ x ∈ s, ((if x = 0 then 1 else 0) +
        C * (L : ℝ) ^ (-2 : ℝ) * (max ‖x‖ (L : ℝ)) ^ (2 - (d : ℝ))) := by
      refine Finset.sum_le_sum fun x _ ↦ (hGreen L hL x).2.trans ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw x) (by positivity))
    _ ≤ 1 + C * (L : ℝ) ^ (-2 : ℝ) * (M * (N : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add h1 (mul_le_mul_of_nonneg_left (?_) (by positivity))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
        (radialBoxSum hd hL hN)
    _ ≤ (1 + C * M) * (L : ℝ) ^ (-2 : ℝ) * R ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ)) hNR 2
      calc
        _ ≤ (L : ℝ) ^ (-2 : ℝ) * R ^ 2 + C * (L : ℝ) ^ (-2 : ℝ) * (M * R ^ 2) :=
          add_le_add horigin (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq
            (by dsimp [M]; positivity)) (by positivity))
        _ = _ := by ring

/-- The integer points in a Euclidean ball, enumerated by filtering the enclosing coordinate
box. -/
noncomputable def boxWalkEuclideanBall (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) := by
  classical
  let N := ⌊R⌋₊
  exact (Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).filter
    (fun x ↦ Real.sqrt (∑ i, (x i : ℝ) ^ 2) ≤ R)

@[simp] theorem mem_boxWalkEuclideanBall {d : ℕ} {R : ℝ} {x : Fin d → ℤ} :
    x ∈ boxWalkEuclideanBall d R ↔ Real.sqrt (∑ i, (x i : ℝ) ^ 2) ≤ R := by
  classical
  rw [boxWalkEuclideanBall, Finset.mem_filter]
  refine ⟨And.right, fun hx ↦ ⟨?_, hx⟩⟩
  apply (mem_Icc_iff_norm_le x ⌊R⌋₊).mpr
  rw [← natCast_floor_norm x, Nat.cast_le]
  exact Nat.le_floor ((natCast_floor_norm x).le.trans ((norm_intPi_le_sqrt_sq x).trans hx))

/-- The total Green mass in the Euclidean ball of radius `R ≥ L`, including the origin. -/
theorem boxStep_green_ball_sum_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ K > 0, ∀ (L : ℕ), 1 ≤ L → ∀ R : ℝ, (L : ℝ) ≤ R →
      (∑ x ∈ boxWalkEuclideanBall d R,
        ∑' n, ‖latticeConvolutionPow (fun z => (boxStep d L z : ℂ)) n x‖) ≤
          K * (L : ℝ) ^ (-2 : ℝ) * R ^ 2 := by
  obtain ⟨K, hK, hsum⟩ := boxStep_green_sum_le d hd
  exact ⟨K, hK, fun L hL R hR ↦ hsum L hL R hR _ fun _ hx ↦ mem_boxWalkEuclideanBall.mp hx⟩

end GreenSummation

end PercLib.Analysis
