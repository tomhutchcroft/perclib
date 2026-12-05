/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.RootVisitTails
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Polynomial tails for return probabilities and occupation

## Main results

* `measureReal_lt_finset_sum_le_of_polynomial_tail` bounds finite sums with arbitrary dependence.
* `measureReal_lt_visitCount_le_exp` bounds the fixed-chain occupation tail.
* `integral_measureReal_lt_visitCount_le_of_polynomial_tail` transfers the tail to
  the averaged root occupation.
* `lintegral_polynomial_tail_majorant` computes the integrated polynomial envelope
  above a positive threshold.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PercLib.Probability

/-- The integrated polynomial envelope above a positive cutoff. -/
theorem lintegral_polynomial_tail_majorant {α b c : ℝ} (hα : 1 < α)
    (hb : 0 ≤ b) (hc : 0 < c) :
    (∫⁻ s in Ioi c, ENNReal.ofReal ((b / s) ^ α)) =
      ENNReal.ofReal (b ^ α * c ^ (1 - α) / (α - 1)) := by
  have hα' : -α < -1 := by linarith
  have hpow : IntegrableOn (fun s : ℝ => s ^ (-α)) (Ioi c) :=
    integrableOn_Ioi_rpow_of_lt hα' hc
  have hmul : IntegrableOn (fun s : ℝ => b ^ α * s ^ (-α)) (Ioi c) :=
    hpow.const_mul _
  have hpos : ∀ᵐ s ∂volume.restrict (Ioi c), 0 < s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hc.trans hs
  calc
    _ = ∫⁻ s in Ioi c, ENNReal.ofReal (b ^ α * s ^ (-α)) := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with s hs
      rw [Real.div_rpow hb hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
    _ = ENNReal.ofReal (∫ s in Ioi c, b ^ α * s ^ (-α)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hmul]
      filter_upwards [hpos] with s hs
      exact mul_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg hs.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hα' hc]
      congr 1
      rw [show -α + 1 = -(α - 1) by ring, div_neg, neg_div, neg_neg]
      rw [show -(α - 1) = 1 - α by ring]
      ring

private theorem lintegral_restrict_le_cutoff_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) {α b c : ℝ} (hα : 1 < α) (hb : 0 ≤ b) (hc : 0 < c)
    (htail : ∀ s > 0, μ.real {ω | s < X ω} ≤ (b / s) ^ α)
    (E : Set Ω) :
    (∫⁻ ω in E, ENNReal.ofReal (X ω) ∂μ) ≤
      ENNReal.ofReal (c * μ.real E + b ^ α * c ^ (1 - α) / (α - 1)) := by
  rw [lintegral_eq_lintegral_meas_lt (μ.restrict E) (Eventually.of_forall hX₀)
    hX.aemeasurable, ← Ioc_union_Ioi_eq_Ioi hc.le,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hfirst : (∫⁻ s in Ioc 0 c, (μ.restrict E) {ω | s < X ω}) ≤
      ENNReal.ofReal (c * μ.real E) := by
    calc
      _ ≤ ∫⁻ _ in Ioc 0 c, μ E := lintegral_mono fun s =>
        (Measure.restrict_apply (measurableSet_lt measurable_const hX)).le.trans
          (measure_mono inter_subset_right)
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_mul hc.le, ofReal_measureReal, mul_comm]
  have hsecond : (∫⁻ s in Ioi c, (μ.restrict E) {ω | s < X ω}) ≤
      ENNReal.ofReal (b ^ α * c ^ (1 - α) / (α - 1)) := by
    rw [← lintegral_polynomial_tail_majorant hα hb hc]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    refine (Measure.restrict_apply (measurableSet_lt measurable_const hX)).le.trans
      ((measure_mono inter_subset_left).trans ?_)
    rw [← ofReal_measureReal (μ := μ) (s := {ω | s < X ω})]
    exact ENNReal.ofReal_le_ofReal (htail s (hc.trans hs))
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hfirst hsecond

private theorem lintegral_restrict_le_of_polynomial_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ ω, 0 ≤ X ω) {α b : ℝ} (hα : 1 < α) (hb : 0 ≤ b)
    (htail : ∀ s > 0, μ.real {ω | s < X ω} ≤ (b / s) ^ α)
    (E : Set Ω) :
    (∫⁻ ω in E, ENNReal.ofReal (X ω) ∂μ) ≤
      ENNReal.ofReal (α / (α - 1) * b * (μ.real E) ^ (1 - 1 / α)) := by
  by_cases hbz : b = 0
  · rw [lintegral_eq_lintegral_meas_lt (μ.restrict E) (Eventually.of_forall hX₀) hX.aemeasurable]
    have hz : (∫⁻ s in Ioi (0 : ℝ), (μ.restrict E) {ω | s < X ω}) = 0 := by
      rw [← lintegral_zero (μ := volume.restrict (Ioi (0 : ℝ)))]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have h := htail s hs
      rw [hbz, zero_div, Real.zero_rpow (by linarith : α ≠ 0)] at h
      have hm : μ {ω | s < X ω} = 0 :=
        (measureReal_eq_zero_iff).mp (le_antisymm h measureReal_nonneg)
      exact le_antisymm (Measure.restrict_le_self _ |>.trans_eq hm) bot_le
    rw [hz]
    exact bot_le
  · let δ := μ.real E
    by_cases hd : δ = 0
    · rw [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff).mp hd), lintegral_zero_measure]
      exact bot_le
    · have hdpos : 0 < δ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hd)
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbz)
      have hα0 : α ≠ 0 := by linarith
      let c := b * δ ^ (-1 / α)
      have hc : 0 < c := mul_pos hbpos (Real.rpow_pos_of_pos hdpos _)
      have hcalc : c * δ + b ^ α * c ^ (1 - α) / (α - 1) =
          α / (α - 1) * b * δ ^ (1 - 1 / α) := by
        have hfirst : c * δ = b * δ ^ (1 - 1 / α) := by
          dsimp [c]
          rw [mul_assoc]
          congr 1
          calc
            δ ^ (-1 / α) * δ = δ ^ (-1 / α) * δ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = δ ^ (1 - 1 / α) := by rw [← Real.rpow_add hdpos]; congr 1; ring
        have hsecond : b ^ α * c ^ (1 - α) = b * δ ^ (1 - 1 / α) := by
          dsimp [c]
          rw [Real.mul_rpow hb (Real.rpow_nonneg hdpos.le _),
            ← Real.rpow_mul hdpos.le, ← mul_assoc, ← Real.rpow_add hbpos]
          rw [show α + (1 - α) = 1 by ring, Real.rpow_one]
          congr 2
          field_simp
          ring
        rw [hfirst, hsecond]
        field_simp
        ring
      exact (lintegral_restrict_le_cutoff_add μ hX hX₀ hα hb hc htail E).trans_eq
        (congrArg ENNReal.ofReal hcalc)

/-- Finite sums preserve a polynomial tail with the weak-tail scale multiplied by
`α / (α - 1)`, with no independence requirement. -/
theorem measureReal_lt_finset_sum_le_of_polynomial_tail {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι)
    (X : ι → Ω → ℝ) (b : ι → ℝ) {α : ℝ} (hα : 1 < α)
    (hX : ∀ i ∈ I, Measurable (X i)) (hX₀ : ∀ i ∈ I, ∀ ω, 0 ≤ X i ω)
    (hb : ∀ i ∈ I, 0 ≤ b i)
    (htail : ∀ i ∈ I, ∀ s > 0, μ.real {ω | s < X i ω} ≤ min 1 ((b i / s) ^ α))
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < ∑ i ∈ I, X i ω} ≤ min 1
      ((α / (α - 1) * (∑ i ∈ I, b i) / t) ^ α) := by
  let E : Set Ω := {ω | t < ∑ i ∈ I, X i ω}
  let δ := μ.real E
  let B := ∑ i ∈ I, b i
  let K := α / (α - 1)
  have hδ : 0 ≤ δ := measureReal_nonneg
  have hKB : 0 ≤ K * B := mul_nonneg (by dsimp [K]; positivity) (Finset.sum_nonneg hb)
  change δ ≤ min 1 ((K * B / t) ^ α)
  refine le_min ?_ ?_
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := E))
  by_cases hd : δ = 0
  · rw [hd]
    positivity
  have hdpos := lt_of_le_of_ne hδ (Ne.symm hd)
  have hlo : ENNReal.ofReal (t * δ) ≤ ∫⁻ ω in E, ENNReal.ofReal (∑ i ∈ I, X i ω) ∂μ := by
    rw [ENNReal.ofReal_mul ht.le, ofReal_measureReal, ← Measure.restrict_apply_univ,
      ← lintegral_const]
    apply lintegral_mono_ae
    have hE : MeasurableSet E := measurableSet_lt measurable_const (Finset.measurable_sum _ hX)
    filter_upwards [ae_restrict_mem hE] with ω hω
    exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
  have hhi : (∫⁻ ω in E, ENNReal.ofReal (∑ i ∈ I, X i ω) ∂μ) ≤
      ENNReal.ofReal (K * B * δ ^ (1 - 1 / α)) := by
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hX₀ i hi _)]
    rw [lintegral_finsetSum _ (fun i hi => (hX i hi).ennreal_ofReal)]
    have heq : K * B * δ ^ (1 - 1 / α) =
        ∑ i ∈ I, K * b i * δ ^ (1 - 1 / α) := by
      dsimp [B]
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [heq, ENNReal.ofReal_sum_of_nonneg (fun i hi =>
      mul_nonneg (mul_nonneg (by dsimp [K]; positivity) (hb i hi)) (Real.rpow_nonneg hδ _))]
    exact Finset.sum_le_sum fun i hi =>
      lintegral_restrict_le_of_polynomial_tail μ (hX i hi) (hX₀ i hi) hα (hb i hi)
        (fun s hs => (htail i hi s hs).trans (min_le_right _ _)) E
  have hreal : t * δ ≤ K * B * δ ^ (1 - 1 / α) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKB (Real.rpow_nonneg hδ _))).mp
      (hlo.trans hhi)
  have hdecomp : δ ^ (1 / α) * δ ^ (1 - 1 / α) = δ := by
    rw [← Real.rpow_add hdpos, show 1 / α + (1 - 1 / α) = 1 by ring, Real.rpow_one]
  have hroot : δ ^ (1 / α) ≤ K * B / t := by
    rw [le_div_iff₀ ht]
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hdpos (1 - 1 / α))
    simpa only [mul_right_comm _ t _, hdecomp, mul_comm δ t] using hreal
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hδ _) hroot (by linarith : 0 ≤ α)
  rw [← Real.rpow_mul hδ, one_div_mul_cancel (by linarith : α ≠ 0), Real.rpow_one] at hpow
  exact hpow

/-- The fixed-chain occupation tail on the scale of its mean return count. -/
theorem measureReal_lt_visitCount_le_exp {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S] [DecidableEq S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : ProbabilityTheory.Kernel S S)
    (Z : ℕ → Ω → S) (o : S) (hm : ∀ k, Measurable (Z k))
    (hZ : ∀ (n : ℕ) (x : Fin (n + 1) → S), μ {ω | ∀ i : Fin (n + 1), Z i ω = x i} =
      (if x 0 = o then 1 else 0) * ∏ i : Fin n, P (x i.castSucc) {x i.succ})
    (n : ℕ) (t : ℝ) :
    μ.real {ω | t < ((∑ k ∈ Finset.range (n + 1), if Z k ω = o then 1 else 0 : ℕ) : ℝ)}
      ≤ 2 * Real.exp (-t / (2 * ∑ k ∈ Finset.range (n + 1), μ.real {ω | Z k ω = o})) := by
  let U := ∑ k ∈ Finset.range (n + 1), μ.real {ω | Z k ω = o}
  let L (ω : Ω) : ℝ := ((∑ k ∈ Finset.range (n + 1), if Z k ω = o then 1 else 0 : ℕ) : ℝ)
  have hU : 0 < U := zero_lt_one.trans_le (one_le_sum_measureReal hZ n)
  have hL : Measurable L :=
    (measurable_of_countable (fun c : ℕ => (c : ℝ))).comp
      (measurable_count (o := o) hm (fun i => i) (n + 1))
  let H (ω : Ω) := Real.exp ((1 / 2 : ℝ) * (L ω / U))
  let c := Real.exp ((1 / 2 : ℝ) * (t / U))
  have hc : 0 < c := Real.exp_pos _
  have hH : Measurable H := Real.measurable_exp.comp ((hL.div_const U).const_mul _)
  have hsub : {ω | t < L ω} ⊆ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (H ω)} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hω.le hU.le) (by norm_num))
  have hmoment : (∫⁻ ω, ENNReal.ofReal (H ω) ∂μ) ≤ ENNReal.ofReal 2 := by
    convert lintegral_exp_visitCount_le hm hZ n (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      using 1
    norm_num
  have hbound := (mul_le_mul' (le_refl (ENNReal.ofReal c)) (measure_mono hsub)).trans
    ((mul_meas_ge_le_lintegral hH.ennreal_ofReal (ENNReal.ofReal c)).trans hmoment)
  rw [← ofReal_measureReal (μ := μ) (s := {ω | t < L ω}), ← ENNReal.ofReal_mul hc.le] at hbound
  have hreal : c * μ.real {ω | t < L ω} ≤ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2)).mp hbound
  change μ.real {ω | t < L ω} ≤ 2 * Real.exp (-t / (2 * U))
  calc
    _ ≤ 2 / c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hreal)
    _ = _ := by
      rw [div_eq_mul_inv]
      dsimp [c]
      rw [← Real.exp_neg]
      congr 2
      ring

/-- A polynomial upper tail gives a Gamma bound for the reciprocal exponential moment. -/
theorem lintegral_exp_neg_div_le_gamma {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : Measurable U)
    (hUpos : ∀ᵐ ω ∂μ, 0 < U ω) {a α C : ℝ} (ha : 0 < a) (hα : 0 < α) (hC : 0 ≤ C)
    (htail : ∀ t > 0, μ.real {ω | t < U ω} ≤ (C / t) ^ α) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(a / U ω))) ∂μ) ≤
      ENNReal.ofReal (Real.Gamma (α + 1) * (C / a) ^ α) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F (ω : Ω) (s : ℝ) :=
    {z | a / U ω < z}.indicator (fun z => ENNReal.ofReal (Real.exp (-z))) s
  have hF : Measurable (Function.uncurry F) := by
    change Measurable ({p : Ω × ℝ | a / U p.1 < p.2}.indicator
      (fun p => ENNReal.ofReal (Real.exp (-p.2))))
    exact ((Real.measurable_exp.comp measurable_snd.neg).ennreal_ofReal).indicator
      (measurableSet_lt (measurable_const.div (hU.comp measurable_fst)) measurable_snd)
  have hswap :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-(a / U ω))) ∂μ) =
        ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) * μ {ω | a / U ω < s} ∂ν := by
    calc
      _ = ∫⁻ ω, ∫⁻ s, F ω s ∂ν ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hUpos] with ω hω
        change _ = ∫⁻ s, (Ioi (a / U ω)).indicator
          (fun z => ENNReal.ofReal (Real.exp (-z))) s ∂ν
        rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi (div_nonneg ha.le hω.le))]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
          (Eventually.of_forall fun s => (Real.exp_pos (-s)).le), integral_exp_neg_Ioi]
      _ = ∫⁻ s, ∫⁻ ω, F ω s ∂μ ∂ν := lintegral_lintegral_swap hF.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro s
        have hE : MeasurableSet {ω | a / U ω < s} :=
          measurableSet_lt (measurable_const.div hU) measurable_const
        have heq : (fun ω => F ω s) =
            {ω | a / U ω < s}.indicator (fun _ => ENNReal.ofReal (Real.exp (-s))) := by
          ext ω
          by_cases h : a / U ω < s <;> simp [F, h]
        rw [heq, lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
  have hmeasure {s : ℝ} (hs : 0 < s) :
      μ {ω | a / U ω < s} ≤ ENNReal.ofReal ((C / a) ^ α * s ^ α) := by
    have heq : {ω | a / U ω < s} =ᵐ[μ] {ω | a / s < U ω} := by
      filter_upwards [hUpos] with ω hω
      simp only [div_lt_iff₀ hω, div_lt_iff₀ hs, mul_comm s (U ω)]
    rw [measure_congr heq, ← ofReal_measureReal (μ := μ) (s := {ω | a / s < U ω})]
    apply ENNReal.ofReal_le_ofReal
    refine (htail _ (div_pos ha hs)).trans_eq ?_
    rw [show C / (a / s) = C / a * s by field_simp, Real.mul_rpow (div_nonneg hC ha.le) hs.le]
  have hgam : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ α) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent
      (s := α + 1) (by linarith : 0 < α + 1)
  rw [hswap]
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (-s) * ((C / a) ^ α * s ^ α)) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))]
        with s hs
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul' le_rfl (hmeasure hs)
    _ = _ := by
      have hEq (s : ℝ) : Real.exp (-s) * ((C / a) ^ α * s ^ α) =
          (C / a) ^ α * (Real.exp (-s) * s ^ α) := by ring
      simp_rw [hEq]
      rw [← ofReal_integral_eq_lintegral_ofReal (hgam.const_mul _) ?_,
        integral_const_mul, Real.Gamma_eq_integral (by linarith : 0 < α + 1)]
      · simp only [add_sub_cancel_right, mul_comm]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))]
          with s hs
        exact mul_nonneg (Real.rpow_nonneg (div_nonneg hC ha.le) _)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _))

/-- A polynomial tail for the conditional return probabilities gives a polynomial tail
for the environment-averaged number of visits to the root. -/
theorem integral_measureReal_lt_visitCount_le_of_polynomial_tail
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [Countable S] [DecidableEq S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel Ω (ℕ → S)) [ProbabilityTheory.IsMarkovKernel κ]
    (P : Ω → ProbabilityTheory.Kernel S S) (o : S)
    (hκ : ∀ᵐ ω ∂μ, ∀ (m : ℕ) (x : Fin (m + 1) → S),
      κ ω {z | ∀ i : Fin (m + 1), z i = x i} =
        (if x 0 = o then 1 else 0) * ∏ i : Fin m, P ω (x i.castSucc) {x i.succ})
    (n : ℕ) (b : ℕ → ℝ) {α t : ℝ} (hα : 1 < α) (ht : 0 < t)
    (hb : ∀ k ∈ Finset.range (n + 1), 0 ≤ b k)
    (htail : ∀ k ∈ Finset.range (n + 1), ∀ s > 0,
      μ.real {ω | s < (κ ω).real {z | z k = o}} ≤ min 1 ((b k / s) ^ α)) :
    (∫ ω, (κ ω).real {z | t < ((∑ k ∈ Finset.range (n + 1),
        if z k = o then 1 else 0 : ℕ) : ℝ)} ∂μ) ≤
      min 1 (2 * Real.Gamma (α + 1) *
        (2 * (α / (α - 1)) * (∑ k ∈ Finset.range (n + 1), b k) / t) ^ α) := by
  let I := Finset.range (n + 1)
  let u (k : ℕ) (ω : Ω) := (κ ω).real {z | z k = o}
  let U (ω : Ω) := ∑ k ∈ I, u k ω
  let C := α / (α - 1) * ∑ k ∈ I, b k
  let a := t / 2
  let E : Set (ℕ → S) := {z | t < ((∑ k ∈ I, if z k = o then 1 else 0 : ℕ) : ℝ)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((measurable_of_countable (fun c : ℕ => (c : ℝ))).comp
      (measurable_count (o := o) (fun k => measurable_pi_apply k) (fun i => i) (n + 1)))
  have huu (k : ℕ) : Measurable (u k) :=
    (κ.measurable_coe
      (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)).ennreal_toReal
  have hU : Measurable U := Finset.measurable_sum _ (fun k _ => huu k)
  have hUpos : ∀ᵐ ω ∂μ, 0 < U ω := by
    filter_upwards [hκ] with ω hw
    exact zero_lt_one.trans_le (one_le_sum_measureReal hw n)
  have hC : 0 ≤ C := by
    have hB := Finset.sum_nonneg hb
    dsimp [C, I]
    positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hαpos : 0 < α := by linarith
  have hUtail (s : ℝ) (hs : 0 < s) : μ.real {ω | s < U ω} ≤ (C / s) ^ α :=
    (measureReal_lt_finset_sum_le_of_polynomial_tail μ I u b hα (fun k _ => huu k)
      (fun _ _ _ => measureReal_nonneg) hb htail hs).trans (min_le_right _ _)
  have hcond : ∀ᵐ ω ∂μ, (κ ω).real E ≤ 2 * Real.exp (-(a / U ω)) := by
    filter_upwards [hκ] with ω hw
    have heq : -(a / U ω) = -t / (2 * U ω) := by dsimp [a]; ring_nf
    rw [heq]
    exact measureReal_lt_visitCount_le_exp (κ ω) (P ω) (fun k z => z k) o
      (fun k => measurable_pi_apply k) hw n t
  let G := Real.Gamma (α + 1) * (C / a) ^ α
  have hG : 0 ≤ G := mul_nonneg (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).le
    (Real.rpow_nonneg (div_nonneg hC ha.le) _)
  have hav : (∫ ω, (κ ω).real E ∂μ) ≤ 2 * G := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg)
      (κ.measurable_coe hE).ennreal_toReal.aestronglyMeasurable]
    apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) hG)
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * Real.exp (-(a / U ω))) ∂μ :=
        lintegral_mono_ae (hcond.mono fun _ h => ENNReal.ofReal_le_ofReal h)
      _ = ENNReal.ofReal 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(a / U ω))) ∂μ := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-(a / U ω)))) :=
          (Real.measurable_exp.comp (measurable_const.div hU).neg).ennreal_ofReal
        exact lintegral_const_mul _ hm
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul' le_rfl (lintegral_exp_neg_div_le_gamma μ hU hUpos ha hαpos hC hUtail)
  apply le_min
  · calc
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono_of_nonneg
        (Eventually.of_forall fun _ => measureReal_nonneg) (integrable_const _)
        (Eventually.of_forall fun _ => measureReal_le_one)
      _ = 1 := by simp
  · convert hav using 1
    dsimp [G, C, a, I]
    rw [show α / (α - 1) * (∑ k ∈ Finset.range (n + 1), b k) / (t / 2) =
      2 * (α / (α - 1)) * (∑ k ∈ Finset.range (n + 1), b k) / t by ring]
    ring

end PercLib.Probability
