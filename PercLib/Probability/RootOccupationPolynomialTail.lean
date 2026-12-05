/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.RootVisitTails
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Polynomial tails for return probabilities and occupation

## Main results

* `measureReal_lt_finset_sum_le_of_polynomial_tail` bounds finite sums with arbitrary dependence.
* `measureReal_lt_visitCount_le_exp` bounds the fixed-chain occupation tail.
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

end PercLib.Probability
