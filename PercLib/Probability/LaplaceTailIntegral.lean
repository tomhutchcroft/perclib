/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.Tauberian.Laplace

/-!
# The Laplace tail integral for random variables

Pushing a probability measure forward by a real-valued random variable turns the real-line
Laplace tail identity into a formula on any measurable space. The substitution `u = h*t`
gives its scaled form. All three integrands are integrable by comparison with a constant
or with an integrable exponential, even when the random variable has no finite mean.
-/

public section

namespace PercLib.Probability

open MeasureTheory Set

/-- The deficit integrand is bounded by one almost everywhere. -/
theorem integrable_one_sub_exp_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω) {h : ℝ} (hh : 0 < h) :
    Integrable (fun ω ↦ 1 - Real.exp (-(h * X ω))) μ := by
  apply (integrable_const (1 : ℝ)).mono
  · fun_prop
  filter_upwards [hX₀] with ω hω
  have he : Real.exp (-(h * X ω)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hh.le hω))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
  simpa using (Real.exp_pos (-(h * X ω))).le

private theorem integrable_exp_mul_tail_general (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 < a) {u : ℝ → ℝ} (hu : Monotone u) :
    IntegrableOn (fun t ↦ Real.exp (-(a * t)) * (ν (Ioi (u t))).toReal) (Ioi 0) := by
  have hm : Antitone fun t ↦ (ν (Ioi (u t))).toReal := by
    intro x y hxy
    exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Ioi_subset_Ioi (hu hxy)))
  have hint := integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  refine Integrable.mono hint ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(a * t))).mul
    hm.measurable).aestronglyMeasurable ?_
  filter_upwards with t
  simp only [neg_mul, norm_mul, Real.norm_eq_abs, Real.abs_exp,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right (Real.exp_pos _).le measureReal_le_one

/-- The real-line Laplace tail formula after scaling the tail threshold. -/
theorem integral_one_sub_exp_eq_scaled_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {h : ℝ} (hh : 0 < h) :
    (∫ x, (1 - Real.exp (-(h * x))) ∂ν) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (ν (Ioi (u / h))).toReal := by
  rw [PercLib.Analysis.integral_one_sub_exp_eq_laplace_tail ν hν hh]
  have heq := integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ Real.exp (-u) * (ν (Ioi (u / h))).toReal) 0 hh
  simpa [mul_div_cancel_left₀ _ hh.ne', smul_eq_mul] using heq

private theorem prob_map_Ioi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    μ.map X (Ioi t) = μ {ω | t < X ω} :=
  Measure.map_apply hX measurableSet_Ioi

/-- The Laplace deficit as an integral of the tail of a random variable. -/
theorem integral_one_sub_exp_eq_laplace_tail_rv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω) {h : ℝ} (hh : 0 < h) :
    (∫ ω, (1 - Real.exp (-(h * X ω))) ∂μ) =
      h * ∫ t in Ioi (0 : ℝ), Real.exp (-(h * t)) * (μ {ω | t < X ω}).toReal := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hz : μ.map X (Iio 0) = 0 := by
    rw [Measure.map_apply hX measurableSet_Iio]
    rw [ae_iff] at hX₀
    convert hX₀ using 2
    ext ω
    simp
  have hm := integral_map hX.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ 1 - Real.exp (-(h * x))) (μ.map X))
  rw [← hm, PercLib.Analysis.integral_one_sub_exp_eq_laplace_tail _ hz hh]
  simp_rw [prob_map_Ioi μ hX]

/-- The scaled tail formula for a real random variable. -/
theorem integral_one_sub_exp_eq_scaled_tail_rv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω) {h : ℝ} (hh : 0 < h) :
    (∫ ω, (1 - Real.exp (-(h * X ω))) ∂μ) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (μ {ω | u / h < X ω}).toReal := by
  rw [integral_one_sub_exp_eq_laplace_tail_rv μ hX hX₀ hh]
  have heq := integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ Real.exp (-u) * (μ {ω | u / h < X ω}).toReal) 0 hh
  simpa [mul_div_cancel_left₀ _ hh.ne', smul_eq_mul] using heq

/-- The exponentially weighted tail is integrable for positive rate. -/
theorem integrable_exp_mul_tail_rv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun t ↦ Real.exp (-(h * t)) * (μ {ω | t < X ω}).toReal) (Ioi 0) := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  simpa only [prob_map_Ioi μ hX, id_eq] using
    integrable_exp_mul_tail_general (μ.map X) hh monotone_id

/-- The scaled tail integrand is integrable. -/
theorem integrable_exp_mul_scaled_tail_rv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {h : ℝ} (hh : 0 < h) :
    IntegrableOn (fun u ↦ Real.exp (-u) * (μ {ω | u / h < X ω}).toReal) (Ioi 0) := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  simpa only [prob_map_Ioi μ hX, one_mul] using
    integrable_exp_mul_tail_general (μ.map X) zero_lt_one
      (fun _ _ hxy ↦ div_le_div_of_nonneg_right hxy hh.le : Monotone fun u : ℝ ↦ u / h)

end PercLib.Probability
