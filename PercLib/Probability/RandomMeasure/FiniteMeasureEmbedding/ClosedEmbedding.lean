/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/MeasureTheory/Measure/PolishFiniteMeasure.lean
at 642cfe616ff9cac7357068d0bb3f4043ef4a7be6, section AugmentedProbabilityEmbedding.
-/
module

public import PercLib.Probability.RandomMeasure.FiniteMeasureEmbedding.Defs

/-!
# The one-point closed embedding for finite measures

The mass and augmented probability measure give a closed embedding for the weak topologies
when the original space has measurable open sets.

## Main declarations

* `MeasureTheory.FiniteMeasure.range_toMassAugmentedProbability` gives the range condition at the
  added point.
* `MeasureTheory.FiniteMeasure.isClosedEmbedding_toMassAugmentedProbability` proves the weak
  closed embedding.
-/

public section

noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory MeasurableSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction Uniformity

namespace MeasureTheory.FiniteMeasure

variable {X : Type*}

section Measurable

variable [MeasurableSpace X]

private lemma measurableSet_singleton_inr :
    MeasurableSet ({Sum.inr ()} : Set (X ⊕ Unit)) := by
  rw [← image_singleton]
  exact (MeasurableSet.singleton ()).inr_image

/-- Characterization of the image of `toMassAugmentedProbability` on arbitrary measurable spaces:
a pair `(m, Q)` lies in `Set.range toMassAugmentedProbability` if and only if
`(1 + m) * Q({Sum.inr ()}) = 1`. -/
theorem range_toMassAugmentedProbability :
    range (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) =
      {p : ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) |
        ((1 + p.1 : ℝ≥0) : ℝ≥0∞) * (p.2 : Measure (X ⊕ Unit)) {Sum.inr ()} = 1} := by
  ext ⟨m, Q⟩
  simp only [mem_range, mem_ofPred_eq]
  refine ⟨?_, fun hQ_inr ↦ ?_⟩
  · rintro ⟨μ, hμ⟩
    have hm : μ.mass = m := by simpa using congrArg Prod.fst hμ
    have hQ : μ.augmentedProbability = Q := by simpa using congrArg Prod.snd hμ
    subst hm hQ
    rw [augmentedProbability_apply_inr, ← ENNReal.coe_mul,
      mul_inv_cancel₀ (by positivity), ENNReal.coe_one]
  · let μ_raw : Measure X :=
      (((1 + m : ℝ≥0) : ℝ≥0∞) • (Q : Measure (X ⊕ Unit))).comap Sum.inl
    have hcomap_apply : ∀ s : Set X, MeasurableSet s →
        μ_raw s = ((1 + m : ℝ≥0) : ℝ≥0∞) * (Q : Measure (X ⊕ Unit)) (Sum.inl '' s) := by
      intro s hs
      rw [Measure.comap_apply Sum.inl Sum.inl_injective (fun _ ht ↦ ht.inl_image) _ hs,
        smul_apply, smul_eq_mul]
    have huniv_compl : (Sum.inl '' (Set.univ : Set X) : Set (X ⊕ Unit)) = {Sum.inr ()}ᶜ := by
      ext (x | ⟨⟩) <;> simp
    have hQ_inl_univ : ((1 + m : ℝ≥0) : ℝ≥0∞) *
        (Q : Measure (X ⊕ Unit)) (Sum.inl '' (Set.univ : Set X)) = m := by
      have hpart : (Q : Measure (X ⊕ Unit)) (Sum.inl '' (Set.univ : Set X)) +
          (Q : Measure (X ⊕ Unit)) {Sum.inr ()} = 1 := by
        rw [huniv_compl, measure_compl measurableSet_singleton_inr (measure_ne_top _ _),
          measure_univ]
        exact tsub_add_cancel_of_le prob_le_one
      have hmul := congrArg (fun t : ℝ≥0∞ ↦ ((1 + m : ℝ≥0) : ℝ≥0∞) * t) hpart
      rw [mul_add, hQ_inr, mul_one, add_comm _ (1 : ℝ≥0∞)] at hmul
      have hrhs : (((1 + m : ℝ≥0) : ℝ≥0∞)) = 1 + (m : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_one]
      rw [hrhs] at hmul ⊢
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hmul
    have hμ_fin : IsFiniteMeasure μ_raw := ⟨by
      rw [hcomap_apply Set.univ MeasurableSet.univ, hQ_inl_univ]
      exact ENNReal.coe_lt_top⟩
    let μ : FiniteMeasure X := ⟨μ_raw, hμ_fin⟩
    have hμ_mass : μ.mass = m := by
      rw [← ENNReal.coe_inj, ennreal_mass]
      exact (hcomap_apply Set.univ MeasurableSet.univ).trans hQ_inl_univ
    refine ⟨μ, Prod.ext (by simpa using hμ_mass) ?_⟩
    rw [toMassAugmentedProbability_snd]
    ext C hC
    rw [coe_augmentedProbability, hμ_mass, smul_apply,
      smul_eq_mul, add_apply, Measure.map_apply measurable_inl hC]
    have hC_meas := measurableSet_sum_iff.mp hC
    change (((1 + m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
      (μ_raw (Sum.inl ⁻¹' C) + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)) C) =
      (Q : Measure (X ⊕ Unit)) C
    rw [hcomap_apply (Sum.inl ⁻¹' C) hC_meas.1]
    have hC_decomp : C = (Sum.inl '' (Sum.inl ⁻¹' C)) ∪ (C ∩ {Sum.inr ()}) := by
      ext (x | ⟨⟩) <;> simp
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' C) : Set (X ⊕ Unit)) (C ∩ {Sum.inr ()}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, _, rfl⟩ ⟨_, h⟩
      exact absurd (mem_singleton_iff.mp h) (by simp)
    have hdirac_eq : (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)) C =
        ((1 + m : ℝ≥0) : ℝ≥0∞) * (Q : Measure (X ⊕ Unit)) (C ∩ {Sum.inr ()}) := by
      by_cases hin : Sum.inr () ∈ C
      · have hinter : C ∩ {Sum.inr ()} = {Sum.inr ()} :=
          inter_eq_right.mpr (singleton_subset_iff.mpr hin)
        rw [Measure.dirac_apply_of_mem hin, hinter, hQ_inr]
      · have hinter : C ∩ {Sum.inr ()} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun z ⟨hzC, hzr⟩ ↦ hin (mem_singleton_iff.mp hzr ▸ hzC)
        rw [Measure.dirac_apply' _ hC, indicator_of_notMem hin, hinter, measure_empty, mul_zero]
    rw [hdirac_eq, ← mul_add, ← mul_assoc, ← ENNReal.coe_mul,
      inv_mul_cancel₀ (by positivity), ENNReal.coe_one, one_mul,
      ← measure_union hdisj (hC.inter measurableSet_singleton_inr), ← hC_decomp]

end Measurable

section TopologicalAux

variable [TopologicalSpace X] [MeasurableSpace X]

private lemma testAgainstNN_inrIndicatorBCNN (Q : ProbabilityMeasure (X ⊕ Unit)) :
    (Q.toFiniteMeasure.testAgainstNN (inrIndicatorBCNN (X := X)) : ℝ≥0∞) =
      (Q : Measure (X ⊕ Unit)) {Sum.inr ()} := by
  rw [testAgainstNN_coe_eq, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  have hind : (fun z : X ⊕ Unit ↦ (inrIndicatorBCNN (X := X) z : ℝ≥0∞)) =
      Set.indicator {Sum.inr ()} (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext (x | ⟨⟩) <;> simp [inrIndicatorBCNN, BoundedContinuousFunction.nnrealPart_coeFn_eq,
      BoundedContinuousFunction.indicator]
  rw [hind, lintegral_indicator measurableSet_singleton_inr, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

end TopologicalAux

section TopologicalEmbedding

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Testing `μ.augmentedProbability` against `g : (X ⊕ Unit) →ᵇ ℝ≥0` evaluates to
`(1 + μ.mass)⁻¹ * (μ.testAgainstNN (g ∘ Sum.inl) + g (Sum.inr ()))`. -/
theorem augmentedProbability_testAgainstNN (μ : FiniteMeasure X) (g : (X ⊕ Unit) →ᵇ ℝ≥0) :
    μ.augmentedProbability.toFiniteMeasure.testAgainstNN g =
      (1 + μ.mass)⁻¹ *
        (μ.testAgainstNN (g.compContinuous ⟨Sum.inl, continuous_inl⟩) + g (Sum.inr ())) := by
  have hg_meas : Measurable (fun z : X ⊕ Unit ↦ (g z : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  rw [← ENNReal.coe_inj, testAgainstNN_coe_eq,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    coe_augmentedProbability, lintegral_smul_measure, lintegral_add_measure,
    lintegral_map hg_meas measurable_inl, lintegral_dirac' _ hg_meas, smul_eq_mul,
    ENNReal.coe_mul, ENNReal.coe_add, testAgainstNN_coe_eq]
  rfl

private lemma testAgainstNN_extendZeroInr (μ : FiniteMeasure X) (f : X →ᵇ ℝ≥0) :
    μ.testAgainstNN f =
      (1 + μ.mass) *
        μ.augmentedProbability.toFiniteMeasure.testAgainstNN (extendZeroInr f) := by
  rw [augmentedProbability_testAgainstNN]
  have hcomp : (extendZeroInr f).compContinuous ⟨Sum.inl, continuous_inl⟩ = f := by
    ext x
    rfl
  have hinr : extendZeroInr f (Sum.inr ()) = 0 := rfl
  rw [hcomp, hinr, add_zero, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Continuity of `augmentedProbability` for the narrow topologies on any topological space `X`
with measurable open sets. -/
@[fun_prop]
theorem continuous_augmentedProbability :
    Continuous (augmentedProbability : FiniteMeasure X → ProbabilityMeasure (X ⊕ Unit)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_lintegral]
  intro g
  have heq : (fun μ : FiniteMeasure X ↦ ∫⁻ z, g z ∂(μ.augmentedProbability : Measure (X ⊕ Unit))) =
      fun μ : FiniteMeasure X ↦
        ((μ.augmentedProbability.toFiniteMeasure.testAgainstNN g : ℝ≥0) : ℝ≥0∞) := by
    ext μ
    exact (testAgainstNN_coe_eq (μ := μ.augmentedProbability.toFiniteMeasure) (f := g)).symm
  rw [heq]
  refine ENNReal.continuous_coe.comp ?_
  simp_rw [augmentedProbability_testAgainstNN]
  have hpos : ∀ μ : FiniteMeasure X, 1 + μ.mass ≠ 0 := fun μ ↦ by positivity
  have hc1 : Continuous (fun μ : FiniteMeasure X ↦ (1 : ℝ≥0) + μ.mass) := by fun_prop
  have hc2 : Continuous (fun μ : FiniteMeasure X ↦
      μ.testAgainstNN (g.compContinuous ⟨Sum.inl, continuous_inl⟩) + g (Sum.inr ())) :=
    (continuous_testAgainstNN_eval _).add continuous_const
  exact (hc1.inv₀ hpos).mul hc2

/-- Continuity of `toMassAugmentedProbability` for the narrow topologies. -/
@[fun_prop]
theorem continuous_toMassAugmentedProbability :
    Continuous (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) := by
  have heq : (toMassAugmentedProbability : FiniteMeasure X →
      ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) = fun μ ↦ (μ.mass, μ.augmentedProbability) :=
    funext toMassAugmentedProbability_def
  rw [heq]
  exact continuous_mass.prodMk continuous_augmentedProbability

/-- On any topological space `X` with measurable open sets, `toMassAugmentedProbability` is a
topological embedding of `FiniteMeasure X` into `ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)`. -/
theorem isEmbedding_toMassAugmentedProbability :
    IsEmbedding (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) := by
  let Ψ : ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) → (X →ᵇ ℝ≥0) → ℝ≥0 :=
    fun p f ↦ (1 + p.1) * p.2.toFiniteMeasure.testAgainstNN (extendZeroInr f)
  have hΨ_cont : Continuous Ψ :=
    continuous_pi fun f ↦
      (continuous_const.add continuous_fst).mul
        ((ProbabilityMeasure.continuous_testAgainstNN_eval (extendZeroInr f)).comp continuous_snd)
  have hind : IsInducing (Ψ ∘ toMassAugmentedProbability :
      FiniteMeasure X → (X →ᵇ ℝ≥0) → ℝ≥0) := by
    have heq : (Ψ ∘ toMassAugmentedProbability : FiniteMeasure X → (X →ᵇ ℝ≥0) → ℝ≥0) =
        fun μ f ↦ μ.toWeakDualBCNN f := by
      ext μ f
      dsimp only [Function.comp_apply, Ψ]
      rw [toMassAugmentedProbability_fst, toMassAugmentedProbability_snd,
        coe_toWeakDualBCNN, ← testAgainstNN_extendZeroInr]
    rw [heq]
    exact (IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (X →ᵇ ℝ≥0) ↦ (φ : (X →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp
      ⟨rfl⟩
  exact ⟨.of_comp continuous_toMassAugmentedProbability hΨ_cont hind,
    injective_toMassAugmentedProbability⟩

/-- **Closed embedding of `FiniteMeasure X` into `ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)`**: on any
topological space `X` with measurable open sets, `toMassAugmentedProbability` is a closed
topological embedding. -/
theorem isClosedEmbedding_toMassAugmentedProbability :
    IsClosedEmbedding (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) := by
  refine ⟨isEmbedding_toMassAugmentedProbability, ?_⟩
  have hrange : range (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) =
      {p : ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) |
        (1 + p.1) * p.2.toFiniteMeasure.testAgainstNN (inrIndicatorBCNN (X := X)) = 1} := by
    rw [range_toMassAugmentedProbability]
    ext ⟨m, Q⟩
    simp only [mem_ofPred_eq, ← testAgainstNN_inrIndicatorBCNN, ← ENNReal.coe_mul,
      ← ENNReal.coe_one, ENNReal.coe_inj]
  rw [hrange]
  exact isClosed_eq
    ((continuous_const.add continuous_fst).mul
      ((ProbabilityMeasure.continuous_testAgainstNN_eval
        (inrIndicatorBCNN (X := X))).comp continuous_snd))
    continuous_const

end TopologicalEmbedding

end MeasureTheory.FiniteMeasure
