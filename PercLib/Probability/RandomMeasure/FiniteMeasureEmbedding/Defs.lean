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

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Augmenting finite measures by one point

Adjoin a point of unit mass and normalize the resulting measure to a probability measure.
Pairing it with the original mass gives a measurable map that recovers the original measure.

## Main declarations

* `MeasureTheory.FiniteMeasure.augmentedProbability` is the normalized law on `X ⊕ Unit`.
* `MeasureTheory.FiniteMeasure.toMassAugmentedProbability` pairs that law with the original mass.
* `MeasureTheory.FiniteMeasure.toMeasure_apply_eq_of_augmentedProbability` recovers the original
  measure on each measurable subset.
-/

public section

noncomputable section

open Set Function MeasureTheory MeasurableSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {X : Type*}

variable [MeasurableSpace X]

private lemma isProbabilityMeasure_augmentedAux (μ : FiniteMeasure X) :
    IsProbabilityMeasure
      (((1 + (μ : Measure X) Set.univ)⁻¹) •
        ((μ : Measure X).map Sum.inl +
          (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)))) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, add_apply, Measure.map_apply measurable_inl MeasurableSet.univ,
    preimage_univ, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    add_comm ((μ : Measure X) Set.univ) 1]
  exact ENNReal.inv_mul_cancel (by simp)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top (μ : Measure X) Set.univ⟩)

private lemma measurableSet_singleton_inr :
    MeasurableSet ({Sum.inr ()} : Set (X ⊕ Unit)) := by
  rw [← image_singleton]
  exact (MeasurableSet.singleton ()).inr_image

/-- The probability measure on `X ⊕ Unit` associated to a finite measure `μ` on `X`, defined by
`((1 + μ(X))⁻¹) • (Sum.inl_* μ + δ_{Sum.inr ()})`. Unlike mass normalization on `X`, this map is
globally defined and smooth across `μ = 0` without requiring `X` to be nonempty. -/
def augmentedProbability (μ : FiniteMeasure X) : ProbabilityMeasure (X ⊕ Unit) :=
  ⟨((1 + (μ : Measure X) Set.univ)⁻¹) •
      ((μ : Measure X).map Sum.inl + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit))),
    isProbabilityMeasure_augmentedAux μ⟩

/-- Definitional unfolding of `augmentedProbability` on the underlying `Measure (X ⊕ Unit)`. -/
lemma augmentedProbability_def (μ : FiniteMeasure X) :
    (μ.augmentedProbability : Measure (X ⊕ Unit)) =
      ((1 + (μ : Measure X) Set.univ)⁻¹) •
        ((μ : Measure X).map Sum.inl + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit))) := by
  rfl

/-- Coercion of `μ.augmentedProbability` to `Measure (X ⊕ Unit)` in terms of `μ.mass`. -/
@[simp, grind =]
theorem coe_augmentedProbability (μ : FiniteMeasure X) :
    (μ.augmentedProbability : Measure (X ⊕ Unit)) =
      (((1 + μ.mass : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
        ((μ : Measure X).map Sum.inl + (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit))) := by
  rw [augmentedProbability_def]
  congr 1
  rw [ENNReal.coe_inv (by positivity), ENNReal.coe_add, ENNReal.coe_one, ennreal_mass]

/-- The augmented probability measure of `0 : FiniteMeasure X` is `diracProba (Sum.inr ())`. -/
@[simp, grind =]
theorem augmentedProbability_zero :
    (0 : FiniteMeasure X).augmentedProbability = diracProba (Sum.inr ()) := by
  ext s hs
  simp [coe_augmentedProbability, diracProba_toMeasure_apply' _ hs, Measure.dirac_apply' _ hs]

/-- The canonical augmented mass-law map `Φ : FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)`
sending `μ` to `(μ.mass, μ.augmentedProbability)`. -/
def toMassAugmentedProbability (μ : FiniteMeasure X) :
    ℝ≥0 × ProbabilityMeasure (X ⊕ Unit) :=
  (μ.mass, μ.augmentedProbability)

/-- Definitional unfolding of `toMassAugmentedProbability`. -/
lemma toMassAugmentedProbability_def (μ : FiniteMeasure X) :
    μ.toMassAugmentedProbability = (μ.mass, μ.augmentedProbability) := by
  rfl

/-- First projection of `μ.toMassAugmentedProbability`, equal to `μ.mass`. -/
@[simp, grind =]
theorem toMassAugmentedProbability_fst (μ : FiniteMeasure X) :
    μ.toMassAugmentedProbability.1 = μ.mass := by
  rfl

/-- Second projection of `μ.toMassAugmentedProbability`, equal to `μ.augmentedProbability`. -/
@[simp, grind =]
theorem toMassAugmentedProbability_snd (μ : FiniteMeasure X) :
    μ.toMassAugmentedProbability.2 = μ.augmentedProbability := by
  rfl

/-- Evaluation of `toMassAugmentedProbability` at `0 : FiniteMeasure X`. -/
@[simp, grind =]
theorem toMassAugmentedProbability_zero :
    (0 : FiniteMeasure X).toMassAugmentedProbability = (0, diracProba (Sum.inr ())) := by
  ext <;> simp [toMassAugmentedProbability_def]

/-- The added point has probability `(1 + μ.mass)⁻¹`. -/
theorem augmentedProbability_apply_inr (μ : FiniteMeasure X) :
    (μ.augmentedProbability : Measure (X ⊕ Unit)) {Sum.inr ()} =
      (((1 + μ.mass : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [coe_augmentedProbability, smul_apply, smul_eq_mul, add_apply,
    Measure.map_apply measurable_inl measurableSet_singleton_inr,
    show (Sum.inl ⁻¹' ({Sum.inr ()} : Set (X ⊕ Unit))) = ∅ by ext x; simp,
    measure_empty, zero_add, Measure.dirac_apply_of_mem (mem_singleton _), mul_one]

/-- The probability of a measurable subset in the original summand is its mass divided by
`1 + μ.mass`. -/
theorem augmentedProbability_apply_inl (μ : FiniteMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    (μ.augmentedProbability : Measure (X ⊕ Unit)) (Sum.inl '' s) =
      (((1 + μ.mass : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * (μ : Measure X) s := by
  rw [coe_augmentedProbability, smul_apply, smul_eq_mul, add_apply,
    Measure.map_apply measurable_inl hs.inl_image, preimage_image_eq s Sum.inl_injective,
    Measure.dirac_apply' _ hs.inl_image, indicator_of_notMem (by simp), add_zero]

/-- Recovering `μ(s)` on measurable subsets `s ⊆ X` from `μ.toMassAugmentedProbability`. -/
theorem toMeasure_apply_eq_of_augmentedProbability (μ : FiniteMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    (μ : Measure X) s =
      ((1 + μ.mass : ℝ≥0) : ℝ≥0∞) *
        (μ.augmentedProbability : Measure (X ⊕ Unit)) (Sum.inl '' s) := by
  rw [augmentedProbability_apply_inl μ hs, ← mul_assoc, ← ENNReal.coe_mul,
    mul_inv_cancel₀ (by positivity), ENNReal.coe_one, one_mul]

/-- `toMassAugmentedProbability` is injective on arbitrary measurable spaces `X`. -/
theorem injective_toMassAugmentedProbability :
    Injective (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) := by
  intro μ ν h
  have hmass : μ.mass = ν.mass := by simpa using congrArg Prod.fst h
  have hprob : μ.augmentedProbability = ν.augmentedProbability := by simpa using congrArg Prod.snd h
  ext s hs
  rw [toMeasure_apply_eq_of_augmentedProbability μ hs,
    toMeasure_apply_eq_of_augmentedProbability ν hs, hmass, hprob]

/-- Giry measurability of `mass : FiniteMeasure X → ℝ≥0` on any measurable space `X`. -/
@[fun_prop]
theorem measurable_mass : Measurable (mass : FiniteMeasure X → ℝ≥0) := by
  have heq : (mass : FiniteMeasure X → ℝ≥0) =
      fun μ : FiniteMeasure X ↦ ((μ : Measure X) Set.univ).toNNReal := rfl
  rw [heq]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toNNReal

/-- Giry measurability of `augmentedProbability` on any measurable space `X`. -/
@[fun_prop]
theorem measurable_augmentedProbability :
    Measurable (augmentedProbability : FiniteMeasure X → ProbabilityMeasure (X ⊕ Unit)) := by
  refine Measurable.subtype_mk (p := IsProbabilityMeasure) (?_ : Measurable
    fun μ : FiniteMeasure X ↦ (μ.augmentedProbability : Measure (X ⊕ Unit)))
  apply Measure.measurable_of_measurable_coe
  intro C hC
  change Measurable fun μ : FiniteMeasure X ↦ (μ.augmentedProbability : Measure (X ⊕ Unit)) C
  have hC' := measurableSet_sum_iff.mp hC
  have heq : (fun μ : FiniteMeasure X ↦ (μ.augmentedProbability : Measure (X ⊕ Unit)) C) =
      fun μ : FiniteMeasure X ↦
        (((1 + μ.mass : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          ((μ : Measure X) (Sum.inl ⁻¹' C) +
            (Measure.dirac (Sum.inr ()) : Measure (X ⊕ Unit)) C) := by
    ext μ
    rw [coe_augmentedProbability, smul_apply, smul_eq_mul, add_apply,
      Measure.map_apply measurable_inl hC]
  rw [heq]
  refine Measurable.mul ?_ ?_
  · exact ENNReal.continuous_coe.measurable.comp
      ((measurable_const.add measurable_mass).inv)
  · exact ((Measure.measurable_coe hC'.1).comp measurable_subtype_coe).add measurable_const

/-- Giry measurability of `toMassAugmentedProbability` on any measurable space `X`. -/
@[fun_prop]
theorem measurable_toMassAugmentedProbability :
    Measurable (toMassAugmentedProbability :
      FiniteMeasure X → ℝ≥0 × ProbabilityMeasure (X ⊕ Unit)) :=
  measurable_mass.prodMk measurable_augmentedProbability

section Topological

variable [TopologicalSpace X]

/-- Adjoining the one-point space preserves measurability of open sets. -/
instance instOpensMeasurableSpaceSumUnit [OpensMeasurableSpace X] :
    OpensMeasurableSpace (X ⊕ Unit) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hs ↦
    measurableSet_sum_iff.mpr ⟨(hs.preimage continuous_inl).measurableSet,
      MeasurableSet.of_discrete⟩⟩

/-- Extend a bounded continuous nonnegative test by zero on the added summand. -/
@[expose] def extendZeroInr (f : X →ᵇ ℝ≥0) : (X ⊕ Unit) →ᵇ ℝ≥0 :=
  let g : X ⊕ Unit → ℝ≥0 := Sum.elim (fun x ↦ f x) (fun _ ↦ 0)
  BoundedContinuousFunction.mkOfBound
    ⟨g, f.continuous.sumElim continuous_const⟩
    (dist f 0) fun z₁ z₂ ↦ by
      have hle : ∀ z : X ⊕ Unit, (g z : ℝ) ≤ dist f 0 := by
        rintro (x | _)
        · have hd := BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := 0) x
          rw [FunLike.coe_zero, Pi.zero_apply, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
            abs_of_nonneg (NNReal.coe_nonneg (f x))] at hd
          exact hd
        · exact dist_nonneg
      have hnn : ∀ z : X ⊕ Unit, (0 : ℝ) ≤ g z := fun z ↦ (g z).2
      rw [NNReal.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      exact abs_sub_le_iff.mpr ⟨by linarith [hle z₁, hnn z₂], by linarith [hle z₂, hnn z₁]⟩

/-- The bounded continuous nonnegative indicator of the added point. -/
@[expose] def inrIndicatorBCNN : (X ⊕ Unit) →ᵇ ℝ≥0 :=
  (BoundedContinuousFunction.indicator (range (Sum.inr : Unit → X ⊕ Unit))
    isClopen_range_inr).nnrealPart

end Topological

end MeasureTheory.FiniteMeasure
