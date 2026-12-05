/-
Copyright (c) 2026 The PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.DeFinetti

/-!
# Exchangeable random measures from projective families

## Main results

* `exists_probabilityMeasure_of_projectiveFamily` packages a projective family of finite
  dimensional probability laws as a probability law on the sequence space.
* `exists_fullyExchangeable_probabilityMeasure_of_projectiveFamily` adds the coordinate symmetry
  inherited from an exchangeable projective family.
* `existsUnique_deFinettiMixingLaw_of_projectiveFamily` identifies the unique mixture law of the
  resulting path law.
* `finiteDimensionalLaw_eq_mixture_of_deFinettiMixingLaw` recovers the prescribed finite laws as
  mixtures of finite product measures.
-/

public section

open MeasureTheory

namespace PercLib.Probability

private theorem exists_probabilityMeasure_of_projectiveFamily_polish {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
    (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (hP : ∀ (I J : Finset ℕ) (hJI : J ⊆ I),
      P J = ProbabilityMeasure.map (P I)
        (Finset.restrict₂ (π := fun _ : ℕ => X) hJI)) :
    ∃ μ : ProbabilityMeasure (ℕ → X),
      ∀ J : Finset ℕ, ProbabilityMeasure.map μ J.restrict = P J := by
  let Q : ∀ J : Finset ℕ, Measure (J → X) := fun J => P J
  have hQ : IsProjectiveMeasureFamily (α := fun _ : ℕ => X) Q := by
    intro I J hJI
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg
      (fun μ : ProbabilityMeasure (J → X) => (μ : Measure (J → X))) (hP I J hJI)
  let μ : Measure (ℕ → X) := projectiveLimit Q hQ
  have hμ : IsProjectiveLimit μ Q := isProjectiveLimit_projectiveLimit hQ
  refine ⟨⟨μ, hμ.isProbabilityMeasure⟩, fun J => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  have h := hμ J
  change (μ.map J.restrict) = (P J : Measure (J → X)) at h
  exact h

/-- A projective family of finite-dimensional probability laws on a standard Borel space has a
probability law on the full sequence space with those finite-dimensional marginals. -/
theorem exists_probabilityMeasure_of_projectiveFamily {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (hP : ∀ (I J : Finset ℕ) (hJI : J ⊆ I),
      P J = ProbabilityMeasure.map (P I)
        (Finset.restrict₂ (π := fun _ : ℕ => X) hJI)) :
    ∃ μ : ProbabilityMeasure (ℕ → X),
      ∀ J : Finset ℕ, ProbabilityMeasure.map μ J.restrict = P J := by
  obtain ⟨t, hB, hPolish⟩ := StandardBorelSpace.polish (α := X)
  exact @exists_probabilityMeasure_of_projectiveFamily_polish X _ t hB hPolish P hP

/-- The projective limit of an exchangeable family of finite-dimensional laws is invariant under
every permutation of the sequence coordinates. -/
theorem exists_fullyExchangeable_probabilityMeasure_of_projectiveFamily {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (hP : ∀ (I J : Finset ℕ) (hJI : J ⊆ I),
      P J = ProbabilityMeasure.map (P I)
        (Finset.restrict₂ (π := fun _ : ℕ => X) hJI))
    (hExch : ∀ (σ : Equiv.Perm ℕ) (J : Finset ℕ),
      P (J.image σ) = ProbabilityMeasure.map (P J)
        (fun x i => x ((Equiv.imageFinset σ J).symm i))) :
    ∃ μ : ProbabilityMeasure (ℕ → X),
      (∀ J : Finset ℕ, ProbabilityMeasure.map μ J.restrict = P J) ∧
        TauCeti.Probability.FullyExchangeable (μ : Measure (ℕ → X))
          (fun n (ω : ℕ → X) => ω n) := by
  obtain ⟨μ, hMarg⟩ := exists_probabilityMeasure_of_projectiveFamily P hP
  let Q : ∀ J : Finset ℕ, Measure (J → X) := fun J => P J
  have hμ : IsProjectiveLimit (μ : Measure (ℕ → X)) Q := by
    intro J
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg
      (fun μ : ProbabilityMeasure (J → X) => (μ : Measure (J → X))) (hMarg J)
  refine ⟨μ, hMarg, fun σ => ?_⟩
  let perm : (ℕ → X) → (ℕ → X) := fun ω n => ω (σ n)
  have hperm : Measurable perm := Measurable.of_eval fun _ => measurable_pi_apply _
  have hproj : IsProjectiveLimit ((μ : Measure (ℕ → X)).map perm) Q := by
    intro J
    let Jσ := J.image σ
    let e : J ≃ Jσ := Equiv.imageFinset σ J
    let r : (Jσ → X) → (J → X) := fun x i => x (e i)
    let q : (J → X) → (Jσ → X) := fun x i => x (e.symm i)
    have hr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
    have hq : Measurable q := Measurable.of_eval fun _ => measurable_pi_apply _
    have hJ : Measurable (J.restrict : (ℕ → X) → (J → X)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hRestr : Measurable (Jσ.restrict : (ℕ → X) → (Jσ → X)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hmapPerm : ((μ : Measure (ℕ → X)).map perm).map J.restrict =
        ((μ : Measure (ℕ → X)).map Jσ.restrict).map r := by
      rw [Measure.map_map hJ hperm, Measure.map_map hr hRestr]
      congr 1
    rw [hmapPerm, hμ Jσ]
    change (P Jσ : Measure (Jσ → X)).map r = (P J : Measure (J → X))
    have hExch' := congrArg (fun ν : ProbabilityMeasure (Jσ → X) =>
      (ν : Measure (Jσ → X))) (hExch σ J)
    rw [hExch']
    rw [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hr hq]
    have hcomp : r ∘ q = id := by
      funext x i
      simp [r, q]
    rw [hcomp, Measure.map_id]
  have hInvar := hμ.unique hproj
  change (μ : Measure (ℕ → X)).map perm = (μ : Measure (ℕ → X)).map id
  rw [Measure.map_id]
  exact hInvar.symm

/-- A projective, exchangeable family has a unique de Finetti mixing law for its path-space
extension. -/
theorem existsUnique_deFinettiMixingLaw_of_projectiveFamily {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (hP : ∀ (I J : Finset ℕ) (hJI : J ⊆ I),
      P J = ProbabilityMeasure.map (P I)
        (Finset.restrict₂ (π := fun _ : ℕ => X) hJI))
    (hExch : ∀ (σ : Equiv.Perm ℕ) (J : Finset ℕ),
      P (J.image σ) = ProbabilityMeasure.map (P J)
        (fun x i => x ((Equiv.imageFinset σ J).symm i))) :
    ∃! π : ProbabilityMeasure (ProbabilityMeasure X),
      ((exists_fullyExchangeable_probabilityMeasure_of_projectiveFamily P hP hExch).choose :
        Measure (ℕ → X)) = Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure X)) := by
  let μ := (exists_fullyExchangeable_probabilityMeasure_of_projectiveFamily P hP hExch).choose
  have hfull :=
    (exists_fullyExchangeable_probabilityMeasure_of_projectiveFamily P hP hExch).choose_spec.2
  have hρ : TauCeti.Probability.ExchangeableLaw (μ : Measure (ℕ → X)) := by
    simpa [TauCeti.Probability.pathLaw_def] using
      hfull.exchangeableLaw_pathLaw (fun _ => (measurable_pi_apply _).aemeasurable)
  simpa [μ] using hρ.existsUnique_mixingLaw

/-- A finite coordinate marginal of a de Finetti barycenter is the mixture of the corresponding
finite product laws. -/
theorem deFinettiBarycenter_map_restrict {X : Type*} [MeasurableSpace X]
    (π : Measure (ProbabilityMeasure X)) (J : Finset ℕ) :
    (Measure.deFinettiBarycenter π).map J.restrict =
      π.bind fun ν =>
        ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
          Measure (J → X)) := by
  have hJ : Measurable (J.restrict : (ℕ → X) → (J → X)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [Measure.deFinettiBarycenter_def, Measure.map_bind
    TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable hJ.aemeasurable]
  refine Measure.bind_congr_right ?_
  filter_upwards [] with ν
  rw [Measure.infinitePi_map_restrict]
  · simp only [ProbabilityMeasure.toMeasure_pi]

/-- A mixing law that represents the path-space extension induces exactly the prescribed
finite-dimensional laws. -/
theorem finiteDimensionalLaw_eq_mixture_of_deFinettiMixingLaw {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (μ : ProbabilityMeasure (ℕ → X))
    (hMarg : ∀ J : Finset ℕ, ProbabilityMeasure.map μ J.restrict = P J)
    (π : ProbabilityMeasure (ProbabilityMeasure X))
    (hMix : (μ : Measure (ℕ → X)) =
      Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure X)))
    (J : Finset ℕ) :
    (P J : Measure (J → X)) =
      (π : Measure (ProbabilityMeasure X)).bind fun ν =>
        ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
          Measure (J → X)) := by
  have hMarg' : (μ : Measure (ℕ → X)).map J.restrict = (P J : Measure (J → X)) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg
      (fun q : ProbabilityMeasure (J → X) => (q : Measure (J → X))) (hMarg J)
  rw [hMix, deFinettiBarycenter_map_restrict] at hMarg'
  exact hMarg'.symm

/-- Integrating a measurable real function against a random probability measure is measurable in
the probability measure. -/
theorem measurable_integral_probabilityMeasure {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable fun ν : ProbabilityMeasure X => ∫ x, f x ∂(ν : Measure X) := by
  let κ : ProbabilityTheory.Kernel (ProbabilityMeasure X) X :=
    ⟨fun ν => (ν : Measure X), measurable_subtype_coe⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- The integral of a product of coordinate functions under a finite product probability measure
factors into the product of the coordinate integrals. -/
theorem integral_prod_probabilityMeasure_pi {X : Type*} [MeasurableSpace X]
    {J : Finset ℕ} (ν : ProbabilityMeasure X) (f : J → X → ℝ) :
    ∫ x : J → X, ∏ j, f j (x j) ∂(ProbabilityMeasure.pi fun _ : J => ν) =
      ∏ j, ∫ x, f j x ∂(ν : Measure X) := by
  simpa only [ProbabilityMeasure.toMeasure_pi] using
    (MeasureTheory.integral_fintype_prod_eq_prod (fun j x => f j x))

end PercLib.Probability
