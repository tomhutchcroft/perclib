/-
Copyright (c) 2026 The PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.DeFinetti
public import TauCeti.MeasureTheory.Measure.Mixture.Injective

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
* `finiteDimensional_moment_eq_mixed_integral` gives the mixed-product moment formula for bounded
  measurable functions.
-/

public section

open MeasureTheory
open scoped MeasureTheory
open scoped ProbabilityTheory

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

private theorem integrable_prod_probabilityMeasure_pi {X : Type*} [MeasurableSpace X]
    {J : Finset ℕ} (ν : ProbabilityMeasure X) (f : J → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (hbound : ∀ j, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) :
    Integrable (fun x : J → X => ∏ j, f j (x j))
      (ProbabilityMeasure.pi fun _ : J => ν) := by
  rw [ProbabilityMeasure.toMeasure_pi]
  apply Integrable.fintype_prod
  intro j
  obtain ⟨C, hC⟩ := hbound j
  exact Integrable.of_bound (hf j).aestronglyMeasurable C (ae_of_all _ hC)

private theorem rectangleMass_eq_of_productIntegral_eq
    {J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ ν : Measure (J → X)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : J → X → ℝ, (∀ j, Measurable (f j)) →
      (∀ j x, ‖f j x‖ ≤ 1) →
      (∫ x, ∏ j, f j (x j) ∂μ) = (∫ x, ∏ j, f j (x j) ∂ν))
    (A : J → Set X) (hA : ∀ j, MeasurableSet (A j)) :
    μ (Set.pi Set.univ A) = ν (Set.pi Set.univ A) := by
  classical
  have hR : MeasurableSet (Set.pi Set.univ A) :=
    MeasurableSet.pi Set.countable_univ fun j _ => hA j
  have hprod (x : J → X) :
      (∏ j, (A j).indicator (fun _ => (1 : ℝ)) (x j)) =
        (Set.pi Set.univ A).indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ Set.pi Set.univ A
    · rw [Set.indicator_of_mem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies] at hx
      simp [Set.indicator_of_mem (hx _)]
    · rw [Set.indicator_of_notMem hx]
      have hn : ∃ j, x j ∉ A j := by
        simpa [Set.mem_pi] using hx
      obtain ⟨j, hj⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)
  have hi := h (fun j => (A j).indicator (fun _ => 1))
    (fun j => measurable_const.indicator (hA j))
    (fun j x => by by_cases hx : x ∈ A j <;> simp [Set.indicator, hx])
  change (∫ x, ∏ j, (A j).indicator (fun _ => (1 : ℝ)) (x j) ∂μ) =
    (∫ x, ∏ j, (A j).indicator (fun _ => (1 : ℝ)) (x j) ∂ν) at hi
  simp_rw [hprod] at hi
  change (∫ x, (Set.pi Set.univ A).indicator 1 x ∂μ) =
    (∫ x, (Set.pi Set.univ A).indicator 1 x ∂ν) at hi
  rw [integral_indicator_one hR, integral_indicator_one hR] at hi
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.ofReal_toReal (measure_ne_top ν _)] using congrArg ENNReal.ofReal hi

private theorem measure_eq_of_productIntegral_eq
    {J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ ν : Measure (J → X)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : J → X → ℝ, (∀ j, Measurable (f j)) →
      (∀ j x, ‖f j x‖ ≤ 1) →
      (∫ x, ∏ j, f j (x j) ∂μ) = (∫ x, ∏ j, f j (x j) ∂ν)) :
    μ = ν := by
  refine MeasureTheory.ext_of_generate_finite _
    (generateFrom_pi (α := fun _ : J => X)).symm
    (isPiSystem_pi (α := fun _ : J => X)) ?_ (by simp)
  rintro _ ⟨A, hA, rfl⟩
  exact rectangleMass_eq_of_productIntegral_eq μ ν h A (fun j => hA j (Set.mem_univ j))


/-- The de Finetti mixture identity implies the mixed-product moment formula for bounded
measurable coordinate functions. -/
theorem finiteDimensional_moment_eq_mixed_integral {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (μ : ProbabilityMeasure (ℕ → X))
    (hMarg : ∀ J : Finset ℕ, ProbabilityMeasure.map μ J.restrict = P J)
    (π : ProbabilityMeasure (ProbabilityMeasure X))
    (hMix : (μ : Measure (ℕ → X)) =
      Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure X)))
    (J : Finset ℕ) (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (hbound : ∀ j, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) :
    ∫ ν, ∏ j, ∫ x, f j x ∂(ν : Measure X) ∂(π : Measure (ProbabilityMeasure X)) =
      ∫ x, ∏ j, f j (x j) ∂(P J : Measure (J → X)) := by
  classical
  let g : (J → X) → ℝ := fun x => ∏ j, f j (x j)
  let C : J → ℝ := fun j => max 0 (Classical.choose (hbound j))
  let D : ℝ := ∏ j, C j
  have hD : 0 ≤ D := Finset.prod_nonneg fun j _ => le_max_left 0 _
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  have hgbound : ∀ x, ‖g x‖ ≤ D := by
    intro x
    change ‖∏ j, f j (x j)‖ ≤ ∏ j, max 0 (Classical.choose (hbound j))
    rw [norm_prod]
    apply Finset.prod_le_prod₀
    · intro j _
      exact norm_nonneg _
    · intro j _
      exact (Classical.choose_spec (hbound j) (x j)).trans (le_max_right 0 _)
  have hIntP : Integrable g (P J : Measure (J → X)) :=
    Integrable.of_bound hg.aestronglyMeasurable D (ae_of_all _ hgbound)
  let e : Fin J.card ≃ J := J.equivFin.symm
  let K : ProbabilityTheory.Kernel (ProbabilityMeasure X) (J → X) :=
    ProbabilityTheory.Kernel.map (TauCeti.MeasureTheory.iidBlockKernel J.card)
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e)
  have hK (ν : ProbabilityMeasure X) : K ν =
      ((ProbabilityMeasure.pi fun _ : J => ν : ProbabilityMeasure (J → X)) : Measure (J → X)) := by
    change (ProbabilityTheory.Kernel.map (TauCeti.MeasureTheory.iidBlockKernel J.card)
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e)) ν = _
    rw [ProbabilityTheory.Kernel.map_apply
      (TauCeti.MeasureTheory.iidBlockKernel J.card)
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e).measurable,
      TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
    change (Measure.pi fun _ : Fin J.card => (ν : Measure X)).map
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e) = _
    exact Measure.pi_map_piCongrLeft e (fun _ : J => (ν : Measure X))
  have hLaw : (P J : Measure (J → X)) =
      (π : Measure (ProbabilityMeasure X)).bind K := by
    calc
      (P J : Measure (J → X)) = (π : Measure (ProbabilityMeasure X)).bind
          (fun ν => ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
            Measure (J → X))) :=
        finiteDimensionalLaw_eq_mixture_of_deFinettiMixingLaw P μ hMarg π hMix J
      _ = (π : Measure (ProbabilityMeasure X)).bind K :=
        Measure.bind_congr_right (ae_of_all _ fun ν => (hK ν).symm)
  have hIntSource : Integrable g ((π : Measure (ProbabilityMeasure X)).bind K) := by
    rw [← hLaw]
    exact hIntP
  have hIntComp : Integrable (fun z : ProbabilityMeasure X × (J → X) => g z.2)
      ((π : Measure (ProbabilityMeasure X)) ⊗ₘ K) := by
    exact (Measure.integrable_compProd_snd_iff hg.aestronglyMeasurable).2 hIntSource
  calc
    ∫ ν, ∏ j, ∫ x, f j x ∂(ν : Measure X) ∂(π : Measure (ProbabilityMeasure X))
        = ∫ ν, ∫ x, g x ∂K ν ∂π := by
            apply integral_congr_ae
            filter_upwards [] with ν
            rw [hK ν]
            simpa only [g, ProbabilityMeasure.toMeasure_pi] using
              (integral_prod_probabilityMeasure_pi ν f).symm
    _ = ∫ z, g z.2 ∂((π : Measure (ProbabilityMeasure X)) ⊗ₘ K) :=
      (Measure.integral_compProd hIntComp).symm
    _ = ∫ x, g x ∂((π : Measure (ProbabilityMeasure X)).bind K) := by
      rw [← Measure.snd_compProd, Measure.snd,
        MeasureTheory.integral_map_of_stronglyMeasurable measurable_snd hg.stronglyMeasurable]
    _ = ∫ x, g x ∂(P J : Measure (J → X)) := by rw [hLaw]
    _ = ∫ x, ∏ j, f j (x j) ∂(P J : Measure (J → X)) := rfl

/-- The finite-coordinate law of any de Finetti barycenter is the bind of its finite product
kernel, with bounded product-test integrals equal to its mixed moments. -/
private theorem candidate_moment_eq_finite_product_bind {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (π : ProbabilityMeasure (ProbabilityMeasure X)) (J : Finset ℕ)
    (f : J → X → ℝ) (hf : ∀ j, Measurable (f j))
    (hbound : ∀ j, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) :
    (∫ ν, ∏ j, ∫ x, f j x ∂(ν : Measure X) ∂(π : Measure (ProbabilityMeasure X))) =
      ∫ x, ∏ j, f j (x j) ∂
        ((π : Measure (ProbabilityMeasure X)).bind fun ν =>
          ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
            Measure (J → X))) := by
  classical
  let g : (J → X) → ℝ := fun x => ∏ j, f j (x j)
  let C : J → ℝ := fun j => max 0 (Classical.choose (hbound j))
  let D : ℝ := ∏ j, C j
  have hD : 0 ≤ D := Finset.prod_nonneg fun j _ => le_max_left 0 _
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgbound : ∀ x, ‖g x‖ ≤ D := by
    intro x
    change ‖∏ j, f j (x j)‖ ≤ ∏ j, max 0 (Classical.choose (hbound j))
    rw [norm_prod]
    apply Finset.prod_le_prod₀
    · intro j _; exact norm_nonneg _
    · intro j _; exact (Classical.choose_spec (hbound j) (x j)).trans (le_max_right 0 _)
  have hInt : Integrable g
      ((π : Measure (ProbabilityMeasure X)).bind fun ν =>
        ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
          Measure (J → X))) := by
    let μprod : Measure (J → X) :=
      (π : Measure (ProbabilityMeasure X)).bind fun ν =>
        ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
          Measure (J → X))
    have hprob : IsProbabilityMeasure μprod := by
      apply MeasureTheory.isProbabilityMeasure_bind
      · exact (by fun_prop)
      · filter_upwards [] with ν
        infer_instance
    apply Integrable.of_bound hg.aestronglyMeasurable D
    exact ae_of_all _ hgbound
  let e : Fin J.card ≃ J := J.equivFin.symm
  let K : ProbabilityTheory.Kernel (ProbabilityMeasure X) (J → X) :=
    ProbabilityTheory.Kernel.map (TauCeti.MeasureTheory.iidBlockKernel J.card)
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e)
  have hK (ν : ProbabilityMeasure X) : K ν =
      ((ProbabilityMeasure.pi fun _ : J => ν : ProbabilityMeasure (J → X)) : Measure (J → X)) := by
    change (ProbabilityTheory.Kernel.map (TauCeti.MeasureTheory.iidBlockKernel J.card)
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e)) ν = _
    rw [ProbabilityTheory.Kernel.map_apply
      (TauCeti.MeasureTheory.iidBlockKernel J.card)
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e).measurable,
      TauCeti.MeasureTheory.iidBlockKernel_apply, ProbabilityMeasure.toMeasure_pi]
    change (Measure.pi fun _ : Fin J.card => (ν : Measure X)).map
      (MeasurableEquiv.piCongrLeft (fun _ : J => X) e) = _
    exact Measure.pi_map_piCongrLeft e (fun _ : J => (ν : Measure X))
  have hKmarkov : ProbabilityTheory.IsMarkovKernel K := by
    refine ⟨fun ν => ?_⟩
    rw [hK ν]
    infer_instance
  have hbindprob : IsProbabilityMeasure
      ((π : Measure (ProbabilityMeasure X)).bind K) := by
    infer_instance
  have hIntComp : Integrable (fun z : ProbabilityMeasure X × (J → X) => g z.2)
      ((π : Measure (ProbabilityMeasure X)) ⊗ₘ K) := by
    apply (Measure.integrable_compProd_snd_iff hg.aestronglyMeasurable).2
    have hmeasure : (π : Measure (ProbabilityMeasure X)).bind K =
        (π : Measure (ProbabilityMeasure X)).bind (fun ν =>
          ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
            Measure (J → X))) :=
      Measure.bind_congr_right (ae_of_all _ fun ν => hK ν)
    rw [hmeasure]
    exact hInt
  calc
    ∫ ν, ∏ j, ∫ x, f j x ∂(ν : Measure X) ∂(π : Measure (ProbabilityMeasure X))
        = ∫ ν, ∫ x, g x ∂K ν ∂π := by
            apply integral_congr_ae
            filter_upwards [] with ν
            rw [hK ν]
            simpa only [g, ProbabilityMeasure.toMeasure_pi] using
              (integral_prod_probabilityMeasure_pi ν f).symm
    _ = ∫ z, g z.2 ∂((π : Measure (ProbabilityMeasure X)) ⊗ₘ K) := by
      exact (Measure.integral_compProd hIntComp).symm
    _ = ∫ x, g x ∂((π : Measure (ProbabilityMeasure X)).bind K) := by
      rw [← Measure.snd_compProd, Measure.snd,
        MeasureTheory.integral_map_of_stronglyMeasurable measurable_snd hg.stronglyMeasurable]
    _ = ∫ x, g x ∂((π : Measure (ProbabilityMeasure X)).bind fun ν =>
          ((ProbabilityMeasure.pi (fun _ : J => ν) : ProbabilityMeasure (J → X)) :
            Measure (J → X))) := by
      rw [Measure.bind_congr_right (ae_of_all _ fun ν => (hK ν).symm)]
    _ = _ := rfl

/-- A candidate mixing law satisfying all mixed-product identities has the prescribed
finite-dimensional marginals. -/
private theorem candidate_barycenter_finite_marginal {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (π : ProbabilityMeasure (ProbabilityMeasure X))
    (hMoment : ∀ (J : Finset ℕ) (f : J → X → ℝ),
      (∀ j, Measurable (f j)) → (∀ j, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) →
      (∫ ν, ∏ j, ∫ x, f j x ∂(ν : Measure X) ∂(π : Measure (ProbabilityMeasure X))) =
      ∫ x, ∏ j, f j (x j) ∂(P J : Measure (J → X)))
    (J : Finset ℕ) :
    (Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure X))).map J.restrict =
      (P J : Measure (J → X)) := by
  apply measure_eq_of_productIntegral_eq
  intro f hf hbound
  rw [deFinettiBarycenter_map_restrict]
  rw [← candidate_moment_eq_finite_product_bind π J f hf
    (fun j => ⟨1, fun x => hbound j x⟩)]
  exact hMoment J f hf (fun j => ⟨1, fun x => hbound j x⟩)

/-- The de Finetti mixing law is uniquely determined by all bounded mixed-product moments. -/
theorem existsUnique_mixingLaw_of_projectiveFamily_moments {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    (P : ∀ J : Finset ℕ, ProbabilityMeasure (J → X))
    (hP : ∀ (I J : Finset ℕ) (hJI : J ⊆ I),
      P J = ProbabilityMeasure.map (P I)
        (Finset.restrict₂ (π := fun _ : ℕ => X) hJI))
    (hExch : ∀ (σ : Equiv.Perm ℕ) (J : Finset ℕ),
      P (J.image σ) = ProbabilityMeasure.map (P J)
        (fun x i => x ((Equiv.imageFinset σ J).symm i))) :
    ∃! π : ProbabilityMeasure (ProbabilityMeasure X),
      ∀ (J : Finset ℕ) (f : J → X → ℝ),
        (∀ j, Measurable (f j)) → (∀ j, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) →
        (∫ ν, ∏ j, ∫ x, f j x ∂(ν : Measure X) ∂(π : Measure (ProbabilityMeasure X))) =
          ∫ x, ∏ j, f j (x j) ∂(P J : Measure (J → X)) := by
  let μ := (exists_fullyExchangeable_probabilityMeasure_of_projectiveFamily P hP hExch).choose
  let π₀ := (existsUnique_deFinettiMixingLaw_of_projectiveFamily P hP hExch).choose
  have hMarg :=
    (exists_fullyExchangeable_probabilityMeasure_of_projectiveFamily P hP hExch).choose_spec.1
  have hMix : (μ : Measure (ℕ → X)) =
      Measure.deFinettiBarycenter (π₀ : Measure (ProbabilityMeasure X)) :=
    (existsUnique_deFinettiMixingLaw_of_projectiveFamily P hP hExch).choose_spec.1
  refine ⟨π₀, ?_, ?_⟩
  · intro J f hf hbound
    exact finiteDimensional_moment_eq_mixed_integral P μ hMarg π₀ hMix J f hf hbound
  · intro π hMoment
    have hμproj : IsProjectiveLimit (μ : Measure (ℕ → X))
        (fun J => (P J : Measure (J → X))) := by
      intro J
      simpa only [ProbabilityMeasure.toMeasure_map] using congrArg
        (fun q : ProbabilityMeasure (J → X) => (q : Measure (J → X))) (hMarg J)
    have hνproj : IsProjectiveLimit
        (Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure X)))
        (fun J => (P J : Measure (J → X))) := by
      intro J
      exact candidate_barycenter_finite_marginal P π hMoment J
    have hPath : (μ : Measure (ℕ → X)) =
        Measure.deFinettiBarycenter (π : Measure (ProbabilityMeasure X)) := by
      exact hμproj.unique hνproj
    apply ProbabilityMeasure.toMeasure_injective
    apply TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq
    simpa only [Measure.deFinettiBarycenter_def] using hPath.symm.trans hMix


end PercLib.Probability
