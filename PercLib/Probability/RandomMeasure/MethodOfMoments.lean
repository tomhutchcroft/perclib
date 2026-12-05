/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.MeasureTheory.Measure.Prokhorov

/-! # Tightness and moments of random finite measures

Relative compactness of sample measures and Markov's inequality give tightness of the
random-measure laws. For Fourier moments, the first moment determines the intensity
characteristic function. Uniform mass-moment bounds then pass the higher Fourier
moments to weak limits, giving the method of moments under a determinacy hypothesis.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace PercLib.Probability.RandomMeasure

variable {E : Type*} [MeasurableSpace E]

section Tightness

variable [TopologicalSpace E] [T2Space E] [BorelSpace E]

/-- A bound on total mass together with vanishing bounds on mass outside compact sets
gives a relatively compact set of finite measures. -/
theorem isCompact_closure_mass_le_compl_le (C : ℝ≥0) {K : ℕ → Set E} {u : ℕ → ℝ≥0}
    (hK : ∀ j, IsCompact (K j)) (hu : Tendsto u atTop (𝓝 0)) :
    IsCompact (closure {μ : FiniteMeasure E |
      μ.mass ≤ C ∧ ∀ j, (μ : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞)}) := by
  refine TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le ?_ (fun _ h => h.1)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  have hlim : Tendsto (fun j => (u j : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_coe.tendsto 0).comp hu
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const hδ).exists
  refine ⟨K j, hK j, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hμ.2 j).trans hj.le

private theorem measure_ge_le_of_lintegral_le {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) {a b : ℝ≥0} (ha : a ≠ 0)
    (h : ∫⁻ x, f x ∂ρ ≤ (b : ℝ≥0∞) * (a : ℝ≥0∞)) :
    ρ {x | (a : ℝ≥0∞) ≤ f x} ≤ (b : ℝ≥0∞) := by
  have ha' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  exact (meas_ge_le_lintegral_div hf.aemeasurable ha' ENNReal.coe_ne_top).trans
    ((ENNReal.div_le_iff ha' ENNReal.coe_ne_top).2 h)

/-- Uniform bounds on mean total mass and mean mass outside compact sets yield tightness
of laws of random finite measures. -/
theorem isTightMeasureSet_of_uniform_lintegral_bounds {ι : Type*}
    (ρ : ι → ProbabilityMeasure (FiniteMeasure E)) (M : ℝ≥0)
    (hm : ∀ i, ∫⁻ μ : FiniteMeasure E, (μ : Measure E) univ ∂(ρ i : Measure _) ≤ M)
    (ht : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ i,
      ∫⁻ μ : FiniteMeasure E, (μ : Measure E) Kᶜ ∂(ρ i : Measure _) ≤
        (ε : ℝ≥0∞) * (ε : ℝ≥0∞)) :
    IsTightMeasureSet (range fun i => (ρ i : Measure (FiniteMeasure E))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδtop
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  let e : ℝ≥0 := δ.toNNReal / 2
  have he : 0 < e := half_pos (ENNReal.toNNReal_pos hδ.ne' hδtop)
  let C : ℝ≥0 := (M + 1) / e
  have hC : 0 < C := div_pos (by positivity) he
  have heC : e * C = M + 1 := by simp [C, mul_div_cancel₀ _ he.ne']
  have hδe : (e : ℝ≥0∞) + (e : ℝ≥0∞) = δ := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_toNNReal hδtop]
    congr 1
    exact add_halves _
  let u : ℕ → ℝ≥0 := fun j => e * (1 / 2 : ℝ≥0) ^ (j + 1)
  have hu_pos (j : ℕ) : 0 < u j := by dsimp [u]; positivity
  have hu : Tendsto u atTop (𝓝 0) := by
    have h : Tendsto (fun j : ℕ => (1 / 2 : ℝ≥0) ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [u] using h.const_mul e
  have hsum : ∑' j, (u j : ℝ≥0∞) = (e : ℝ≥0∞) := by
    simp only [u, ENNReal.coe_mul, ENNReal.coe_pow, one_div, ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
      ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one]
  choose K hK htail using fun j => ht (u j) (hu_pos j)
  let S : Set (FiniteMeasure E) :=
    {μ | μ.mass ≤ C ∧ ∀ j, (μ : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞)}
  let A : Set (FiniteMeasure E) := {μ | (C : ℝ≥0∞) ≤ (μ : Measure E) univ}
  let B : ℕ → Set (FiniteMeasure E) := fun j => {μ | (u j : ℝ≥0∞) ≤ (μ : Measure E) (K j)ᶜ}
  have hsub : (closure S)ᶜ ⊆ A ∪ ⋃ j, B j := by
    intro μ hμ
    have h : μ ∉ S := fun hin => hμ (subset_closure hin)
    change ¬ (μ.mass ≤ C ∧ ∀ j, (μ : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞)) at h
    by_cases hmass : μ.mass ≤ C
    · push Not at h
      obtain ⟨j, hj⟩ := h hmass
      exact Or.inr (mem_iUnion.2 ⟨j, hj.le⟩)
    · left
      change (C : ℝ≥0∞) ≤ (μ : Measure E) univ
      rw [← FiniteMeasure.ennreal_mass]
      exact_mod_cast (lt_of_not_ge hmass).le
  refine ⟨closure S, isCompact_closure_mass_le_compl_le C hK hu, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hA : (ρ i : Measure _) A ≤ (e : ℝ≥0∞) := by
    apply measure_ge_le_of_lintegral_le _ ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_subtype_coe) hC.ne'
    rw [← ENNReal.coe_mul, heC, ENNReal.coe_add, ENNReal.coe_one]
    exact (hm i).trans le_self_add
  have hB (j : ℕ) : (ρ i : Measure _) (B j) ≤ (u j : ℝ≥0∞) :=
    measure_ge_le_of_lintegral_le _ ((Measure.measurable_coe
      (hK j).isClosed.measurableSet.compl).comp measurable_subtype_coe) (hu_pos j).ne' (htail j i)
  calc
    (ρ i : Measure _) (closure S)ᶜ ≤ (ρ i : Measure _) (A ∪ ⋃ j, B j) := measure_mono hsub
    _ ≤ (ρ i : Measure _) A + ∑' j, (ρ i : Measure _) (B j) :=
      (measure_union_le A _).trans (add_le_add_right (measure_iUnion_le B) _)
    _ ≤ (e : ℝ≥0∞) + ∑' j, (u j : ℝ≥0∞) := add_le_add hA (tsum_le_tsum hB)
    _ = δ := by rw [hsum, hδe]


end Tightness

/-- The intensity measure evaluates a measurable set by averaging the sample masses. -/
theorem intensity_apply (ρ : ProbabilityMeasure (FiniteMeasure E))
    {s : Set E} (hs : MeasurableSet s) :
    ((ρ : Measure (FiniteMeasure E)).bind ((↑) : FiniteMeasure E → Measure E)) s =
      ∫⁻ μ : FiniteMeasure E, (μ : Measure E) s ∂(ρ : Measure _) :=
  Measure.bind_apply hs measurable_subtype_coe.aemeasurable

section Fourier

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

/-- The first Fourier moment is the characteristic function of the intensity measure,
provided the mean total mass is finite. -/
theorem charFun_intensity [InnerProductSpace ℝ V] (ρ : ProbabilityMeasure (FiniteMeasure V))
    (hρ : ∫⁻ μ : FiniteMeasure V, (μ : Measure V) univ ∂(ρ : Measure _) < ∞) (t : V) :
    charFun ((ρ : Measure _).bind ((↑) : FiniteMeasure V → Measure V)) t =
      ∫ μ : FiniteMeasure V, charFun (μ : Measure V) t ∂(ρ : Measure _) := by
  let m := (ρ : Measure _).bind ((↑) : FiniteMeasure V → Measure V)
  have : IsFiniteMeasure m := ⟨by
    simpa only [m, intensity_apply ρ MeasurableSet.univ] using hρ⟩
  simp only [charFun_eq_integral_innerProbChar]
  exact Measure.integral_bind measurable_subtype_coe.aemeasurable ((innerProbChar t).integrable m)

omit [BorelSpace V] in
private theorem addUnitAtom_mass (μ : FiniteMeasure V) :
    (μ + (diracProba (0 : V)).toFiniteMeasure).mass = μ.mass + 1 := by
  apply ENNReal.coe_injective
  rw [ENNReal.coe_add, FiniteMeasure.ennreal_mass,
    FiniteMeasure.ennreal_mass]
  rw [FiniteMeasure.toMeasure_add, add_apply]
  change (μ : Measure V) univ + Measure.dirac (0 : V) univ = _
  simp

omit [BorelSpace V] in
private theorem addUnitAtom_ne_zero (μ : FiniteMeasure V) :
    μ + (diracProba (0 : V)).toFiniteMeasure ≠ 0 :=
  (FiniteMeasure.mass_ne_zero_iff _).mp (by rw [addUnitAtom_mass]; positivity)

private theorem charFun_normalize_addUnitAtom [InnerProductSpace ℝ V]
    (μ : FiniteMeasure V) (t : V) :
    charFun ((μ + (diracProba (0 : V)).toFiniteMeasure).normalize : Measure V) t =
      (charFun (μ : Measure V) t + 1) / ((μ.mass : ℝ) + 1 : ℂ) := by
  rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ (addUnitAtom_ne_zero μ)]
  simp only [charFun_eq_integral_innerProbChar]
  rw [integral_smul_nnreal_measure, addUnitAtom_mass]
  change (↑((μ.mass + 1)⁻¹) : ℝ) • (∫ x, innerProbChar t x ∂((μ : Measure V) + Measure.dirac 0)) = _
  rw [integral_add_measure ((innerProbChar t).integrable _) ((innerProbChar t).integrable _),
    integral_dirac (fun x => innerProbChar t x) 0]
  simp [innerProbChar_apply, Complex.real_smul, div_eq_inv_mul, mul_add]

private theorem integral_addUnitAtom (μ : FiniteMeasure V) (f : V →ᵇ ℝ) :
    ∫ x, f x ∂((μ + (diracProba (0 : V)).toFiniteMeasure : FiniteMeasure V) : Measure V) =
      (∫ x, f x ∂(μ : Measure V)) + f 0 := by
  change ∫ x, f x ∂((μ : Measure V) + Measure.dirac 0) = _
  rw [integral_add_measure (f.integrable _) (f.integrable _), integral_dirac (fun x => f x) 0]

private theorem isInducing_massNormalize :
    let massNormalize := fun μ : FiniteMeasure V =>
      ((μ + (diracProba (0 : V)).toFiniteMeasure).mass,
        (μ + (diracProba (0 : V)).toFiniteMeasure).normalize)
    IsInducing massNormalize := by
  intro massNormalize
  let addAtom := fun μ : FiniteMeasure V => μ + (diracProba (0 : V)).toFiniteMeasure
  have hcont : Continuous addAtom :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.2 fun f => by
      simp only [addAtom, integral_addUnitAtom]
      exact (FiniteMeasure.continuous_integral_boundedContinuousFunction f).add_const _
  have hpair : Continuous massNormalize := by
    refine (FiniteMeasure.continuous_mass.comp hcont).prodMk ?_
    exact continuous_iff_continuousAt.2 fun μ =>
      FiniteMeasure.tendsto_normalize_of_tendsto (hcont.tendsto μ) (addUnitAtom_ne_zero μ)
  refine isInducing_iff_nhds.2 fun μ => le_antisymm (hpair.tendsto μ).le_comap ?_
  have ht : Tendsto massNormalize (comap massNormalize (𝓝 (massNormalize μ)))
      (𝓝 (massNormalize μ)) := tendsto_comap
  have hn : Tendsto addAtom (comap massNormalize (𝓝 (massNormalize μ))) (𝓝 (addAtom μ)) :=
    FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
      ((continuous_snd.tendsto _).comp ht) ((continuous_fst.tendsto _).comp ht)
  rw [← tendsto_id']
  refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_)
  have h := ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hn) f).sub_const (f 0)
  simpa only [id_eq, addAtom, integral_addUnitAtom, add_sub_cancel_right] using h

omit [BorelSpace V] in
private theorem measurable_massNormalize :
    let massNormalize := fun μ : FiniteMeasure V =>
      ((μ + (diracProba (0 : V)).toFiniteMeasure).mass,
        (μ + (diracProba (0 : V)).toFiniteMeasure).normalize)
    Measurable massNormalize := by
  intro massNormalize
  let addAtom := fun μ : FiniteMeasure V => μ + (diracProba (0 : V)).toFiniteMeasure
  have hmass : Measurable fun μ : FiniteMeasure V => (addAtom μ).mass := by
    have h : Measurable fun μ : FiniteMeasure V => ((addAtom μ).mass : ℝ≥0∞) := by
      simp only [FiniteMeasure.ennreal_mass]
      change Measurable fun μ : FiniteMeasure V =>
        ((μ : Measure V) + Measure.dirac 0 : Measure V) univ
      simp only [add_apply]
      exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).add_const _
    simpa only [ENNReal.toNNReal_coe] using h.ennreal_toNNReal
  refine hmass.prodMk (Measurable.subtype_mk ?_)
  rw [Measure.measurable_measure]
  intro s hs
  have heval (μ : FiniteMeasure V) : ((addAtom μ).normalize : Measure V) s =
      ((addAtom μ).mass : ℝ≥0∞)⁻¹ * ((μ : Measure V) s + Measure.dirac 0 s) := by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ (addUnitAtom_ne_zero μ)]
    change (↑((addAtom μ).mass⁻¹) : ℝ≥0∞) *
      (((μ : Measure V) + Measure.dirac 0 : Measure V) s) = _
    rw [ENNReal.coe_inv ((FiniteMeasure.mass_ne_zero_iff _).2 (addUnitAtom_ne_zero μ)),
      add_apply]
  change Measurable fun μ : FiniteMeasure V => ((addAtom μ).normalize : Measure V) s
  simp only [heval]
  exact hmass.coe_nnreal_ennreal.inv.mul
    (((Measure.measurable_coe hs).comp measurable_subtype_coe).add_const _)

/-- The Giry measurable structure on finite measures on a second-countable normed space
is the Borel measurable structure of weak convergence. -/
theorem finiteMeasure_borelSpace [SecondCountableTopology V] [StandardBorelSpace V] :
    BorelSpace (FiniteMeasure V) := by
  have hopens : OpensMeasurableSpace (FiniteMeasure V) := by
    refine ⟨MeasurableSpace.generateFrom_le fun s hs => ?_⟩
    obtain ⟨t, ht, rfl⟩ := (isInducing_massNormalize (V := V)).isOpen_iff.1 hs
    exact measurable_massNormalize ht.measurableSet
  refine ⟨le_antisymm ?_ hopens.borel_le⟩
  change MeasurableSpace.comap (fun μ : FiniteMeasure V => (μ : Measure V)) _ ≤ borel _
  rw [← measurable_iff_comap_le]
  let : MeasurableSpace (FiniteMeasure V) := borel (FiniteMeasure V)
  have : BorelSpace (FiniteMeasure V) := ⟨rfl⟩
  apply Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  · intro s hs
    exact UpperSemicontinuous.measurable (upperSemicontinuous_iff_limsup_le.2 fun μ =>
      FiniteMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hs)
  · simp only [← FiniteMeasure.ennreal_mass]
    exact (ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass).measurable

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A uniformly bounded sequence of finite measures with characteristic functions converging
pointwise to that of a finite measure is tight. Adding a unit atom before normalization
allows the original measures and the limit to have zero mass. -/
theorem isTightMeasureSet_of_tendsto_charFun {μ : ℕ → FiniteMeasure V} {ν : FiniteMeasure V}
    (C : ℝ≥0) (hm : ∀ n, (μ n).mass ≤ C)
    (h : ∀ t : V, Tendsto (fun n => charFun (μ n : Measure V) t) atTop
      (𝓝 (charFun (ν : Measure V) t))) :
    IsTightMeasureSet (range fun n => (μ n : Measure V)) := by
  have hmass : Tendsto (fun n => ((μ n).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
    simpa [measureReal_def, ← FiniteMeasure.ennreal_mass, Function.comp_def] using
      (Complex.continuous_re.tendsto _).comp (h 0)
  let addAtom := fun μ : FiniteMeasure V => μ + (diracProba (0 : V)).toFiniteMeasure
  have hnorm : ∀ t : V,
      Tendsto (fun n => charFun ((addAtom (μ n)).normalize : Measure V) t)
        atTop (𝓝 (charFun ((addAtom ν).normalize : Measure V) t)) := by
    intro t
    simp only [addAtom, charFun_normalize_addUnitAtom]
    exact ((h t).add_const 1).div (((Complex.continuous_ofReal.tendsto _).comp hmass).add_const 1)
      (by exact_mod_cast (show (ν.mass : ℝ) + 1 ≠ 0 by positivity))
  have ht := TauCeti.isTightMeasureSet_range_of_tendsto
    (ProbabilityMeasure.tendsto_of_tendsto_charFun hnorm)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  have hC : ((C : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hCtop : ((C : ℝ≥0∞) + 1) ≠ ∞ := by simp
  obtain ⟨K, hK, htail⟩ := ht _ (ENNReal.div_pos hε.ne' hCtop)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  have ha : (μ n : Measure V) ≤ (addAtom (μ n) : Measure V) := by
    intro s
    change (μ n : Measure V) s ≤ ((μ n : Measure V) + Measure.dirac 0 : Measure V) s
    simp
  calc
    (μ n : Measure V) Kᶜ ≤ (addAtom (μ n) : Measure V) Kᶜ := ha _
    _ = ((μ n).mass + 1 : ℝ≥0) *
        ((μ n + (diracProba (0 : V)).toFiniteMeasure).normalize : Measure V) Kᶜ := by
          nth_rw 1 [(addAtom (μ n)).self_eq_mass_smul_normalize]
          rw [FiniteMeasure.toMeasure_smul, smul_apply,
            ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
          simp only [addAtom, addUnitAtom_mass]
          rfl
    _ ≤ ((C : ℝ≥0∞) + 1) * (ε / ((C : ℝ≥0∞) + 1)) := by
      rw [ENNReal.coe_add, ENNReal.coe_one]
      exact mul_le_mul' (add_le_add (by exact_mod_cast hm n) le_rfl) (htail _ ⟨n, rfl⟩)
    _ = ε := ENNReal.mul_div_cancel hC hCtop

omit [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem enorm_charFun_zero (a : FiniteMeasure V) :
    ‖charFun (a : Measure V) (0 : V)‖ₑ = (a : Measure V) univ := by
  have hm : (a : Measure V) univ ≠ ∞ := measure_ne_top _ _
  rw [charFun_zero, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, measureReal_def,
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]

omit [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem integral_charFun_zero_of_infinite_mean (ρ : ProbabilityMeasure (FiniteMeasure V))
    (h : ¬ (∫⁻ a : FiniteMeasure V, (a : Measure V) univ ∂(ρ : Measure _)) < ∞) :
    ∫ a : FiniteMeasure V, charFun (a : Measure V) (0 : V) ∂(ρ : Measure _) = 0 := by
  apply integral_undef
  intro hInt
  apply h
  have hfinite := hInt.hasFiniteIntegral
  change (∫⁻ a : FiniteMeasure V, ‖charFun (a : Measure V) (0 : V)‖ₑ
    ∂(ρ : Measure _)) < ∞ at hfinite
  simp only [enorm_charFun_zero] at hfinite
  exact hfinite

/-- Pointwise convergence of the first Fourier moments and a uniform mean-mass bound
imply tightness of the intensities. If the candidate law has infinite mean mass, the
zero-frequency Bochner moment forces the approximating intensities to have vanishing mass. -/
theorem isTightMeasureSet_intensity_of_tendsto_fourierMoment
    {ρ : ℕ → ProbabilityMeasure (FiniteMeasure V)} {ρ₀ : ProbabilityMeasure (FiniteMeasure V)}
    (C : ℝ≥0)
    (hm : ∀ n, ∫⁻ μ : FiniteMeasure V, (μ : Measure V) univ ∂(ρ n : Measure _) ≤ C)
    (h : ∀ t : V,
      Tendsto (fun n => ∫ μ : FiniteMeasure V, charFun (μ : Measure V) t ∂(ρ n : Measure _))
        atTop (𝓝 (∫ μ : FiniteMeasure V, charFun (μ : Measure V) t ∂(ρ₀ : Measure _)))) :
    IsTightMeasureSet (range fun n =>
      (ρ n : Measure _).bind ((↑) : FiniteMeasure V → Measure V)) := by
  let intensity (r : ProbabilityMeasure (FiniteMeasure V)) :=
    (r : Measure _).bind ((↑) : FiniteMeasure V → Measure V)
  have hfin (n : ℕ) : IsFiniteMeasure (intensity (ρ n)) := ⟨by
    dsimp only [intensity]
    rw [intensity_apply _ MeasurableSet.univ]
    exact (hm n).trans_lt ENNReal.coe_lt_top⟩
  let μ (n : ℕ) : FiniteMeasure V := ⟨intensity (ρ n), hfin n⟩
  have hmass (n : ℕ) : (μ n).mass ≤ C := by
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass]
    change intensity (ρ n) univ ≤ C
    dsimp only [intensity]
    rw [intensity_apply _ MeasurableSet.univ]
    exact hm n
  have hchar (n : ℕ) (t : V) :
      charFun (μ n : Measure V) t =
        ∫ a : FiniteMeasure V, charFun (a : Measure V) t ∂(ρ n : Measure _) :=
    charFun_intensity (ρ n) ((hm n).trans_lt ENNReal.coe_lt_top) t
  change IsTightMeasureSet (range fun n => (μ n : Measure V))
  by_cases h₀ : (∫⁻ μ : FiniteMeasure V, (μ : Measure V) univ ∂(ρ₀ : Measure _)) < ∞
  · have hfinite : IsFiniteMeasure (intensity ρ₀) := ⟨by
      simpa only [intensity, intensity_apply _ MeasurableSet.univ] using h₀⟩
    let ν : FiniteMeasure V := ⟨intensity ρ₀, hfinite⟩
    have hv (t : V) : charFun (ν : Measure V) t =
        ∫ a : FiniteMeasure V, charFun (a : Measure V) t ∂(ρ₀ : Measure _) :=
      charFun_intensity ρ₀ h₀ t
    exact isTightMeasureSet_of_tendsto_charFun (μ := μ) (ν := ν) C hmass fun t => by
      simp only [hchar, hv]
      exact h t
  · have hz : Tendsto (fun n => charFun (μ n : Measure V) (0 : V)) atTop (𝓝 0) := by
      simpa only [hchar, integral_charFun_zero_of_infinite_mean ρ₀ h₀] using h 0
    have hmass₀ : Tendsto (fun n => (μ n : Measure V).real univ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, charFun_zero, Complex.ofReal_re, Complex.zero_re] using
        (Complex.continuous_re.tendsto 0).comp hz
    refine isTightMeasureSet_of_tendsto_charFun (μ := μ) (ν := 0) C hmass fun t => ?_
    rw [FiniteMeasure.toMeasure_zero, charFun_zero_measure]
    exact squeeze_zero_norm (fun n => norm_charFun_le (μ := (μ n : Measure V)) t) hmass₀

end Fourier

private theorem lintegral_mass_le_one_add_sq
    (ρ : ProbabilityMeasure (FiniteMeasure E)) :
    (∫⁻ μ : FiniteMeasure E, (μ : Measure E) univ ∂(ρ : Measure _)) ≤
      1 + ∫⁻ μ : FiniteMeasure E, ((μ : Measure E) univ) ^ 2 ∂(ρ : Measure _) := by
  have hmeas : Measurable fun μ : FiniteMeasure E => (μ : Measure E) univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe
  calc
    _ ≤ ∫⁻ μ : FiniteMeasure E, 1 + ((μ : Measure E) univ) ^ 2 ∂(ρ : Measure _) := by
      refine lintegral_mono fun μ => ?_
      let x := (μ : Measure E) univ
      change x ≤ 1 + x ^ 2
      rcases le_total x 1 with hx | hx
      · exact hx.trans le_self_add
      · rw [pow_two]
        exact (le_mul_of_one_le_left' hx).trans le_add_self
    _ = _ := by rw [lintegral_add_right _ (hmeas.pow_const 2)]; simp

section MomentLimit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [SecondCountableTopology V] [StandardBorelSpace V]

variable [BorelSpace (FiniteMeasure V)]

omit [SecondCountableTopology V] [StandardBorelSpace V] [BorelSpace (FiniteMeasure V)] in
private theorem continuous_fourierTest {k : ℕ} (w : Fin k → V) :
    Continuous fun μ : FiniteMeasure V => ∏ j, charFun (μ : Measure V) (w j) := by
  apply continuous_finsetProd
  intro j _
  refine continuous_iff_continuousAt.2 fun μ => ?_
  simp only [charFun_eq_integral_innerProbChar]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 tendsto_id
    (innerProbChar (w j))

omit [BorelSpace V] [SecondCountableTopology V] [StandardBorelSpace V] in
private theorem norm_fourierTest_le {k : ℕ} (w : Fin k → V) (μ : FiniteMeasure V) :
    ‖∏ j, charFun (μ : Measure V) (w j)‖ ≤ (μ.mass : ℝ) ^ k := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _ : Fin k, (μ.mass : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      simpa [measureReal_def, ← FiniteMeasure.ennreal_mass] using
        norm_charFun_le (μ := (μ : Measure V)) (w j)
    _ = _ := by simp

omit [InnerProductSpace ℝ V] [SecondCountableTopology V] [StandardBorelSpace V] in
private theorem integrable_of_norm_le_mass_pow
    {G : Type*} [NormedAddCommGroup G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G]
    {ρ : ProbabilityMeasure (FiniteMeasure V)} {f : FiniteMeasure V → G} {k : ℕ}
    (hf : Continuous f) (hle : ∀ μ, ‖f μ‖ ≤ (μ.mass : ℝ) ^ k)
    (hfin : ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ : Measure _) < ∞) :
    Integrable f (ρ : Measure _) := by
  refine ⟨hf.measurable.aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun μ => ?_).trans_lt hfin
  rw [← ofReal_norm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by simpa using hle μ)

omit [InnerProductSpace ℝ V] [SecondCountableTopology V] [StandardBorelSpace V] in
private theorem tendsto_real_integral_of_norm_le_mass_pow
    {ι : Type*} {L : Filter ι} {ρ : ι → ProbabilityMeasure (FiniteMeasure V)}
    {ρ₀ : ProbabilityMeasure (FiniteMeasure V)} {f : FiniteMeasure V → ℝ} {k : ℕ}
    (hρ : Tendsto ρ L (𝓝 ρ₀)) (hf : Continuous f)
    (hle : ∀ μ, ‖f μ‖ ≤ (μ.mass : ℝ) ^ k) {C : ℝ≥0}
    (hbound : ∀ i, ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ (k * 2)
      ∂(ρ i : Measure _) ≤ C)
    (hint : ∀ i, Integrable f (ρ i : Measure _)) (hint₀ : Integrable f (ρ₀ : Measure _)) :
    Tendsto (fun i => ∫ μ, f μ ∂(ρ i : Measure _)) L
      (𝓝 (∫ μ, f μ ∂(ρ₀ : Measure _))) := by
  have hpart (g : FiniteMeasure V → ℝ) (hg : Continuous g)
      (hgle : ∀ μ, g μ ≤ (μ.mass : ℝ) ^ k)
      (hgi : Integrable g (ρ₀ : Measure _)) :
      Tendsto (fun i => (∫⁻ μ, ENNReal.ofReal (g μ) ∂(ρ i : Measure _)).toReal) L
        (𝓝 (∫⁻ μ, ENNReal.ofReal (g μ) ∂(ρ₀ : Measure _)).toReal) := by
    have hweak : Tendsto (fun i => (ρ i).toFiniteMeasure) L (𝓝 ρ₀.toFiniteMeasure) :=
      (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hρ
    have hsq : ∀ i, ∫⁻ μ, (ENNReal.ofReal (g μ)) ^ 2 ∂(ρ i : Measure _) ≤ C := by
      intro i
      refine (lintegral_mono fun μ => ?_).trans (hbound i)
      rw [pow_mul]
      gcongr
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by simpa using hgle μ)
    have hpos := TauCeti.tendsto_lintegral_of_sq_bound (g := fun μ => (g μ).toNNReal)
      (continuous_real_toNNReal.comp hg) hweak (Eventually.of_forall hsq)
    have hfin : (∫⁻ μ, ENNReal.ofReal (g μ) ∂(ρ₀ : Measure _)) ≠ ∞ :=
      ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hgi.hasFiniteIntegral).ne
    exact (ENNReal.continuousAt_toReal hfin).tendsto.comp hpos
  have hpos := hpart f hf (fun μ => (Real.le_norm_self _).trans (hle μ)) hint₀
  have hneg := hpart (-f) hf.neg (fun μ => (neg_le_abs _).trans (hle μ)) hint₀.neg
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint _),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint₀]
  exact hpos.sub hneg

omit [InnerProductSpace ℝ V] [SecondCountableTopology V] [StandardBorelSpace V] in
private theorem lintegral_mass_pow_le_of_tendsto {ι : Type*} {L : Filter ι} [NeBot L]
    {ρ : ι → ProbabilityMeasure (FiniteMeasure V)} {ρ₀ : ProbabilityMeasure (FiniteMeasure V)}
    (hρ : Tendsto ρ L (𝓝 ρ₀)) (C : ℕ → ℝ≥0)
    (hC : ∀ k i, ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ i : Measure _) ≤ C k)
    (k : ℕ) :
    ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ₀ : Measure _) ≤ C k := by
  have hweak : Tendsto (fun i => (ρ i).toFiniteMeasure) L (𝓝 ρ₀.toFiniteMeasure) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hρ
  have hm : Continuous fun μ : FiniteMeasure V => μ.mass ^ k :=
    FiniteMeasure.continuous_mass.pow k
  have hsq : ∀ i, ∫⁻ μ : FiniteMeasure V, ((μ.mass ^ k : ℝ≥0) : ℝ≥0∞) ^ 2
      ∂(ρ i : Measure _) ≤ C (k * 2) := by
    intro i
    simpa only [ENNReal.coe_pow, ← pow_mul] using hC (k * 2) i
  have ht := TauCeti.tendsto_lintegral_of_sq_bound hm hweak (Eventually.of_forall hsq)
  have ht' : Tendsto
      (fun i => ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ i : Measure _)) L
      (𝓝 (∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ₀ : Measure _))) := by
    simpa only [ENNReal.coe_pow,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using ht
  exact isClosed_Iic.mem_of_tendsto ht' (Eventually.of_forall (hC k))

omit [SecondCountableTopology V] [StandardBorelSpace V] in
private theorem tendsto_fourierMoment_of_tendsto {ι : Type*} {L : Filter ι} [NeBot L]
    {ρ : ι → ProbabilityMeasure (FiniteMeasure V)} {ρ₀ : ProbabilityMeasure (FiniteMeasure V)}
    (hρ : Tendsto ρ L (𝓝 ρ₀)) (C : ℕ → ℝ≥0)
    (hC : ∀ k i, ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ i : Measure _) ≤ C k)
    {k : ℕ} (w : Fin k → V) :
    Tendsto (fun i => ∫ μ : FiniteMeasure V, ∏ j, charFun (μ : Measure V) (w j) ∂(ρ i : Measure _))
      L (𝓝 (∫ μ : FiniteMeasure V, ∏ j, charFun (μ : Measure V) (w j) ∂(ρ₀ : Measure _))) := by
  let f : FiniteMeasure V → ℂ := fun μ => ∏ j, charFun (μ : Measure V) (w j)
  have hf : Continuous f := continuous_fourierTest w
  have hle : ∀ μ, ‖f μ‖ ≤ (μ.mass : ℝ) ^ k := norm_fourierTest_le w
  have hρ₀ := lintegral_mass_pow_le_of_tendsto hρ C hC k
  have hint (i : ι) : Integrable f (ρ i : Measure _) :=
    integrable_of_norm_le_mass_pow hf hle ((hC k i).trans_lt ENNReal.coe_lt_top)
  have hint₀ : Integrable f (ρ₀ : Measure _) :=
    integrable_of_norm_le_mass_pow hf hle (hρ₀.trans_lt ENNReal.coe_lt_top)
  have hre := tendsto_real_integral_of_norm_le_mass_pow hρ (Complex.continuous_re.comp hf)
    (fun μ => (Complex.abs_re_le_norm (f μ)).trans (hle μ)) (hC (k * 2))
    (fun i => (hint i).re) hint₀.re
  have him := tendsto_real_integral_of_norm_le_mass_pow hρ (Complex.continuous_im.comp hf)
    (fun μ => (Complex.abs_im_le_norm (f μ)).trans (hle μ)) (hC (k * 2))
    (fun i => (hint i).im) hint₀.im
  change Tendsto (fun i => ∫ μ, f μ ∂(ρ i : Measure _)) L
    (𝓝 (∫ μ, f μ ∂(ρ₀ : Measure _)))
  simp_rw [← integral_re_add_im (hint _), ← integral_re_add_im hint₀]
  exact ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)

end MomentLimit

section MethodOfMoments

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The method of moments for random finite measures on a finite-dimensional real inner
product space. Uniform mass-moment bounds ensure uniform integrability of the Fourier
tests. Pointwise convergence of the Fourier moments is sufficient. -/
theorem tendsto_of_fourierMoment_tendsto
    {ρ : ℕ → ProbabilityMeasure (FiniteMeasure V)} {ρ₀ : ProbabilityMeasure (FiniteMeasure V)}
    (C : ℕ → ℝ≥0)
    (hC : ∀ k n, ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ n : Measure _) ≤ C k) :
    let moment := fun (r : ProbabilityMeasure (FiniteMeasure V)) (k : ℕ) (w : Fin k → V) =>
      ∫ μ : FiniteMeasure V, ∏ j, charFun (μ : Measure V) (w j) ∂(r : Measure _)
    (∀ r, (∀ k w, moment r k w = moment ρ₀ k w) → r = ρ₀) →
    (∀ k w, Tendsto (fun n => moment (ρ n) k w) atTop (𝓝 (moment ρ₀ k w))) →
    let : BorelSpace (FiniteMeasure V) := finiteMeasure_borelSpace
    Tendsto ρ atTop (𝓝 ρ₀) := by
  intro moment hdet h
  let : BorelSpace (FiniteMeasure V) := finiteMeasure_borelSpace
  have hmass (n : ℕ) :
      ∫⁻ μ : FiniteMeasure V, (μ : Measure V) univ ∂(ρ n : Measure _) ≤ (1 + C 2 : ℝ≥0) :=
    (lintegral_mass_le_one_add_sq (ρ n)).trans (by
      rw [ENNReal.coe_add, ENNReal.coe_one]
      exact add_le_add_right (by simpa only [← FiniteMeasure.ennreal_mass] using hC 2 n) _)
  have ht := isTightMeasureSet_intensity_of_tendsto_fourierMoment (1 + C 2) hmass fun t => by
    simpa only [moment, Fin.prod_univ_one] using h 1 (fun _ => t)
  have htight := isTightMeasureSet_of_uniform_lintegral_bounds ρ (1 + C 2) hmass fun ε hε => by
    have hε' : 0 < (ε : ℝ≥0∞) := by exact_mod_cast hε
    obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht
      ((ε : ℝ≥0∞) * ε) (ENNReal.mul_pos hε'.ne' hε'.ne')
    refine ⟨K, hK, fun n => ?_⟩
    rw [← intensity_apply _ hK.isClosed.measurableSet.compl]
    exact htail _ ⟨n, rfl⟩
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hcompact : IsCompact (closure (range ρ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using htight)
  obtain ⟨ρ', -, hρ' : Tendsto ρ (U : Filter ℕ) (𝓝 ρ')⟩ :=
    hcompact.ultrafilter_le_nhds (U.map ρ)
      (.trans (by simp) (monotone_principal subset_closure))
  suffices ρ' = ρ₀ by rwa [this] at hρ'
  exact hdet ρ' fun k w =>
    tendsto_nhds_unique (tendsto_fourierMoment_of_tendsto hρ' C hC w) ((h k w).mono_left hU)

/-- Locally uniform convergence of the Fourier moments gives weak convergence under the
uniform mass-moment bounds and the determinacy hypothesis. -/
theorem tendsto_of_fourierMoment_tendstoLocallyUniformly
    {ρ : ℕ → ProbabilityMeasure (FiniteMeasure V)} {ρ₀ : ProbabilityMeasure (FiniteMeasure V)}
    (C : ℕ → ℝ≥0)
    (hC : ∀ k n, ∫⁻ μ : FiniteMeasure V, (μ.mass : ℝ≥0∞) ^ k ∂(ρ n : Measure _) ≤ C k) :
    let moment := fun (r : ProbabilityMeasure (FiniteMeasure V)) (k : ℕ) (w : Fin k → V) =>
      ∫ μ : FiniteMeasure V, ∏ j, charFun (μ : Measure V) (w j) ∂(r : Measure _)
    (∀ r, (∀ k w, moment r k w = moment ρ₀ k w) → r = ρ₀) →
    (∀ k : ℕ, TendstoLocallyUniformly (fun n w => moment (ρ n) k w) (moment ρ₀ k) atTop) →
    let : BorelSpace (FiniteMeasure V) := finiteMeasure_borelSpace
    Tendsto ρ atTop (𝓝 ρ₀) := by
  intro moment hdet h
  exact tendsto_of_fourierMoment_tendsto C hC hdet fun k w =>
    (h k).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ w)

end MethodOfMoments

end PercLib.Probability.RandomMeasure
