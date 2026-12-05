/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Finite-dimensional laws of random finite measures

Finite-dimensional laws of integrals of bounded continuous functions determine
the law of a random finite measure. Thickened indicators recover closed-set
evaluations, which generate the evaluation σ-algebra on finite measures.

## Main results

* `finiteMeasure_measurableSpace_eq_comap_lintegral` identifies the generated σ-algebra.
* `Measure.ext_of_forall_map_finiteMeasure_lintegral_eq` gives the corresponding law
  extensionality.
* `Measure.ext_of_forall_map_finiteMeasure_integral_eq` gives the real-test form.
* `Measure.ext_of_forall_integral_pow_eq_of_mgf_near_zero` proves scalar determinacy.
* `Measure.ext_of_forall_dual_moment_eq_of_mgf_near_zero` gives directional determinacy.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MeasureTheory

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Bounded continuous nonnegative tests generate the Giry σ-algebra on finite measures. -/
theorem finiteMeasure_measurableSpace_eq_comap_lintegral :
    (inferInstance : MeasurableSpace (FiniteMeasure E)) =
      MeasurableSpace.comap
        (fun μ : FiniteMeasure E => fun f : E →ᵇ ℝ≥0 =>
          ∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure E)) inferInstance := by
  let e := fun μ : FiniteMeasure E => fun f : E →ᵇ ℝ≥0 =>
    ∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure E)
  have he : Measurable[FiniteMeasure.instMeasurableSpace] e :=
    Measurable.of_eval fun f =>
    (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp f.continuous.measurable)).comp
      measurable_subtype_coe
  let m : MeasurableSpace (FiniteMeasure E) := MeasurableSpace.comap e inferInstance
  have hm : Measurable[m] e := Measurable.of_comap_le le_rfl
  have hclosed (S : Set E) (hS : IsClosed S) :
      Measurable[m] (fun μ : FiniteMeasure E => (μ : Measure E) S) := by
    let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply ENNReal.measurable_of_tendsto
      (f := fun n μ => e μ (thickenedIndicator (hδ n) S))
      (fun n => (measurable_pi_apply (thickenedIndicator (hδ n) S : E →ᵇ ℝ≥0)).comp hm)
    exact tendsto_pi_nhds.2 fun μ =>
      tendsto_lintegral_thickenedIndicator_of_isClosed (μ : Measure E) hS hδ hlim
  have hco : Measurable[m] (fun μ : FiniteMeasure E => (μ : Measure E)) :=
    Measurable.measure_of_isPiSystem
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed hclosed (hclosed univ isClosed_univ)
  exact le_antisymm hco.comap_le he.comap_le

/-- Equality of all finite families of integral evaluations implies equality of laws. -/
theorem Measure.ext_of_forall_map_finiteMeasure_lintegral_eq
    {ρ ρ' : Measure (FiniteMeasure E)} [IsFiniteMeasure ρ]
    (h : ∀ I : Finset (E →ᵇ ℝ≥0),
      ρ.map (fun (μ : FiniteMeasure E) (f : I) => ∫⁻ x, (f.val x : ℝ≥0∞) ∂(μ : Measure E)) =
        ρ'.map (fun (μ : FiniteMeasure E) (f : I) => ∫⁻ x, (f.val x : ℝ≥0∞) ∂(μ : Measure E))) :
    ρ = ρ' := by
  let e := fun μ : FiniteMeasure E => fun f : E →ᵇ ℝ≥0 =>
    ∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure E)
  have hgen : (inferInstance : MeasurableSpace (FiniteMeasure E)) =
      MeasurableSpace.comap e inferInstance := finiteMeasure_measurableSpace_eq_comap_lintegral
  have he : Measurable e := Measurable.of_comap_le hgen.ge
  have hm : ρ.map e = ρ'.map e := by
    apply IsProjectiveLimit.unique (P := fun I => (ρ.map e).map I.restrict)
    · intro I
      rfl
    · intro I
      change (ρ'.map e).map I.restrict = (ρ.map e).map I.restrict
      simp only [Measure.map_map (Finset.measurable_restrict I) he]
      exact (h I).symm
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap e inferInstance] S := hgen ▸ hS
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS'
  simpa only [Measure.map_apply he hT] using congrArg (fun q => q T) hm

/-- Finite families of real bounded continuous test integrals determine the law. -/
theorem Measure.ext_of_forall_map_finiteMeasure_integral_eq
    {ρ ρ' : Measure (FiniteMeasure E)} [IsFiniteMeasure ρ]
    (h : ∀ (n : ℕ) (f : Fin n → E →ᵇ ℝ),
      ρ.map (fun (μ : FiniteMeasure E) i => ∫ x, f i x ∂(μ : Measure E)) =
        ρ'.map (fun (μ : FiniteMeasure E) i => ∫ x, f i x ∂(μ : Measure E))) :
    ρ = ρ' := by
  apply Measure.ext_of_forall_map_finiteMeasure_lintegral_eq
  intro I
  let e := I.equivFin
  let g : Fin I.card → E →ᵇ ℝ := fun i =>
    BoundedContinuousFunction.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
      (e.symm i).val
  let eval : FiniteMeasure E → Fin I.card → ℝ := fun μ i =>
    ∫ x, g i x ∂(μ : Measure E)
  let Φ : (Fin I.card → ℝ) → I → ℝ≥0∞ := fun v i => ENNReal.ofReal (v (e i))
  have hΦ : Measurable Φ := Measurable.of_eval fun _ =>
    ENNReal.measurable_ofReal.comp (measurable_pi_apply _)
  have h_eval : ∀ (μ : FiniteMeasure E) i,
      eval μ i = (∫⁻ x, ((e.symm i).val x : ℝ≥0∞) ∂(μ : Measure E)).toReal := by
    intro μ i
    exact (BoundedContinuousFunction.toReal_lintegral_coe_eq_integral
      (e.symm i).val (μ : Measure E)).symm
  have hev : Measurable eval := Measurable.of_eval fun i => by
    simp_rw [h_eval]
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (e.symm i).val.measurable_coe_ennreal_comp).comp
        measurable_subtype_coe)
  have hcomp : Φ ∘ eval =
      fun (μ : FiniteMeasure E) (f : I) =>
        ∫⁻ x, (f.val x : ℝ≥0∞) ∂(μ : Measure E) := by
    funext μ i
    simp only [Function.comp_apply, Φ, h_eval, Equiv.symm_apply_apply]
    exact ENNReal.ofReal_toReal
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (μ : Measure E) i.val).ne
  have hh : ρ.map eval = ρ'.map eval := h _ g
  have hh' := congrArg (fun η : Measure (Fin I.card → ℝ) => η.map Φ) hh
  change (ρ.map eval).map Φ = (ρ'.map eval).map Φ at hh'
  simpa only [Measure.map_map hΦ hev, hcomp] using hh'

open ProbabilityTheory

/-- Equal scalar moments determine the law when both real moment-generating functions
are finite in a neighborhood of zero. The common complex strip contains the entire
imaginary axis. -/
theorem Measure.ext_of_forall_integral_pow_eq_of_mgf_near_zero
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (h : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  let U : Set ℂ := {z | z.re ∈ interior (integrableExpSet id μ) ∩
    interior (integrableExpSet id ν)}
  have hU : IsPreconnected U :=
    ((convex_integrableExpSet.interior.inter convex_integrableExpSet.interior).linear_preimage
      Complex.reLm).isPreconnected
  have hz : (0 : ℂ) ∈ U := by simp [U, hμ, hν]
  have ha : AnalyticOnNhd ℂ (complexMGF id μ) U :=
    analyticOnNhd_complexMGF.mono fun _ hz' => hz'.1
  have hb : AnalyticOnNhd ℂ (complexMGF id ν) U :=
    analyticOnNhd_complexMGF.mono fun _ hz' => hz'.2
  have hder (n : ℕ) :
      iteratedDeriv n (complexMGF id μ) 0 = iteratedDeriv n (complexMGF id ν) 0 := by
    rw [iteratedDeriv_complexMGF (by simpa using hμ),
      iteratedDeriv_complexMGF (by simpa using hν)]
    simp only [zero_mul, Complex.exp_zero, mul_one, id_eq, ← Complex.ofReal_pow,
      integral_complex_ofReal, h n]
  have hs := (ha 0 hz).hasFPowerSeriesAt
  have ht := (hb 0 hz).hasFPowerSeriesAt
  simp only [hder] at hs
  have he := hs.sub ht
  rw [sub_self] at he
  have heq : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν :=
    he.eventually_eq_zero.mono fun z hz' => sub_eq_zero.mp hz'
  have hall := ha.eqOn_of_preconnected_of_eventuallyEq hb hU hz heq
  apply Measure.ext_of_charFun
  funext t
  have htU : (t : ℂ) * Complex.I ∈ U := by simp [U, hμ, hν]
  simpa only [complexMGF_id_mul_I] using hall htU

/-- Directional moments determine a finite-dimensional law when each directional
pushforward has a moment-generating function finite in a neighborhood of zero. -/
theorem Measure.ext_of_forall_dual_moment_eq_of_mgf_near_zero
    {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ L : StrongDual ℝ (ι → ℝ),
      (0 : ℝ) ∈ interior (integrableExpSet id (μ.map L)))
    (hν : ∀ L : StrongDual ℝ (ι → ℝ),
      (0 : ℝ) ∈ interior (integrableExpSet id (ν.map L)))
    (h : ∀ (L : StrongDual ℝ (ι → ℝ)) (n : ℕ),
      (∫ x, (L x) ^ n ∂μ) = ∫ x, (L x) ^ n ∂ν) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  congr 1
  apply Measure.ext_of_forall_integral_pow_eq_of_mgf_near_zero (hμ L) (hν L)
  intro n
  rw [integral_map L.continuous.aemeasurable (by fun_prop),
    integral_map L.continuous.aemeasurable (by fun_prop)]
  exact h L n

end MeasureTheory
