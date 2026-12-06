/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

import PercLib.Probability.MomentDeterminacy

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

private theorem integrable_exp_abs_of_lintegral_pow_le_factorial {μ : Measure ℝ} {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hrC : r * C < 1)
    (h : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (|x| ^ n) ∂μ) ≤
      ENNReal.ofReal (C ^ n * n.factorial)) :
    Integrable (fun x => Real.exp (r * |x|)) μ := by
  have hcoef (n : ℕ) : 0 ≤ r ^ n / (n.factorial : ℝ) := by positivity
  have hexp (x : ℝ) : ENNReal.ofReal (Real.exp (r * |x|)) =
      ∑' n : ℕ, ENNReal.ofReal (r ^ n / (n.factorial : ℝ)) * ENNReal.ofReal (|x| ^ n) := by
    have hs : Summable (fun n : ℕ => (r * |x|) ^ n / (n.factorial : ℝ)) := by
      simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) (r * |x|))
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    change ENNReal.ofReal (∑' n : ℕ, (r * |x|) ^ n / (n.factorial : ℝ)) = _
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    apply tsum_congr
    intro n
    rw [← ENNReal.ofReal_mul (hcoef n), mul_pow, div_mul_eq_mul_div]
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp
  simp_rw [hexp]
  rw [lintegral_tsum (fun _ => by fun_prop)]
  have hs (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (r ^ n / (n.factorial : ℝ)) * ENNReal.ofReal (|x| ^ n) ∂μ) ≤
        ENNReal.ofReal ((r * C) ^ n) := by
    rw [lintegral_const_mul _ (by fun_prop)]
    calc
      _ ≤ ENNReal.ofReal (r ^ n / (n.factorial : ℝ)) *
          ENNReal.ofReal (C ^ n * n.factorial) := by gcongr; exact h n
      _ = _ := by
        rw [← ENNReal.ofReal_mul (hcoef n)]
        congr 1
        rw [mul_pow]
        field_simp
  have hsum : Summable (fun n : ℕ => (r * C) ^ n) :=
    summable_geometric_of_lt_one (mul_nonneg hr.le hC) hrC
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  exact ENNReal.ofReal_ne_top

open ProbabilityTheory in
/-- Factorial bounds on one-dimensional projections imply directional moment determinacy. -/
theorem Measure.ext_of_forall_dual_moment_eq_of_factorial
    {ι : Type*} [Finite ι] {μ ν : Measure (ι → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hb : ∀ L : StrongDual ℝ (ι → ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (|L x| ^ n) ∂μ) ≤ ENNReal.ofReal (C ^ n * n.factorial) ∧
      (∫⁻ x, ENNReal.ofReal (|L x| ^ n) ∂ν) ≤ ENNReal.ofReal (C ^ n * n.factorial))
    (h : ∀ (L : StrongDual ℝ (ι → ℝ)) (n : ℕ),
      (∫ x, (L x) ^ n ∂μ) = ∫ x, (L x) ^ n ∂ν) : μ = ν := by
  let _ := Fintype.ofFinite ι
  have nearZero (η : Measure (ι → ℝ)) (L : StrongDual ℝ (ι → ℝ)) {C : ℝ}
      (hC : 0 ≤ C) (hη : ∀ n : ℕ,
        (∫⁻ x, ENNReal.ofReal (|L x| ^ n) ∂η) ≤ ENNReal.ofReal (C ^ n * n.factorial)) :
      (0 : ℝ) ∈ interior (integrableExpSet id (η.map L)) := by
    let r := 1 / (C + 1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hrC : r * C < 1 := by
      dsimp [r]
      rw [div_mul_eq_mul_div, mul_comm (1 : ℝ), mul_one]
      exact (div_lt_one (by positivity)).2 (by linarith)
    apply PercLib.Probability.zero_mem_interior_integrableExpSet hr
    apply integrable_exp_abs_of_lintegral_pow_le_factorial hC hr hrC
    intro n
    rw [lintegral_map (by fun_prop) L.continuous.measurable]
    exact hη n
  apply Measure.ext_of_forall_dual_moment_eq_of_mgf_near_zero _ _ h
  · intro L
    obtain ⟨C, hC, hL⟩ := hb L
    exact nearZero μ L hC fun n => (hL n).1
  · intro L
    obtain ⟨C, hC, hL⟩ := hb L
    exact nearZero ν L hC fun n => (hL n).2


private theorem finiteMeasure_test_integral_measurable {E : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (f : E →ᵇ ℝ) :
    Measurable (fun μ : FiniteMeasure E => ∫ x, f x ∂(μ : Measure E)) := by
  have ht (g : E →ᵇ ℝ≥0) :
      Measurable (fun μ : FiniteMeasure E => ∫ x, (g x : ℝ) ∂(μ : Measure E)) := by
    simp_rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral g.measurable_coe_ennreal_comp).comp measurable_subtype_coe)
  have H (μ : FiniteMeasure E) := f.integral_eq_integral_nnrealPart_sub (μ := (μ : Measure E))
  simp_rw [H]
  exact (ht f.nnrealPart).sub (ht (-f).nnrealPart)

/-- Factorial bounds on total mass give determinacy from mixed test-function moments. -/
private theorem Measure.ext_of_forall_finiteMeasure_mixed_moments_eq_of_factorial
    {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ρ ρ' : Measure (FiniteMeasure E)} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ,
      (∫⁻ μ, ENNReal.ofReal (((μ : Measure E).real Set.univ) ^ n) ∂ρ) ≤
        ENNReal.ofReal (C ^ n * n.factorial) ∧
      (∫⁻ μ, ENNReal.ofReal (((μ : Measure E).real Set.univ) ^ n) ∂ρ') ≤
        ENNReal.ofReal (C ^ n * n.factorial))
    (h : ∀ (n : ℕ) (f : Fin n → E →ᵇ ℝ),
      (∫ μ, ∏ i, (∫ x, f i x ∂(μ : Measure E)) ∂ρ) =
      ∫ μ, ∏ i, (∫ x, f i x ∂(μ : Measure E)) ∂ρ') : ρ = ρ' := by
  classical
  apply Measure.ext_of_forall_map_finiteMeasure_integral_eq
  intro k f
  let ev : FiniteMeasure E → Fin k → ℝ := fun μ i =>
    ∫ x, f i x ∂(μ : Measure E)
  have hev : Measurable ev := Measurable.of_eval fun i =>
    finiteMeasure_test_integral_measurable (f i)
  have instρ : IsFiniteMeasure (ρ.map ev) := Measure.isFiniteMeasure_map _ _
  have instρ' : IsFiniteMeasure (ρ'.map ev) := Measure.isFiniteMeasure_map _ _
  change ρ.map ev = ρ'.map ev
  let g (L : StrongDual ℝ (Fin k → ℝ)) : E →ᵇ ℝ :=
    ∑ i, L (Pi.single i (1 : ℝ)) • f i
  have hg (L : StrongDual ℝ (Fin k → ℝ)) (μ : FiniteMeasure E) :
      L (ev μ) = ∫ x, g L x ∂(μ : Measure E) := by
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin k => ℝ) L (ev μ)]
    simp only [ContinuousLinearMap.comp_apply, g, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul]
      change L (Pi.single i (ev μ i)) = L (Pi.single i 1) * ev μ i
      have hs : Pi.single i (ev μ i) = ev μ i • (Pi.single i (1 : ℝ)) := by
        ext j
        by_cases hj : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne hj]
      rw [hs, map_smul]
      exact mul_comm _ _
    · intro i _
      exact ((f i).integrable (μ : Measure E)).const_mul _
  have hbound (η : Measure (FiniteMeasure E))
      (hη : ∀ n : ℕ,
        (∫⁻ μ, ENNReal.ofReal (((μ : Measure E).real Set.univ) ^ n) ∂η) ≤
          ENNReal.ofReal (C ^ n * n.factorial))
      (L : StrongDual ℝ (Fin k → ℝ)) (n : ℕ) :
      (∫⁻ x, ENNReal.ofReal (|L x| ^ n) ∂(η.map ev)) ≤
        ENNReal.ofReal ((‖g L‖ * C) ^ n * n.factorial) := by
    rw [lintegral_map (by fun_prop) hev]
    calc
      _ ≤ ∫⁻ μ, ENNReal.ofReal (‖g L‖ ^ n) *
          ENNReal.ofReal (((μ : Measure E).real Set.univ) ^ n) ∂η := by
        apply lintegral_mono
        intro μ
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, hg]
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_left₀ (abs_nonneg _)
        simpa [mul_comm, Real.norm_eq_abs] using
          (g L).norm_integral_le_mul_norm (μ : Measure E)
      _ ≤ _ := by
        have hm : Measurable fun μ : FiniteMeasure E => (μ : Measure E).real Set.univ :=
          ENNReal.measurable_toReal.comp
            ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe)
        have hm' : Measurable fun μ : FiniteMeasure E =>
            ENNReal.ofReal (((μ : Measure E).real Set.univ) ^ n) :=
          ENNReal.measurable_ofReal.comp (hm.pow_const n)
        rw [lintegral_const_mul _ hm']
        refine (by gcongr; exact hη n : _ ≤ ENNReal.ofReal (‖g L‖ ^ n) *
          ENNReal.ofReal (C ^ n * n.factorial)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]
  apply Measure.ext_of_forall_dual_moment_eq_of_factorial
  · intro L
    exact ⟨‖g L‖ * C, by positivity, fun n =>
      ⟨hbound ρ (fun j => (hb j).1) L n, hbound ρ' (fun j => (hb j).2) L n⟩⟩
  · intro L n
    rw [integral_map hev.aemeasurable (by fun_prop),
      integral_map hev.aemeasurable (by fun_prop)]
    simp_rw [hg]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h n (fun _ => g L)

/-- Explicit integrability of the real mass powers supplies the extended moment bounds.
The mixed moments of constant-one test functions transfer the bound to the second law. -/
theorem Measure.ext_of_forall_finiteMeasure_mixed_moments_eq_of_integrable_factorial
    {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {ρ ρ' : Measure (FiniteMeasure E)} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    {C : ℝ}
    (hint : ∀ n : ℕ, Integrable (fun μ : FiniteMeasure E ↦ ((μ : Measure E).real Set.univ) ^ n) ρ ∧
      Integrable (fun μ : FiniteMeasure E ↦ ((μ : Measure E).real Set.univ) ^ n) ρ')
    (hb : ∀ n : ℕ, (∫ μ, ((μ : Measure E).real Set.univ) ^ n ∂ρ) ≤ C ^ n * n.factorial)
    (h : ∀ (n : ℕ) (f : Fin n → E →ᵇ ℝ),
      (∫ μ, ∏ i, (∫ x, f i x ∂(μ : Measure E)) ∂ρ) =
      ∫ μ, ∏ i, (∫ x, f i x ∂(μ : Measure E)) ∂ρ') : ρ = ρ' := by
  have heq (n : ℕ) : (∫ μ, ((μ : Measure E).real Set.univ) ^ n ∂ρ) =
      ∫ μ, ((μ : Measure E).real Set.univ) ^ n ∂ρ' := by
    simpa [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul] using
      h n (fun _ ↦ BoundedContinuousFunction.const E (1 : ℝ))
  have hnonneg (n : ℕ) (μ : FiniteMeasure E) : 0 ≤ ((μ : Measure E).real Set.univ) ^ n :=
    pow_nonneg ENNReal.toReal_nonneg _
  have hC : 0 ≤ C := by
    have h₁ := (integral_nonneg (hnonneg 1)).trans (hb 1)
    simpa using h₁
  refine Measure.ext_of_forall_finiteMeasure_mixed_moments_eq_of_factorial hC (fun n ↦ ?_) h
  rw [← ofReal_integral_eq_lintegral_ofReal (hint n).1 (Filter.Eventually.of_forall (hnonneg n)),
    ← ofReal_integral_eq_lintegral_ofReal (hint n).2 (Filter.Eventually.of_forall (hnonneg n)),
    ← heq n]
  exact ⟨ENNReal.ofReal_le_ofReal (hb n), ENNReal.ofReal_le_ofReal (hb n)⟩

end MeasureTheory
