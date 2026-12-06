/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.LongRange.PowerLaw
public import PercLib.Percolation.Bond.Intensity.Defs
public import PercLib.Probability.Exploration.Transcript
public import PercLib.Probability.GhostAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Probability.Independence.CondExp

/-!
# Conditional probabilities of direct edges

Observing the complement of an injectively indexed finite block leaves its
independent Bernoulli law. This gives the conditional closed probability
and conditional open-edge count for observation-measurable selections.
On the lattice the unordered edge intensities include even displacement kernels
`J(y - x)` by `PercLib.Models.exists_sym2_kernel`.

## Main results

* `condExp_selected_edges` and `condExp_direct_cross_edges` give the conditional identities.
* `condExp_lattice_cross_edge_scale` gives the intensity, mean and probability bounds.
* `eventually_lattice_cross_edge_probability_bounds` extends them to all large radii.
* `direct_cross_edge_probability_regimes` gives the three large-radius regimes.
* `lattice_selected_cross_edge_probability_regimes` applies them to the selected bonds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set PercLib.Probability
open scoped ENNReal NNReal Topology

namespace PercLib.Percolation.Bond

variable {V K : Type*}

open Classical in
/-- Freezing a selection measurable outside a finite edge block leaves the product
law on the block. In particular, the expected count and all-closed probability
are given by sums of the selected marginal probabilities and intensities. -/
theorem condExp_selected_edges [Finite K] (e : K → Sym2 V) (he : Function.Injective e)
    (J : Sym2 V → ℝ≥0) (β : ℝ≥0) (X : Config V → Set K) :
    let Z := fun ω : Config V => (Subtype.val ⁻¹' ω : Set ↥((Set.range e)ᶜ))
    let m := MeasurableSpace.comap Z inferInstance
    let μ := law (intensityProfile J β)
    Measurable[m] X →
    (μ[{ω | {k | e k ∈ ω} ∩ X ω = ∅}.indicator (1 : Config V → ℝ) | m] =ᵐ[μ]
      fun ω => Real.exp (-(β : ℝ) * ∑ k ∈ (X ω).toFinite.toFinset, (J (e k) : ℝ))) ∧
    (μ[fun ω => ∑ k ∈ (X ω).toFinite.toFinset, {η : Config V | e k ∈ η}.indicator 1 ω | m] =ᵐ[μ]
      fun ω => ∑ k ∈ (X ω).toFinite.toFinset, (intensityProfile J β (e k) : ℝ)) := by
  classical
  let m₀ : MeasurableSpace (Config V) := inferInstance
  intro Z m μ hX
  let mAmbient : MeasurableSpace (Config V) := m₀
  let _ := Fintype.ofFinite K
  let Y (ω : Config V) : Set K := e ⁻¹' ω
  let q := intensityProfile J β
  let p : K → unitInterval := q ∘ e
  have hY : Measurable[m₀, inferInstance] Y := measurable_preimage_set e
  have hZ : Measurable[m₀, inferInstance] Z := measurable_preimage_set Subtype.val
  have hmap : μ.map Y = prodBernoulli p := prodBernoulli_map_preimage q he
  let T := Set.range e
  let f : K → T := fun k => ⟨e k, Set.mem_range_self k⟩
  have hIndep : Indep (MeasurableSpace.comap Y inferInstance) m μ := by
    let F (s : Set T) : Set K := f ⁻¹' s
    have h := (prodBernoulli_indepFun_blocks q T Tᶜ disjoint_compl_right).comp
      (show Measurable F from measurable_preimage_set f) (measurable_id (α := Set ↥(Tᶜ)))
    exact h
  have freeze (F : Set K × Set K → ℝ) (hF : Integrable (fun ω => F (X ω, Y ω)) μ) :
      μ[fun ω => F (X ω, Y ω) | m] =ᵐ[μ]
        fun ω => ∫ y, F (X ω, y) ∂prodBernoulli p := by
    rw [← hmap]
    exact TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hZ.comap_le hX hY hIndep
      (measurable_of_finite F).stronglyMeasurable hF
  let F₀ (s : Set K × Set K) : ℝ := {y | y ∩ s.1 = ∅}.indicator 1 s.2
  let F₁ (s : Set K × Set K) : ℝ :=
    ∑ k ∈ s.1.toFinite.toFinset, {y : Set K | k ∈ y}.indicator 1 s.2
  have hI (F : Set K × Set K → ℝ) : Integrable (fun ω => F (X ω, Y ω)) μ := by
    have hm : Measurable[m₀, inferInstance] (fun ω => (X ω, Y ω)) :=
      (hX.mono hZ.comap_le le_rfl).prodMk hY
    have hF : Measurable F := measurable_of_finite F
    apply (integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable).1
    exact Integrable.of_finite
  have hclosed (s : Set K) :
      (∫ y, F₀ (s, y) ∂prodBernoulli p) =
        Real.exp (-(β : ℝ) * ∑ k ∈ s.toFinite.toFinset, (J (e k) : ℝ)) := by
    let A : Set (Set K) := {y | y ∩ s = ∅}
    have hA : MeasurableSet A := A.toFinite.measurableSet
    change (∫ y, A.indicator (1 : Set K → ℝ) y ∂prodBernoulli p) = _
    rw [integral_indicator_one hA, measureReal_def]
    have h := prodBernoulli_inter_eq_empty_exp p s (β : ℝ) (fun k => (J (e k) : ℝ))
      ((hasSum_fintype _).summable) (fun _ => rfl)
    change prodBernoulli p A = _ at h
    rw [h, ENNReal.toReal_ofReal (Real.exp_nonneg _), tsum_fintype]
    congr 2
    exact (Finset.sum_subtype _ (fun _ => Set.Finite.mem_toFinset _) (fun k => (J (e k) : ℝ))).symm
  have hopen (s : Set K) :
      (∫ y, F₁ (s, y) ∂prodBernoulli p) =
        ∑ k ∈ s.toFinite.toFinset, (p k : ℝ) := by
    change (∫ y, ∑ k ∈ s.toFinite.toFinset, {z : Set K | k ∈ z}.indicator
      (1 : Set K → ℝ) y ∂prodBernoulli p) = _
    rw [integral_finsetSum (f := fun k => {z : Set K | k ∈ z}.indicator (1 : Set K → ℝ)) _
      (fun _ _ => Integrable.of_finite)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_one (measurableSet_mem k), measureReal_def]
    have hcoord : (prodBernoulli p).map (fun y : Set K => k ∈ y) =
        bernoulliMeasure True False (p k) := by
      rw [prodBernoulli_eq_map, Measure.map_map (measurable_set_mem k) measurable_setOfPred]
      exact Measure.infinitePi_map_eval _ k
    have hmem := congrArg (fun ν : Measure Prop => ν {True}) hcoord
    rw [Measure.map_apply (measurable_set_mem k) (measurableSet_singleton _)] at hmem
    rw [show {y : Set K | k ∈ y} = (fun y : Set K => k ∈ y) ⁻¹' {True} by ext y; simp,
      hmem, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
    simp
  have hc := (freeze F₀ (hI F₀)).trans (Eventually.of_forall fun ω => hclosed (X ω))
  have ho := (freeze F₁ (hI F₁)).trans (Eventually.of_forall fun ω => hopen (X ω))
  exact ⟨hc, ho⟩

/-- The unordered pairs between two disjoint sets have distinct coordinates. -/
theorem injective_cross_edges (U W : Finset V) (hUW : Disjoint U W) :
    Function.Injective (fun p : U × W => s((p.1 : V), (p.2 : V))) := by
  intro p q hp
  rcases Sym2.eq_iff.mp hp with h | h
  · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · exact (Finset.disjoint_left.mp hUW p.1.2 (h.1 ▸ q.2.2)).elim

/-- The count of open coordinates vanishes exactly when all selected coordinates are closed. -/
theorem selected_open_count_eq_zero_iff (e : K → Sym2 V) (F : Finset K) (ω : Config V) :
    (∑ k ∈ F, {η : Config V | e k ∈ η}.indicator (1 : Config V → ℝ) ω) = 0 ↔
      ∀ k ∈ F, e k ∉ ω := by
  classical
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
    by_cases hk : e k ∈ ω <;> simp [hk])]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  by_cases hk : e k ∈ ω <;> simp [hk]

open Classical in
/-- Conditional expectations for selections in disjoint finite sets in the bond model.
The observation reveals exactly the edges outside their unordered cross-edge block. -/
theorem condExp_direct_cross_edges (U W : Finset V) (hUW : Disjoint U W)
    (J : Sym2 V → ℝ≥0) (β : ℝ≥0) (A : Config V → Finset U) (B : Config V → Finset W) :
    let e := fun p : U × W => s((p.1 : V), (p.2 : V))
    let Z := fun ω : Config V => (Subtype.val ⁻¹' ω : Set ↥((Set.range e)ᶜ))
    let m := MeasurableSpace.comap Z inferInstance
    let μ := law (intensityProfile J β)
    Measurable[m] A → Measurable[m] B →
    (μ[{ω | ∀ p ∈ (A ω).product (B ω), e p ∉ ω}.indicator (1 : Config V → ℝ) | m] =ᵐ[μ]
      fun ω => Real.exp (-(β : ℝ) * ∑ p ∈ (A ω).product (B ω), (J (e p) : ℝ))) ∧
    (μ[fun ω => ∑ p ∈ (A ω).product (B ω), {η : Config V | e p ∈ η}.indicator 1 ω | m] =ᵐ[μ]
      fun ω => ∑ p ∈ (A ω).product (B ω), (intensityProfile J β (e p) : ℝ)) := by
  intro e Z m μ hA hB
  let X (ω : Config V) : Set (U × W) := (A ω).product (B ω)
  have hX : Measurable[m] X := by
    apply (measurable_set_iff).2
    intro p
    have h₁ : Measurable[m] fun ω => p.1 ∈ A ω :=
      (measurable_finset_mem _).comp hA
    have h₂ : Measurable[m] fun ω => p.2 ∈ B ω :=
      (measurable_finset_mem _).comp hB
    have heq : (fun ω => p ∈ X ω) = (fun ω => p.1 ∈ A ω ∧ p.2 ∈ B ω) := by
      funext ω
      exact propext Finset.mem_product
    rw [heq]
    exact h₁.and h₂
  have hXf (ω : Config V) : (X ω).toFinite.toFinset = (A ω).product (B ω) := by
    ext p
    exact Set.Finite.mem_toFinset _
  have hC : {ω : Config V | {p | e p ∈ ω} ∩ X ω = ∅} =
      {ω | ∀ p ∈ (A ω).product (B ω), e p ∉ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, X,
      Finset.mem_coe]
    tauto
  simpa only [hC, hXf] using condExp_selected_edges e (injective_cross_edges U W hUW) J β X hX

/-- Scalar comparison for the sums of cross intensities and marginal open probabilities.
The bound on a single edge puts its intensity in the range of the linear exponential estimate. -/
theorem cross_edge_sum_bounds {L M : Type*} (A : Finset L) (B : Finset M)
    (J : L × M → ℝ≥0) {β l u : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ p ∈ A.product B, l ≤ (J p : ℝ))
    (hu : ∀ p ∈ A.product B, (J p : ℝ) ≤ u) (hsmall : β * u ≤ 1) :
    let W := ∑ p ∈ A.product B, (J p : ℝ)
    let E := ∑ p ∈ A.product B, (1 - Real.exp (-β * J p))
    ((A.card : ℝ) * B.card) * l ≤ W ∧ W ≤ ((A.card : ℝ) * B.card) * u ∧
      β * W / 2 ≤ E ∧ E ≤ β * W := by
  intro W E
  have hcard : ((A.product B).card : ℝ) = (A.card : ℝ) * B.card := by
    exact_mod_cast (Finset.card_product (s := A) (t := B))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hl
  · rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hu
  · dsimp [W, E]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [neg_mul]
    exact half_le_one_sub_exp_neg_of_nonneg (mul_nonneg hβ (J p).coe_nonneg)
      ((mul_le_mul_of_nonneg_left (hu p hp) hβ).trans hsmall)
  · dsimp [W, E]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => by linarith [Real.add_one_le_exp (-β * J p)]

/-- Power-law comparison for separated pairs at one radius. The bounds apply to
any two selected finite sets with the stated cardinalities and distance bounds. -/
theorem separated_cross_edge_scale {L M : Type*} (A : Finset L) (B : Finset M)
    (J : L × M → ℝ≥0) (D : L × M → ℝ) (d : ℕ) {α R a b c C ρ M₀ β : ℝ}
    (hα : 0 < α) (hR : 1 ≤ R) (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hρM : ρ ≤ M₀) (hβ : 0 ≤ β)
    (hdist : ∀ p ∈ A.product B, a * R ≤ D p ∧ D p ≤ b * R)
    (htail : ∀ p ∈ A.product B, c * D p ^ (-(d : ℝ) - α) ≤ (J p : ℝ) ∧
      (J p : ℝ) ≤ C * D p ^ (-(d : ℝ) - α))
    (hA : ρ * R ^ d ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ M₀ * R ^ d)
    (hB : ρ * R ^ d ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ M₀ * R ^ d)
    (hsmall : β * (C * (a * R) ^ (-(d : ℝ) - α)) ≤ 1) :
    let W := ∑ p ∈ A.product B, (J p : ℝ)
    let E := ∑ p ∈ A.product B, (1 - Real.exp (-β * J p))
    let L := c * ρ ^ 2 * b ^ (-(d : ℝ) - α) * R ^ ((d : ℝ) - α)
    let U := C * M₀ ^ 2 * a ^ (-(d : ℝ) - α) * R ^ ((d : ℝ) - α)
    L ≤ W ∧ W ≤ U ∧ β * L / 2 ≤ E ∧ E ≤ β * U := by
  intro W E lo hi
  have hR' : 0 < R := by linarith
  have hb := ha.trans_le hab
  have ht : -(d : ℝ) - α ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hlo (p : L × M) (hp : p ∈ A.product B) :
      c * (b * R) ^ (-(d : ℝ) - α) ≤ (J p : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      ((mul_pos ha hR').trans_le (hdist p hp).1) (hdist p hp).2 ht) hc.le).trans (htail p hp).1
  have hhi (p : L × M) (hp : p ∈ A.product B) :
      (J p : ℝ) ≤ C * (a * R) ^ (-(d : ℝ) - α) :=
    (htail p hp).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos ha hR') (hdist p hp).1 ht) hC.le)
  obtain ⟨hWlo, hWhi, hElo, hEhi⟩ := cross_edge_sum_bounds A B J hβ hlo hhi hsmall
  have hscale (k q z : ℝ) (hz : 0 ≤ z) :
      ((q * R ^ d) * (q * R ^ d)) * (k * (z * R) ^ (-(d : ℝ) - α)) =
        k * q ^ 2 * z ^ (-(d : ℝ) - α) * R ^ ((d : ℝ) - α) := by
    rw [Real.mul_rpow hz hR'.le, ← Real.rpow_natCast]
    calc
      _ = (k * q ^ 2 * z ^ (-(d : ℝ) - α)) *
          (R ^ (d : ℝ) * R ^ (d : ℝ) * R ^ (-(d : ℝ) - α)) := by ring
      _ = _ := by rw [← Real.rpow_add hR', ← Real.rpow_add hR']; congr 2; ring
  have hlow : lo ≤ W := by
    dsimp [lo]
    rw [← hscale c ρ b hb.le]
    refine le_trans ?_ hWlo
    gcongr
    · exact hA.1
    · exact hB.1
  have hhigh : W ≤ hi := by
    dsimp [hi]
    rw [← hscale C M₀ a ha.le]
    refine hWhi.trans ?_
    have hM : 0 ≤ M₀ := hρ.le.trans hρM
    gcongr
    · exact hA.2
    · exact hB.2
  exact ⟨hlow, hhigh, (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hβ)
    (by norm_num)).trans hElo, hEhi.trans (mul_le_mul_of_nonneg_left hhigh hβ)⟩

/-- The far-tail threshold and the small intensity condition hold at all sufficiently
large radii, with a threshold depending on the input constants. -/
theorem eventually_separated_edge_tail (d : ℕ) {α a C β r₀ : ℝ}
    (hα : 0 < α) (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ r₀ ≤ a * R ∧
      β * (C * (a * R) ^ (-(d : ℝ) - α)) ≤ 1 := by
  have haR : Tendsto (fun R : ℝ => a * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).2 tendsto_id
  have hpow : Tendsto (fun R : ℝ => (a * R) ^ (-(d : ℝ) - α)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (show 0 < (d : ℝ) + α by positivity)).comp haR using 1
    · ext R
      simp only [Function.comp_apply]
      congr 1
      ring
  have hlow := hpow.const_mul C |>.const_mul β
  simp only [mul_zero] at hlow
  filter_upwards [eventually_ge_atTop (1 : ℝ), haR.eventually (eventually_ge_atTop r₀),
    hlow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with R hR hr hs
  exact ⟨hR, hr, hs.le⟩

/-- Deterministic bounds on a conditional closed probability give complementary
bounds for the conditional and unconditional open probabilities. -/
theorem condExp_complement_and_probability_bounds {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {D : Set Ω}
    (hD : MeasurableSet[m₀] D) {l u : ℝ}
    (h : ∀ᵐ ω ∂μ, l ≤ μ[D.indicator (1 : Ω → ℝ) | m] ω ∧
      μ[D.indicator (1 : Ω → ℝ) | m] ω ≤ u) :
    (∀ᵐ ω ∂μ, 1 - u ≤ μ[Dᶜ.indicator (1 : Ω → ℝ) | m] ω ∧
      μ[Dᶜ.indicator (1 : Ω → ℝ) | m] ω ≤ 1 - l) ∧
      1 - u ≤ μ.real Dᶜ ∧ μ.real Dᶜ ≤ 1 - l := by
  classical
  have hcomplement : Dᶜ.indicator (1 : Ω → ℝ) = 1 - D.indicator 1 := by
    funext ω
    by_cases hω : ω ∈ D <;> simp [hω]
  have hident : μ[Dᶜ.indicator (1 : Ω → ℝ) | m] =ᵐ[μ]
      1 - μ[D.indicator (1 : Ω → ℝ) | m] := by
    rw [hcomplement]
    have hOne : Integrable (1 : Ω → ℝ) μ := integrable_const 1
    have hconst : μ[(1 : Ω → ℝ) | m] = 1 := by
      change μ[(fun _ : Ω => (1 : ℝ)) | m] = fun _ => 1
      exact condExp_const (μ := μ) hm 1
    simpa only [hconst] using condExp_sub hOne (hOne.indicator hD) m
  have hcond : ∀ᵐ ω ∂μ, 1 - u ≤ μ[Dᶜ.indicator (1 : Ω → ℝ) | m] ω ∧
      μ[Dᶜ.indicator (1 : Ω → ℝ) | m] ω ≤ 1 - l := by
    filter_upwards [hident, h] with ω hi hb
    rw [hi]
    simp only [Pi.sub_apply, Pi.one_apply]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  refine ⟨hcond, ?_⟩
  have hmean := integral_condExp (μ := μ) (f := Dᶜ.indicator (1 : Ω → ℝ)) hm
  rw [integral_indicator_one hD.compl] at hmean
  rw [← hmean]
  constructor
  · simpa using integral_mono_ae (integrable_const (1 - u)) integrable_condExp
      (hcond.mono fun _ hw => hw.1)
  · simpa using integral_mono_ae integrable_condExp (integrable_const (1 - l))
      (hcond.mono fun _ hw => hw.2)

open Classical in
/-- Deterministic tail and bulk bounds give almost-sure conditional bounds and the
same probability envelope after averaging over the observations. All sums are
over the selected cross edges, even when the selected sets are random. -/
theorem condExp_lattice_cross_edge_scale {d : ℕ} (U W : Finset (Fin d → ℤ)) (hUW : Disjoint U W)
    (J : Sym2 (Fin d → ℤ) → ℝ≥0) (β : ℝ≥0)
    (A : Config (Fin d → ℤ) → Finset U) (B : Config (Fin d → ℤ) → Finset W)
    {α R a b c C ρ M r₀ : ℝ} (hα : 0 < α) (hR : 1 ≤ R)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hρM : ρ ≤ M)
    (hsep : ∀ x ∈ U, ∀ y ∈ W, a * R ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b * R)
    (htail : ∀ x y : Fin d → ℤ, r₀ ≤ ‖y - x‖ →
      c * ‖y - x‖ ^ (-(d : ℝ) - α) ≤ (J s(x, y) : ℝ) ∧
      (J s(x, y) : ℝ) ≤ C * ‖y - x‖ ^ (-(d : ℝ) - α))
    (hr₀ : r₀ ≤ a * R) (hsmall : (β : ℝ) * (C * (a * R) ^ (-(d : ℝ) - α)) ≤ 1) :
    let e := fun p : U × W => s((p.1 : Fin d → ℤ), (p.2 : Fin d → ℤ))
    let Z := fun ω : Config (Fin d → ℤ) => (Subtype.val ⁻¹' ω : Set ↥((Set.range e)ᶜ))
    let m := MeasurableSpace.comap Z inferInstance
    let μ := law (intensityProfile J β)
    let D := {ω | ∀ p ∈ (A ω).product (B ω), e p ∉ ω}
    let L := c * ρ ^ 2 * b ^ (-(d : ℝ) - α) * R ^ ((d : ℝ) - α)
    let H := C * M ^ 2 * a ^ (-(d : ℝ) - α) * R ^ ((d : ℝ) - α)
    let lo := Real.exp (-(β : ℝ) * H)
    let hi := Real.exp (-(β : ℝ) * L)
    Measurable[m] A → Measurable[m] B →
    (∀ᵐ ω ∂μ, ρ * R ^ d ≤ ((A ω).card : ℝ) ∧ ((A ω).card : ℝ) ≤ M * R ^ d ∧
      ρ * R ^ d ≤ ((B ω).card : ℝ) ∧ ((B ω).card : ℝ) ≤ M * R ^ d) →
    (∀ᵐ ω ∂μ,
      let mass := ∑ p ∈ (A ω).product (B ω), (J (e p) : ℝ)
      let countOpen := fun η => ∑ p ∈ (A η).product (B η),
        {ζ | e p ∈ ζ}.indicator (1 : Config (Fin d → ℤ) → ℝ) η
      L ≤ mass ∧ mass ≤ H ∧
      (β : ℝ) * L / 2 ≤ μ[countOpen | m] ω ∧ μ[countOpen | m] ω ≤ (β : ℝ) * H ∧
      lo ≤ μ[D.indicator (1 : Config (Fin d → ℤ) → ℝ) | m] ω ∧
      μ[D.indicator (1 : Config (Fin d → ℤ) → ℝ) | m] ω ≤ hi) ∧
    (∀ᵐ ω ∂μ, 1 - hi ≤ μ[Dᶜ.indicator (1 : Config (Fin d → ℤ) → ℝ) | m] ω ∧
      μ[Dᶜ.indicator (1 : Config (Fin d → ℤ) → ℝ) | m] ω ≤ 1 - lo) ∧
      1 - hi ≤ μ.real Dᶜ ∧ μ.real Dᶜ ≤ 1 - lo := by
  let m₀ : MeasurableSpace (Config (Fin d → ℤ)) := inferInstance
  intro e Z m μ D L H lo hi hA hB hcAB
  let mAmbient : MeasurableSpace (Config (Fin d → ℤ)) := m₀
  have hZ : Measurable[m₀, inferInstance] Z := measurable_preimage_set Subtype.val
  have hm : m ≤ m₀ := hZ.comap_le
  obtain ⟨hclosed, hopen⟩ := condExp_direct_cross_edges U W hUW J β A B hA hB
  have hD : MeasurableSet[m₀] D := by
    apply Measurable.setOf
    apply Measurable.forall
    intro p
    have ha' : Measurable[m₀, inferInstance] (fun ω => p.1 ∈ A ω) :=
      (measurable_finset_mem _).comp (hA.mono hm le_rfl)
    have hb' : Measurable[m₀, inferInstance] (fun ω => p.2 ∈ B ω) :=
      (measurable_finset_mem _).comp (hB.mono hm le_rfl)
    have he' : Measurable[m₀, inferInstance] (fun ω : Config (Fin d → ℤ) => e p ∉ ω) :=
      (measurable_set_mem _).not
    have hmem : (fun ω => p ∈ (A ω).product (B ω)) =
        (fun ω => p.1 ∈ A ω ∧ p.2 ∈ B ω) :=
      funext fun _ => propext Finset.mem_product
    have hp' : Measurable[m₀, inferInstance] fun ω => p ∈ (A ω).product (B ω) :=
      hmem.symm ▸ ha'.and hb'
    exact hp'.imp he'
  have hscale (ω : Config (Fin d → ℤ)) (hAB :
      ρ * R ^ d ≤ ((A ω).card : ℝ) ∧ ((A ω).card : ℝ) ≤ M * R ^ d ∧
      ρ * R ^ d ≤ ((B ω).card : ℝ) ∧ ((B ω).card : ℝ) ≤ M * R ^ d) :=
    separated_cross_edge_scale (A ω) (B ω) (J ∘ e)
      (fun p : U × W => ‖(p.2 : Fin d → ℤ) - (p.1 : Fin d → ℤ)‖)
      d hα hR ha hab hc hC hρ hρM β.coe_nonneg
      (fun p _ => hsep p.1 p.1.2 p.2 p.2.2)
      (fun p _ => htail p.1 p.2 (hr₀.trans (hsep p.1 p.1.2 p.2 p.2.2).1))
      ⟨hAB.1, hAB.2.1⟩ hAB.2.2 hsmall
  have hcloseBound : ∀ᵐ ω ∂μ,
      lo ≤ μ[D.indicator (1 : Config (Fin d → ℤ) → ℝ) | m] ω ∧
      μ[D.indicator (1 : Config (Fin d → ℤ) → ℝ) | m] ω ≤ hi := by
    filter_upwards [hcAB, hclosed] with ω hAB hclose
    have h := hscale ω hAB
    change μ[D.indicator (1 : Config (Fin d → ℤ) → ℝ) | m] ω =
      Real.exp (-(β : ℝ) * ∑ p ∈ (A ω).product (B ω), (J (e p) : ℝ)) at hclose
    rw [hclose]
    exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.2.1 (neg_nonpos.mpr β.coe_nonneg)),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr β.coe_nonneg))⟩
  refine ⟨?_, condExp_complement_and_probability_bounds hm hD hcloseBound⟩
  filter_upwards [hcAB, hopen, hcloseBound] with ω hAB hcount hbound
  have h := hscale ω hAB
  dsimp only
  rw [hcount]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hbound⟩

/-- The two exponential bounds give the three regimes for a conditional probability
`P` and its average `p`. Almost-sure uniformity here means that the same deterministic
bounds apply at each sufficiently large radius. In the lattice application the
exponent `s` is `d-α`. -/
theorem direct_cross_edge_probability_regimes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ℝ → Ω → ℝ) (p : ℝ → ℝ) {s k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (h : ∀ᶠ R in atTop,
      (∀ᵐ ω ∂μ, 1 - Real.exp (-k₁ * R ^ s) ≤ P R ω ∧ P R ω ≤ 1 - Real.exp (-k₂ * R ^ s)) ∧
      1 - Real.exp (-k₁ * R ^ s) ≤ p R ∧ p R ≤ 1 - Real.exp (-k₂ * R ^ s)) :
    (0 < s → Tendsto p atTop (𝓝 1) ∧ ∀ ε > 0, ∀ᶠ R in atTop,
      ∀ᵐ ω ∂μ, 1 - ε ≤ P R ω ∧ P R ω ≤ 1) ∧
    (s = 0 → ∃ l u : ℝ, 0 < l ∧ u < 1 ∧ ∀ᶠ R in atTop,
      (∀ᵐ ω ∂μ, l ≤ P R ω ∧ P R ω ≤ u) ∧ l ≤ p R ∧ p R ≤ u) ∧
    (s < 0 → ∀ᶠ R in atTop,
      (∀ᵐ ω ∂μ, k₁ * R ^ s / 2 ≤ P R ω ∧ P R ω ≤ k₂ * R ^ s) ∧
      k₁ * R ^ s / 2 ≤ p R ∧ p R ≤ k₂ * R ^ s) := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · have hdecay : Tendsto (fun R : ℝ => Real.exp (-k₁ * R ^ s)) atTop (𝓝 0) := by
      have hkneg : -k₁ < 0 := neg_lt_zero.mpr hk₁
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg hkneg).2 (tendsto_rpow_atTop hs))
    refine ⟨?_, fun ε hε => ?_⟩
    · have hlo := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdecay
      simp only [sub_zero] at hlo
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
        (h.mono fun _ hR => hR.2.1) ?_
      exact h.mono fun R hR => hR.2.2.trans (sub_le_self _ (Real.exp_pos _).le)
    · filter_upwards [h, hdecay.eventually (gt_mem_nhds hε)] with R hR hεR
      exact hR.1.mono fun _ hw => ⟨(sub_le_sub_left hεR.le _).trans hw.1,
        hw.2.trans (sub_le_self _ (Real.exp_pos _).le)⟩
  · subst s
    refine ⟨1 - Real.exp (-k₁), 1 - Real.exp (-k₂), ?_, ?_, ?_⟩
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk₁))
    · exact sub_lt_self _ (Real.exp_pos _)
    · simpa only [Real.rpow_zero, mul_one] using h
  · have hz : Tendsto (fun R : ℝ => R ^ s) atTop (𝓝 0) :=
      neg_neg s ▸ tendsto_rpow_neg_atTop (neg_pos.mpr hs)
    have hsmall := (hz.const_mul k₁).eventually (gt_mem_nhds (show k₁ * 0 < 1 by simp))
    filter_upwards [h, eventually_ge_atTop (0 : ℝ), hsmall] with R hR hnonneg hb
    have h₁ : k₁ * R ^ s / 2 ≤ 1 - Real.exp (-k₁ * R ^ s) := by
      rw [neg_mul]
      exact half_le_one_sub_exp_neg_of_nonneg
        (mul_nonneg hk₁.le (Real.rpow_nonneg hnonneg _)) hb.le
    have h₂ : 1 - Real.exp (-k₂ * R ^ s) ≤ k₂ * R ^ s := by
      linarith [Real.add_one_le_exp (-k₂ * R ^ s)]
    exact ⟨hR.1.mono fun _ hw => ⟨h₁.trans hw.1, hw.2.trans h₂⟩,
      h₁.trans hR.2.1, hR.2.2.trans h₂⟩

open Classical in
/-- The lattice probability envelope for a family of bulk selections. The hypotheses on
the selections need only hold at sufficiently large radii. Together with
`direct_cross_edge_probability_regimes`, the envelope gives the three regimes
at exponent `d-α` for the conditional and unconditional probabilities. -/
theorem eventually_lattice_cross_edge_probability_bounds {d : ℕ}
    (U W : ℝ → Finset (Fin d → ℤ)) (J : Sym2 (Fin d → ℤ) → ℝ≥0) (β : ℝ≥0)
    (A : ∀ R, Config (Fin d → ℤ) → Finset (U R))
    (B : ∀ R, Config (Fin d → ℤ) → Finset (W R))
    {α a b c C ρ M r₀ : ℝ} (hα : 0 < α)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hρM : ρ ≤ M)
    (htail : ∀ x y : Fin d → ℤ, r₀ ≤ ‖y - x‖ →
      c * ‖y - x‖ ^ (-(d : ℝ) - α) ≤ (J s(x, y) : ℝ) ∧
      (J s(x, y) : ℝ) ≤ C * ‖y - x‖ ^ (-(d : ℝ) - α)) :
    let e := fun R (p : U R × W R) => s((p.1 : Fin d → ℤ), (p.2 : Fin d → ℤ))
    let Z := fun R (ω : Config (Fin d → ℤ)) => (Subtype.val ⁻¹' ω : Set ↥((Set.range (e R))ᶜ))
    let m := fun R => MeasurableSpace.comap (Z R) inferInstance
    let μ := law (intensityProfile J β)
    let D := fun R => {ω | ∀ p ∈ (A R ω).product (B R ω), e R p ∉ ω}
    let k₁ := c * ρ ^ 2 * b ^ (-(d : ℝ) - α)
    let k₂ := C * M ^ 2 * a ^ (-(d : ℝ) - α)
    (∀ᶠ R in atTop, Disjoint (U R) (W R) ∧
      (∀ x ∈ U R, ∀ y ∈ W R, a * R ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b * R) ∧
      Measurable[m R] (A R) ∧ Measurable[m R] (B R) ∧
      (∀ᵐ ω ∂μ, ρ * R ^ d ≤ ((A R ω).card : ℝ) ∧ ((A R ω).card : ℝ) ≤ M * R ^ d ∧
        ρ * R ^ d ≤ ((B R ω).card : ℝ) ∧ ((B R ω).card : ℝ) ≤ M * R ^ d)) →
    ∀ᶠ R in atTop,
      let l := 1 - Real.exp (-((β : ℝ) * k₁) * R ^ ((d : ℝ) - α))
      let u := 1 - Real.exp (-((β : ℝ) * k₂) * R ^ ((d : ℝ) - α))
      (∀ᵐ ω ∂μ, l ≤ μ[(D R)ᶜ.indicator (1 : Config (Fin d → ℤ) → ℝ) | m R] ω ∧
        μ[(D R)ᶜ.indicator (1 : Config (Fin d → ℤ) → ℝ) | m R] ω ≤ u) ∧
        l ≤ μ.real (D R)ᶜ ∧ μ.real (D R)ᶜ ≤ u := by
  intro e Z m μ D k₁ k₂ h
  filter_upwards [h, eventually_separated_edge_tail d (β := β) (C := C) (r₀ := r₀) hα ha]
    with R hR hLarge
  obtain ⟨hdisj, hsep, hA, hB, hcard⟩ := hR
  obtain ⟨hR', hr₀, hs⟩ := hLarge
  have hBound := (condExp_lattice_cross_edge_scale (U R) (W R) hdisj J β (A R) (B R)
    hα hR' ha hab hc hC hρ hρM hsep htail hr₀ hs hA hB hcard).2
  simpa only [k₁, k₂, ← mul_assoc, neg_mul] using hBound

open Classical in
/-- The conditional and averaged probabilities of at least one open selected cross
bond obey the three regimes at the exponent `d - α`. For `α < d` the bounds on the
conditional probability hold almost surely at each sufficiently large radius. -/
theorem lattice_selected_cross_edge_probability_regimes {d : ℕ}
    (U W : ℝ → Finset (Fin d → ℤ)) (J : Sym2 (Fin d → ℤ) → ℝ≥0) (β : ℝ≥0) (hβ : 0 < β)
    (A : ∀ R, Config (Fin d → ℤ) → Finset (U R))
    (B : ∀ R, Config (Fin d → ℤ) → Finset (W R))
    {α a b c C ρ M r₀ : ℝ} (hα : 0 < α)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) (hρM : ρ ≤ M)
    (htail : ∀ x y : Fin d → ℤ, r₀ ≤ ‖y - x‖ →
      c * ‖y - x‖ ^ (-(d : ℝ) - α) ≤ (J s(x, y) : ℝ) ∧
      (J s(x, y) : ℝ) ≤ C * ‖y - x‖ ^ (-(d : ℝ) - α)) :
    let e := fun R (p : U R × W R) => s((p.1 : Fin d → ℤ), (p.2 : Fin d → ℤ))
    let Z := fun R (ω : Config (Fin d → ℤ)) => (Subtype.val ⁻¹' ω : Set ↥((Set.range (e R))ᶜ))
    let m := fun R => MeasurableSpace.comap (Z R) inferInstance
    let μ := law (intensityProfile J β)
    let D := fun R => {ω | ∀ p ∈ (A R ω).product (B R ω), e R p ∉ ω}
    let k₁ := c * ρ ^ 2 * b ^ (-(d : ℝ) - α)
    let k₂ := C * M ^ 2 * a ^ (-(d : ℝ) - α)
    let P := fun R ω => μ[(D R)ᶜ.indicator (1 : Config (Fin d → ℤ) → ℝ) | m R] ω
    let p := fun R => μ.real (D R)ᶜ
    (∀ᶠ R in atTop, Disjoint (U R) (W R) ∧
      (∀ x ∈ U R, ∀ y ∈ W R, a * R ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b * R) ∧
      Measurable[m R] (A R) ∧ Measurable[m R] (B R) ∧
      (∀ᵐ ω ∂μ, ρ * R ^ d ≤ ((A R ω).card : ℝ) ∧ ((A R ω).card : ℝ) ≤ M * R ^ d ∧
        ρ * R ^ d ≤ ((B R ω).card : ℝ) ∧ ((B R ω).card : ℝ) ≤ M * R ^ d)) →
    (α < d → Tendsto p atTop (𝓝 1) ∧ ∀ ε > 0, ∀ᶠ R in atTop,
      ∀ᵐ ω ∂μ, 1 - ε ≤ P R ω ∧ P R ω ≤ 1) ∧
    (α = d → ∃ l u : ℝ, 0 < l ∧ u < 1 ∧ ∀ᶠ R in atTop,
      (∀ᵐ ω ∂μ, l ≤ P R ω ∧ P R ω ≤ u) ∧ l ≤ p R ∧ p R ≤ u) ∧
    ((d : ℝ) < α → ∀ᶠ R in atTop,
      (∀ᵐ ω ∂μ, (β : ℝ) * k₁ * R ^ ((d : ℝ) - α) / 2 ≤ P R ω ∧
        P R ω ≤ (β : ℝ) * k₂ * R ^ ((d : ℝ) - α)) ∧
      (β : ℝ) * k₁ * R ^ ((d : ℝ) - α) / 2 ≤ p R ∧
      p R ≤ (β : ℝ) * k₂ * R ^ ((d : ℝ) - α)) := by
  intro e Z m μ D k₁ k₂ P p hsel
  have hb : 0 < b := ha.trans_le hab
  have hβ' : 0 < (β : ℝ) := by exact_mod_cast hβ
  have hk₁ : 0 < (β : ℝ) * k₁ := by
    dsimp only [k₁]
    positivity
  have h := eventually_lattice_cross_edge_probability_bounds U W J β A B
    hα ha hab hc hC hρ hρM htail hsel
  obtain ⟨hpos, hzero, hneg⟩ := direct_cross_edge_probability_regimes μ P p
    (s := (d : ℝ) - α) (k₁ := (β : ℝ) * k₁) (k₂ := (β : ℝ) * k₂) hk₁ h
  exact ⟨fun hαd => hpos (sub_pos.mpr hαd),
    fun hαd => hzero (sub_eq_zero.mpr hαd.symm), fun hαd => hneg (sub_neg.mpr hαd)⟩

end PercLib.Percolation.Bond
