/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-! # Rooted cluster-law continuity for summable intensity rows

The finite cluster atoms are continuous in the intensity parameter. Their sum gives
upper semicontinuity of the infinite-cluster probability. At a parameter where the
root cluster is almost surely finite, finitely many atoms give a uniform estimate
on the difference of probabilities of all measurable rooted-cluster events.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PercLib.Percolation.Bond

variable {V : Type*} [Countable V]

/-- For summable off-diagonal intensity rows, the probability of each prescribed finite
rooted cluster is continuous, including at the zero parameter. -/
theorem continuous_law_intensity_cluster_eq (J : Sym2 V → ℝ≥0)
    (hJ : ∀ u, Summable fun v : {v : V // v ≠ u} => (J s(u, (v : V)) : ℝ))
    (C : Finset V) {o : V} (ho : o ∈ C) :
    Continuous fun β : ℝ≥0 => law (intensityProfile J β) {ω | cluster ω o = (C : Set V)} := by
  classical
  let e : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} ≃
      ↥(C : Set V) × ↥((C : Set V)ᶜ) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨((p.1 : V), (p.2 : V)), p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : ↥(C : Set V) × ↥((C : Set V)ᶜ) → ℝ := fun p => J s(p.1, p.2)
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (fun _ => NNReal.coe_nonneg _)).2
    refine ⟨fun u => ?_, Summable.of_finite⟩
    let g : ((C : Set V)ᶜ : Set V) → {v : V // v ≠ (u : V)} :=
      fun v => ⟨v, fun hv => v.2 (hv ▸ u.2)⟩
    exact (hJ u).comp_injective (show Function.Injective g from
      fun _ _ h => Subtype.ext (congrArg (fun z : {v : V // v ≠ (u : V)} => (z : V)) h))
  have hsum : Summable fun p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} =>
      (J s(p.1.1, p.1.2) : ℝ) := e.summable_iff.mpr hf
  obtain ⟨F, hF, hreal, -⟩ := exists_differentiable_clusterProbability J C ho hsum
  have heq (β : ℝ≥0) : law (intensityProfile J β) {ω | cluster ω o = (C : Set V)} =
      ENNReal.ofReal (F (β : ℝ)).re := by
    rw [hreal β, Complex.ofReal_re, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simpa only [heq, Function.comp_def] using ENNReal.continuous_ofReal.comp
    (Complex.continuous_re.comp
      (hF.continuous.comp (Complex.continuous_ofReal.comp NNReal.continuous_coe)))

omit [Countable V] in
private theorem finite_cluster_eq_iUnion (o : V) :
    {ω : Config V | (cluster ω o).Finite} =
      ⋃ C : {C : Finset V // o ∈ C}, {ω | cluster ω o = (C.1 : Set V)} := by
  classical
  ext ω
  constructor
  · intro hω
    have hfin : (cluster ω o).Finite := hω
    have ho : o ∈ cluster ω o := SimpleGraph.Reachable.refl o
    exact mem_iUnion.2 ⟨⟨hfin.toFinset, hfin.mem_toFinset.2 ho⟩, hfin.coe_toFinset.symm⟩
  · intro hω
    obtain ⟨C, hC⟩ := mem_iUnion.1 hω
    change (cluster ω o).Finite
    rw [show cluster ω o = (C.1 : Set V) from hC]
    exact C.1.finite_toSet

omit [Countable V] in
private theorem pairwiseDisjoint_cluster_eq (o : V) :
    Pairwise fun C D : {C : Finset V // o ∈ C} =>
      Disjoint ({ω | cluster ω o = (C.1 : Set V)} : Set (Config V))
        {ω | cluster ω o = (D.1 : Set V)} := by
  intro C D hne
  exact disjoint_left.2 fun _ hC hD => hne (Subtype.ext (Finset.coe_injective (hC.symm.trans hD)))

private theorem law_finite_cluster_eq_tsum (q : Sym2 V → unitInterval) (o : V) :
    law q {ω | (cluster ω o).Finite} =
      ∑' C : {C : Finset V // o ∈ C}, law q {ω | cluster ω o = (C.1 : Set V)} := by
  rw [finite_cluster_eq_iUnion o, measure_iUnion (pairwiseDisjoint_cluster_eq o)
    (fun C => measurableSet_cluster_eq_finset o C.1 C.2)]

/-- The probability that the root is in an infinite cluster is upper semicontinuous in
the intensity parameter. -/
theorem upperSemicontinuous_law_intensity_cluster_infinite (J : Sym2 V → ℝ≥0)
    (hJ : ∀ u, Summable fun v : {v : V // v ≠ u} => (J s(u, (v : V)) : ℝ)) (o : V) :
    UpperSemicontinuous fun β : ℝ≥0 => law (intensityProfile J β) {ω | (cluster ω o).Infinite} := by
  have hfinite : LowerSemicontinuous fun β : ℝ≥0 =>
      law (intensityProfile J β) {ω | (cluster ω o).Finite} := by
    simp only [law_finite_cluster_eq_tsum]
    exact lowerSemicontinuous_tsum fun C =>
      (continuous_law_intensity_cluster_eq J hJ C.1 C.2).lowerSemicontinuous
  have hcompl (β : ℝ≥0) : law (intensityProfile J β) {ω | (cluster ω o).Infinite} =
      1 - law (intensityProfile J β) {ω | (cluster ω o).Finite} := by
    have hm : MeasurableSet {ω : Config V | (cluster ω o).Finite} := by
      simpa only [Set.Infinite, compl_ofPred, not_not] using
        (measurableSet_cluster_infinite o).compl
    exact prob_compl_eq_one_sub hm
  simpa only [hcompl, Function.comp_def] using
    (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp_lowerSemicontinuous_antitone
      hfinite (fun _ _ h => tsub_le_tsub_left h 1)

/-- The infinite-cluster probability is right-continuous on the nonnegative parameters. -/
theorem continuousWithinAt_law_intensity_cluster_infinite_Ici (J : Sym2 V → ℝ≥0)
    (hJ : ∀ u, Summable fun v : {v : V // v ≠ u} => (J s(u, (v : V)) : ℝ))
    (o : V) (b : ℝ≥0) :
    ContinuousWithinAt (fun β : ℝ≥0 => law (intensityProfile J β) {ω | (cluster ω o).Infinite})
      (Ici b) b := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun c hc => ?_⟩
  · exact eventually_nhdsWithin_of_forall fun β hβ =>
      ha.trans_le (law_cluster_infinite_mono (intensityProfile_mono J hβ) o)
  · exact nhdsWithin_le_nhds (upperSemicontinuous_law_intensity_cluster_infinite J hJ o b c hc)

/-- At a nonpercolating parameter, the rooted cluster laws converge in total variation,
expressed uniformly over all measurable events of the rooted vertex set. -/
theorem eventually_uniform_law_intensity_cluster_event (J : Sym2 V → ℝ≥0)
    (hJ : ∀ u, Summable fun v : {v : V // v ≠ u} => (J s(u, (v : V)) : ℝ))
    (o : V) (b : ℝ≥0) (hb : law (intensityProfile J b) {ω | (cluster ω o).Infinite} = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in 𝓝 b, ∀ D : Set (Set V), MeasurableSet D →
      |(law (intensityProfile J β)).real {ω | cluster ω o ∈ D} -
        (law (intensityProfile J b)).real {ω | cluster ω o ∈ D}| < ε := by
  classical
  let I := {C : Finset V // o ∈ C}
  let E : I → Set (Config V) := fun C => {ω | cluster ω o = (C.1 : Set V)}
  let μ : ℝ≥0 → Measure (Config V) := fun β => law (intensityProfile J β)
  have hμ (β : ℝ≥0) : IsProbabilityMeasure (μ β) := inferInstanceAs
    (IsProbabilityMeasure (law (intensityProfile J β)))
  have hEm (C : I) : MeasurableSet (E C) := measurableSet_cluster_eq_finset o C.1 C.2
  have hEd : Pairwise (fun C D => Disjoint (E C) (E D)) := pairwiseDisjoint_cluster_eq o
  have hfin : μ b {ω | (cluster ω o).Finite} = 1 := by
    have h := prob_compl_eq_one_sub (μ := μ b) (measurableSet_cluster_infinite o)
    rw [show μ b {ω | (cluster ω o).Infinite} = 0 from hb, tsub_zero] at h
    simpa only [Set.Infinite, compl_ofPred, not_not] using h
  have htsum : ∑' C, (μ b).real (E C) = 1 := by
    simp only [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq (fun C => measure_ne_top (μ b) (E C))]
    change (∑' C : I, μ b (E C)).toReal = 1
    rw [← law_finite_cluster_eq_tsum (intensityProfile J b) o, hfin, ENNReal.toReal_one]
  have hsummable : Summable fun C => (μ b).real (E C) :=
    (summable_real_clusterMass_and_size_le (intensityProfile J b) o).1
  obtain ⟨s, hs⟩ : ∃ s : Finset I, 1 - ε / 2 < ∑ C ∈ s, (μ b).real (E C) := by
    have ht : Tendsto (fun s : Finset I => ∑ C ∈ s, (μ b).real (E C)) atTop (𝓝 1) :=
      htsum ▸ hsummable.hasSum
    exact (ht.eventually_const_lt (by linarith)).exists
  have hunion (x : ℝ≥0) (t : Finset I) :
      (μ x).real (⋃ C ∈ t, E C) = ∑ C ∈ t, (μ x).real (E C) :=
    measureReal_biUnion_finset (fun _ _ _ _ h => hEd h) (fun C _ => hEm C)
      (fun C _ => measure_ne_top (μ x) (E C))
  let A : Set (Config V) := ⋃ C ∈ s, E C
  have hA : MeasurableSet A := MeasurableSet.biUnion s.countable_toSet (fun C _ => hEm C)
  have htail : (μ b).real Aᶜ < ε / 2 := by
    rw [probReal_compl_eq_one_sub hA, hunion b s]
    linarith
  have hcont (C : I) : Continuous fun β => (μ β).real (E C) := by
    have h := continuous_law_intensity_cluster_eq J hJ C.1 C.2
    exact continuous_iff_continuousAt.2 fun β =>
      (ENNReal.continuousAt_toReal (measure_ne_top (μ β) (E C))).tendsto.comp (h.tendsto β)
  have hlim : Tendsto (fun β => ∑ C ∈ s, |(μ β).real (E C) - (μ b).real (E C)|)
      (𝓝 b) (𝓝 0) := by
    convert tendsto_finsetSum s (fun C _ => ((hcont C).tendsto b).sub_const
      ((μ b).real (E C)) |>.abs) using 1
    simp
  filter_upwards [hlim.eventually_lt_const (half_pos hε)] with β hβ D hD
  have hbound (D : Set (Set V)) :
      (μ b).real {ω | cluster ω o ∈ D} - (μ β).real {ω | cluster ω o ∈ D} < ε := by
    let B : Set (Config V) := {ω | cluster ω o ∈ D}
    let t := s.filter fun C => (C.1 : Set V) ∈ D
    have heq : B ∩ A = ⋃ C ∈ t, E C := by
      ext ω
      simp only [B, A, t, mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hω, C, hsC, hC⟩
        exact ⟨C, ⟨hsC, hC ▸ hω⟩, hC⟩
      · rintro ⟨C, ⟨hsC, hD⟩, hC⟩
        exact ⟨hC.symm ▸ hD, C, hsC, hC⟩
    have hpart (x : ℝ≥0) : (μ x).real (B ∩ A) = ∑ C ∈ t, (μ x).real (E C) := by
      rw [heq, hunion x t]
    have hdiff : (μ b).real (B ∩ A) - (μ β).real (B ∩ A) ≤
        ∑ C ∈ s, |(μ β).real (E C) - (μ b).real (E C)| := by
      rw [hpart b, hpart β, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ C ∈ t, |(μ β).real (E C) - (μ b).real (E C)| := by
          gcongr with C
          simpa only [neg_sub] using neg_le_abs ((μ β).real (E C) - (μ b).real (E C))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
    have hbB : (μ b).real B ≤ (μ b).real (B ∩ A) + (μ b).real Aᶜ :=
      (measureReal_mono (show B ⊆ (B ∩ A) ∪ Aᶜ by
        intro ω hω
        by_cases ha : ω ∈ A
        · exact Or.inl ⟨hω, ha⟩
        · exact Or.inr ha)).trans (measureReal_union_le _ _)
    have hβB : (μ β).real (B ∩ A) ≤ (μ β).real B := measureReal_mono inter_subset_left
    change (μ b).real B - (μ β).real B < ε
    linarith
  have hside := hbound D
  have hother := hbound Dᶜ
  change (μ b).real {ω | cluster ω o ∈ D}ᶜ - (μ β).real {ω | cluster ω o ∈ D}ᶜ < ε at hother
  have hm : MeasurableSet {ω : Config V | cluster ω o ∈ D} := hD.preimage (measurable_cluster o)
  rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm] at hother
  apply abs_lt.2
  change -ε < (μ β).real {ω | cluster ω o ∈ D} - (μ b).real {ω | cluster ω o ∈ D} ∧ _
  constructor <;> linarith

end PercLib.Percolation.Bond
