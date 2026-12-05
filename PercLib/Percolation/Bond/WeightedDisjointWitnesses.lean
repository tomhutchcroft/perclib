/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Combinatorics.TreeSplitting
public import PercLib.Percolation.Bond.ClusterTails
public import PercLib.Percolation.Bond.TreeGraph.Moments
public import PercLib.Probability.CountableBK

/-! # Allocating cluster marks to disjoint witnesses

## Main results

* `disjointOccurrence_conn_finset_split` allocates a finite family of labelled cluster marks
  between two finite edge-disjoint witnesses.
* `lintegral_cluster_pow_disjointOccurrence_le` bounds the corresponding weighted moment.
-/

@[expose] public section

open Set SimpleGraph MeasureTheory PercLib.Probability
open scoped ENNReal BigOperators

namespace PercLib.Percolation.Bond

variable {V ι : Type*}

/-- Discard the edges outside the connected component carrying a witness. -/
private theorem exists_connected_witness_subset (F : Config V) (y : V) :
    ∃ F' ⊆ F, cluster F' y = cluster F y ∧
      ∀ e ∈ F', ∀ u ∈ e, u ∈ cluster F' y := by
  let F' : Config V := {e | e ∈ F ∧ ∃ w ∈ e, w ∈ cluster F y}
  have hsub : F' ⊆ F := fun _ he => he.1
  have hcl : cluster F' y = cluster F y := by
    refine subset_antisymm (cluster_mono hsub y) ?_
    intro u hu
    exact reachable_of_closed (F := F) (S := F')
      (fun e he w hw hyw => ⟨he, w, hw, hyw⟩) Reachable.rfl Reachable.rfl hu
  refine ⟨F', hsub, hcl, ?_⟩
  rintro e ⟨he, w, hw, hyw⟩ u hu
  rw [hcl]
  exact Reachable.trans hyw (reachable_fromEdgeSet_of_mem he hw hu)

/-- Stop a walk at the first vertex in either witness. Every edge before that vertex
avoids both witnesses, since an edge of a witness has its endpoints in its cluster. -/
private theorem exists_reachable_sdiff_to_witness {ω F G : Config V} {y a d z : V}
    (hF : ∀ e ∈ F, ∀ u ∈ e, u ∈ cluster F y)
    (hG : ∀ e ∈ G, ∀ u ∈ e, u ∈ cluster G a)
    (p : (openGraph ω).Walk d z) (hz : z ∈ cluster F y ∨ z ∈ cluster G a) :
    ∃ v, (v ∈ cluster F y ∨ v ∈ cluster G a) ∧
      (openGraph (ω \ (F ∪ G))).Reachable d v := by
  induction p with
  | nil => exact ⟨_, hz, Reachable.rfl⟩
  | @cons u v w huv p ih =>
    by_cases hu : u ∈ cluster F y ∨ u ∈ cluster G a
    · exact ⟨u, hu, Reachable.rfl⟩
    · obtain ⟨r, hr, hvr⟩ := ih hz
      have hadj : (openGraph (ω \ (F ∪ G))).Adj u v := by
        rw [openGraph_adj_iff] at huv ⊢
        refine ⟨⟨huv.1, ?_⟩, huv.2⟩
        rintro (he | he)
        · exact hu (Or.inl (hF _ he _ (Sym2.mem_mk_left u v)))
        · exact hu (Or.inr (hG _ he _ (Sym2.mem_mk_left u v)))
      exact ⟨r, hr, hadj.reachable.trans hvr⟩

/-- Attach one additional mark by an open path that ends when it first meets the
witness union. The clusters carried by the old witnesses are preserved. -/
private theorem exists_disjoint_witnesses_cover_insert {ω F G : Config V} {y a d : V}
    (hF : F.Finite) (hG : G.Finite) (hd : Disjoint F G) (hFω : F ⊆ ω) (hGω : G ⊆ ω)
    (hy : d ∈ cluster ω y) :
    ∃ P Q : Config V, P.Finite ∧ Q.Finite ∧ Disjoint P Q ∧ P ⊆ ω ∧ Q ⊆ ω ∧
      cluster F y ⊆ cluster P y ∧ cluster G a ⊆ cluster Q a ∧
      (d ∈ cluster P y ∨ d ∈ cluster Q a) := by
  obtain ⟨F', hF'F, hF'cl, hF'⟩ := exists_connected_witness_subset F y
  obtain ⟨G', hG'G, hG'cl, hG'⟩ := exists_connected_witness_subset G a
  have hyd : (openGraph ω).Reachable y d := hy
  obtain ⟨p⟩ := hyd.symm
  obtain ⟨w, hw, hdw⟩ := exists_reachable_sdiff_to_witness hF' hG' p
    (Or.inl (mem_cluster_self F' y))
  obtain ⟨R, hR, hRd⟩ :=
    exists_finset_of_mem_conn (show (ω \ (F' ∪ G')) ∈ conn d w from hdw)
  have hRω : (R : Config V) ⊆ ω := hR.trans Set.sdiff_subset
  have hR'F : Disjoint (R : Config V) F' := Set.disjoint_left.2 fun e he hF =>
    (hR he).2 (Or.inl hF)
  have hR'G : Disjoint (R : Config V) G' := Set.disjoint_left.2 fun e he hG =>
    (hR he).2 (Or.inr hG)
  have hd' := hd.mono hF'F hG'G
  have hFw : F' ⊆ ω := hF'F.trans hFω
  have hGw : G' ⊆ ω := hG'G.trans hGω
  rcases hw with hw | hw
  · refine ⟨F' ∪ R, G', (hF.subset hF'F).union R.finite_toSet, hG.subset hG'G,
      Set.disjoint_union_left.2 ⟨hd', hR'G⟩, union_subset hFw hRω, hGw,
      ?_, hG'cl.ge, Or.inl ?_⟩
    · exact hF'cl.ge.trans (cluster_mono Set.subset_union_left y)
    · exact conn_trans (conn_mono Set.subset_union_left hw)
        (conn_mono Set.subset_union_right hRd.symm)
  · refine ⟨F', G' ∪ R, hF.subset hF'F, (hG.subset hG'G).union R.finite_toSet,
      Set.disjoint_union_right.2 ⟨hd', hR'F.symm⟩, hFw, union_subset hGw hRω,
      hF'cl.ge, ?_, Or.inr ?_⟩
    · exact hG'cl.ge.trans (cluster_mono Set.subset_union_left a)
    · exact conn_trans (conn_mono Set.subset_union_left hw)
        (conn_mono Set.subset_union_right hRd.symm)

private theorem exists_disjoint_witnesses_cover_finset (T : Finset ι) (d : ι → V)
    {ω F G : Config V} {y a : V} (hF : F.Finite) (hG : G.Finite) (hd : Disjoint F G)
    (hFω : F ⊆ ω) (hGω : G ⊆ ω) (hT : ∀ i ∈ T, d i ∈ cluster ω y) :
    ∃ (P Q : Config V) (I : Finset ι), P.Finite ∧ Q.Finite ∧ Disjoint P Q ∧ P ⊆ ω ∧
      Q ⊆ ω ∧ cluster F y ⊆ cluster P y ∧ cluster G a ⊆ cluster Q a ∧
      (∀ i ∈ T, i ∈ I → d i ∈ cluster P y) ∧ (∀ i ∈ T, i ∉ I → d i ∈ cluster Q a) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨F, G, ∅, hF, hG, hd, hFω, hGω, subset_rfl, subset_rfl,
      by simp, by simp⟩
  | @insert j T hj ih =>
    obtain ⟨P, Q, I, hP, hQ, hdPQ, hPw, hQw, hFP, hGQ, hIP, hIQ⟩ :=
      ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))
    obtain ⟨P', Q', hP', hQ', hd', hP'w, hQ'w, hPP', hQQ', hnew⟩ :=
      exists_disjoint_witnesses_cover_insert hP hQ hdPQ hPw hQw
        (hT j (Finset.mem_insert_self _ _))
    rcases hnew with hnew | hnew
    · refine ⟨P', Q', insert j I, hP', hQ', hd', hP'w, hQ'w, hFP.trans hPP',
        hGQ.trans hQQ', ?_, ?_⟩
      · intro i hi hiI
        rcases Finset.mem_insert.mp hiI with rfl | hiI
        · exact hnew
        · by_cases hij : i = j
          · simpa [hij] using hnew
          · exact hPP' (hIP i ((Finset.mem_insert.mp hi).resolve_left hij) hiI)
      · intro i hi hiI
        have hij : i ≠ j := fun e => hiI (e ▸ Finset.mem_insert_self _ _)
        exact hQQ' (hIQ i ((Finset.mem_insert.mp hi).resolve_left hij)
          (fun h => hiI (Finset.mem_insert_of_mem h)))
    · refine ⟨P', Q', I.erase j, hP', hQ', hd', hP'w, hQ'w, hFP.trans hPP',
        hGQ.trans hQQ', ?_, ?_⟩
      · intro i hi hiI
        obtain ⟨hij, hiI⟩ := Finset.mem_erase.mp hiI
        exact hPP' (hIP i ((Finset.mem_insert.mp hi).resolve_left hij) hiI)
      · intro i hi hiI
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · exact hnew
        · by_cases hij : i = j
          · simpa [hij] using hnew
          · exact hQQ' (hIQ i hiT (fun h => hiI (Finset.mem_erase.mpr ⟨hij, h⟩)))

/-- On disjoint occurrence of the two three-vertex connection events, the labels of any finite
family of additional marks in the first cluster split between two finite edge-disjoint open
witnesses. Membership in the subset refers to labels, so repeated marks are allowed. -/
theorem disjointOccurrence_conn_finset_split {ω : Config V} (y a b c : V)
    (T : Finset ι) (d : ι → V)
    (hω : ω ∈ disjointOccurrence (conn y b ∩ conn y c) (conn a b ∩ conn a c))
    (hd : ∀ i ∈ T, d i ∈ cluster ω y) :
    ∃ I : Finset ι, ω ∈ disjointOccurrence
      {η | η ∈ conn y b ∧ η ∈ conn y c ∧ ∀ i ∈ T, i ∈ I → η ∈ conn y (d i)}
      {η | η ∈ conn a b ∧ η ∈ conn a c ∧ ∀ i ∈ T, i ∉ I → η ∈ conn a (d i)} := by
  have hA (u : V) : IsUpperSet (conn u b ∩ conn u c) :=
    fun _ _ h hη => ⟨conn_mono h hη.1, conn_mono h hη.2⟩
  obtain ⟨F, G, hF, hG, hdFG, hFω, hGω, hFA, hGB⟩ :=
    (mem_disjointOccurrence_iff_open (hA y) (hA a) ω).mp hω
  obtain ⟨P, Q, I, hP, hQ, hdPQ, hPω, hQω, hFP, hGQ, hIP, hIQ⟩ :=
    exists_disjoint_witnesses_cover_finset T d hF hG hdFG hFω hGω hd
  refine ⟨I, (mem_disjointOccurrence_iff_open ?_ ?_ ω).mpr ?_⟩
  · exact fun _ _ h hη => ⟨conn_mono h hη.1, conn_mono h hη.2.1,
      fun i hi hiI => conn_mono h (hη.2.2 i hi hiI)⟩
  · exact fun _ _ h hη => ⟨conn_mono h hη.1, conn_mono h hη.2.1,
      fun i hi hiI => conn_mono h (hη.2.2 i hi hiI)⟩
  · exact ⟨P, Q, hP, hQ, hdPQ, hPω, hQω, ⟨hFP hFA.1, hFP hFA.2, hIP⟩,
      ⟨hGQ hGB.1, hGQ hGB.2, hIQ⟩⟩

/-- Expand a restricted cluster moment as a sum over the labelled tuples in the cluster. -/
private theorem lintegral_indicator_cluster_pow_eq_tsum [Countable V] [Fintype ι]
    (μ : Measure (Config V)) (u : V) {A : Set (Config V)} (hA : MeasurableSet A) :
    (∫⁻ ω, A.indicator (fun η => ((cluster η u).encard : ℝ≥0∞) ^
      Fintype.card ι) ω ∂μ) =
      ∑' d : ι → V, μ {ω | ω ∈ A ∧ ∀ i, ω ∈ conn u (d i)} := by
  let e := Fintype.equivFin ι
  rw [← (e.arrowCongr (Equiv.refl V)).symm.tsum_eq]
  have hm (d : Fin (Fintype.card ι) → V) :
      MeasurableSet {ω | ω ∈ A ∧ ∀ i, ω ∈ conn u (d i)} := by
    change MeasurableSet (A ∩ {ω | ∀ i, ω ∈ conn u (d i)})
    apply hA.inter
    simpa using measurableSet_forall_conn u d Finset.univ
  have hpoint (ω : Config V) :
      A.indicator (fun η => ((cluster η u).encard : ℝ≥0∞) ^ Fintype.card ι) ω =
      ∑' d : Fin (Fintype.card ι) → V,
        {η | η ∈ A ∧ ∀ i, η ∈ conn u (d i)}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases hw : ω ∈ A
    · rw [Set.indicator_of_mem hw, encard_pow_eq_tsum]
      exact tsum_congr fun d => by
        by_cases hd : ∀ i, ω ∈ conn u (d i)
        · rw [Set.indicator_of_mem (show ∀ i ∈ Finset.univ, ω ∈ conn u (d i) from
            fun i _ => hd i), Set.indicator_of_mem (show ω ∈ A ∧ ∀ i, ω ∈ conn u (d i)
              from ⟨hw, hd⟩)]
        · rw [Set.indicator_of_notMem (show ¬∀ i ∈ Finset.univ, ω ∈ conn u (d i) from
            fun h => hd fun i => h i (Finset.mem_univ i)),
            Set.indicator_of_notMem (show ¬(ω ∈ A ∧ ∀ i, ω ∈ conn u (d i)) from
              fun h => hd h.2)]
    · simp [Set.indicator, hw]
  simp_rw [hpoint]
  rw [lintegral_tsum fun d => (measurable_const.indicator (hm d)).aemeasurable]
  apply tsum_congr
  intro d
  have hlin := lintegral_indicator_one (μ := μ) (hm d)
  simp only [Pi.one_def] at hlin
  rw [hlin]
  congr 1
  ext ω
  change (ω ∈ A ∧ ∀ i, ω ∈ conn u (d i)) ↔ (ω ∈ A ∧ ∀ i, ω ∈ conn u (d (e i)))
  exact and_congr_right fun _ => e.surjective.forall (p := fun i => ω ∈ conn u (d i))

/-- The two sets of tuple coordinates separate after a labelled split. -/
private theorem tsum_law_split_mul [Countable V] (q : Sym2 V → unitInterval) (y a : V)
    {A B : Set (Config V)} (hA : MeasurableSet A) (hB : MeasurableSet B) {t : ℕ}
    (I : Finset (Fin t)) :
    (∑' d : Fin t → V,
      law q {ω | ω ∈ A ∧ ∀ i ∈ I, ω ∈ conn y (d i)} *
        law q {ω | ω ∈ B ∧ ∀ i ∉ I, ω ∈ conn a (d i)}) =
      (∫⁻ ω, A.indicator (fun η => ((cluster η y).encard : ℝ≥0∞) ^ I.card) ω ∂law q) *
        (∫⁻ ω, B.indicator (fun η => ((cluster η a).encard : ℝ≥0∞) ^ (t - I.card)) ω
          ∂law q) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => V)
  let h₁ := fun d : {i : Fin t // i ∈ I} → V =>
    law q {ω | ω ∈ A ∧ ∀ i, ω ∈ conn y (d i)}
  let h₂ := fun d : {i : Fin t // i ∉ I} → V =>
    law q {ω | ω ∈ B ∧ ∀ i, ω ∈ conn a (d i)}
  have hform (d : Fin t → V) :
      law q {ω | ω ∈ A ∧ ∀ i ∈ I, ω ∈ conn y (d i)} *
        law q {ω | ω ∈ B ∧ ∀ i ∉ I, ω ∈ conn a (d i)} =
        h₁ (e d).1 * h₂ (e d).2 := by
    have hleft : {ω | ω ∈ A ∧ ∀ i ∈ I, ω ∈ conn y (d i)} =
        {ω | ω ∈ A ∧ ∀ i : {i : Fin t // i ∈ I}, ω ∈ conn y (d i)} := by
      ext ω
      simp only [mem_ofPred_eq, Subtype.forall]
    have hright : {ω | ω ∈ B ∧ ∀ i ∉ I, ω ∈ conn a (d i)} =
        {ω | ω ∈ B ∧ ∀ i : {i : Fin t // i ∉ I}, ω ∈ conn a (d i)} := by
      ext ω
      simp only [mem_ofPred_eq, Subtype.forall]
    rw [hleft, hright]
    rfl
  rw [tsum_congr hform, e.tsum_eq (fun p => h₁ p.1 * h₂ p.2),
    tsum_prod (f := fun x z => h₁ x * h₂ z)]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  have hcard : Fintype.card {i : Fin t // i ∉ I} = t - I.card := by
    calc
      _ = Fintype.card ↥Iᶜ := Fintype.card_congr
        (Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm)
      _ = _ := by rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hf₁ := lintegral_indicator_cluster_pow_eq_tsum (ι := {i : Fin t // i ∈ I}) (law q) y hA
  have hf₂ := lintegral_indicator_cluster_pow_eq_tsum (ι := {i : Fin t // i ∉ I}) (law q) a hB
  rw [Fintype.card_coe] at hf₁
  rw [hcard] at hf₂
  rw [hf₁, hf₂]

/-- The moment of the first cluster on disjoint occurrence is bounded by the binomial
sum of the separate restricted moments. All integrals allow infinite values. -/
theorem lintegral_cluster_pow_disjointOccurrence_le [Countable V]
    (q : Sym2 V → unitInterval) (y a b c : V) (t : ℕ) :
    let A := fun u => conn u b ∩ conn u c
    let D := disjointOccurrence (A y) (A a)
    let G := fun u l => ∫⁻ ω, (A u).indicator
      (fun η => ((cluster η u).encard : ℝ≥0∞) ^ l) ω ∂law q
    (∫⁻ ω, D.indicator (fun η => ((cluster η y).encard : ℝ≥0∞) ^ t) ω ∂law q) ≤
      ∑ l ∈ Finset.range (t + 1), (t.choose l : ℝ≥0∞) * G y l * G a (t - l) := by
  classical
  intro A D G
  have hA (u : V) : IsUpperSet (A u) :=
    fun _ _ h hη => ⟨conn_mono h hη.1, conn_mono h hη.2⟩
  have hm (u : V) : MeasurableSet (A u) :=
    (measurableSet_conn u b).inter (measurableSet_conn u c)
  let E (u : V) (d : Fin t → V) (I : Finset (Fin t)) :=
    {ω | ω ∈ A u ∧ ∀ i ∈ I, ω ∈ conn u (d i)}
  have hE (u : V) (d : Fin t → V) (I : Finset (Fin t)) : IsUpperSet (E u d I) :=
    fun _ _ h hη => ⟨hA u h hη.1, fun i hi => conn_mono h (hη.2 i hi)⟩
  have hexpand := lintegral_indicator_cluster_pow_eq_tsum (ι := Fin t) (law q) y
    (measurableSet_disjointOccurrence (hA y) (hA a))
  rw [Fintype.card_fin] at hexpand
  rw [hexpand]
  let S := (Finset.univ : Finset (Fin t)).powerset
  have hle (d : Fin t → V) :
      law q {ω | ω ∈ D ∧ ∀ i, ω ∈ conn y (d i)} ≤
        ∑ I ∈ S, law q (E y d I) * law q (E a d Iᶜ) := by
    have hsub : {ω | ω ∈ D ∧ ∀ i, ω ∈ conn y (d i)} ⊆
        ⋃ I : S, disjointOccurrence (E y d I) (E a d (I : Finset (Fin t))ᶜ) := by
      intro ω hω
      obtain ⟨I, hI⟩ := disjointOccurrence_conn_finset_split y a b c Finset.univ d
        hω.1 (fun i _ => hω.2 i)
      refine Set.mem_iUnion.mpr ⟨⟨I, by simp [S]⟩, ?_⟩
      have hL : {η | η ∈ conn y b ∧ η ∈ conn y c ∧
          ∀ i ∈ (Finset.univ : Finset (Fin t)), i ∈ I → η ∈ conn y (d i)} = E y d I := by
        ext η
        simp [A, E, and_assoc]
      have hR : {η | η ∈ conn a b ∧ η ∈ conn a c ∧
          ∀ i ∈ (Finset.univ : Finset (Fin t)), i ∉ I → η ∈ conn a (d i)} = E a d Iᶜ := by
        ext η
        simp [A, E, and_assoc]
      rwa [hL, hR] at hI
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype, Finset.sum_coe_sort S
      (fun I => law q (disjointOccurrence (E y d I) (E a d Iᶜ)))]
    exact Finset.sum_le_sum fun I _ => countable_profile_bk q (hE y d I) (hE a d Iᶜ)
  calc
    _ ≤ ∑' d : Fin t → V, ∑ I ∈ S, law q (E y d I) * law q (E a d Iᶜ) :=
      tsum_le_tsum hle
    _ = ∑ I ∈ S, ∑' d : Fin t → V, law q (E y d I) * law q (E a d Iᶜ) := by
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    _ = ∑ I ∈ S, G y I.card * G a (t - I.card) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      simpa only [E, G, Finset.mem_compl] using tsum_law_split_mul q y a (hm y) (hm a) I
    _ = _ := by
      rw [show S = (Finset.univ : Finset (Fin t)).powerset from rfl,
        Finset.sum_powerset_apply_card (fun l => G y l * G a (t - l)),
        Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, mul_assoc]

end PercLib.Percolation.Bond
