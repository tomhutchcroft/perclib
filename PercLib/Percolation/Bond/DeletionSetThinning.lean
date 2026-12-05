/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Mathematical reference: Krivelevich–Lubetzky–Sudakov, arXiv:1803.11553, proof of Theorem 4.1.
The incident-edge erasure probability enters as a lower bound.
-/
module

public import PercLib.Percolation.Bond.Host
public import PercLib.Percolation.Bond.LargestClusterTail
public import PercLib.Probability.Superposition

/-!
# Independent thinning after vertex deletion

## Main results

* `law_small_after_vertex_deletion_mul_le_law_small_thinning`: comparison of the small-component
  events before and after independent thinning.
-/

@[expose] public section

open MeasureTheory Set PercLib.Probability
open scoped ENNReal

namespace PercLib.Percolation.Bond

noncomputable section

variable {V : Type*} [Fintype V]

open Classical in
private theorem card_incident_edges_le (G : SimpleGraph V) (d : ℕ) (S : Finset V)
    (hdegree : ∀ v, G.degree v ≤ d) :
    (S.biUnion (fun v => G.incidenceFinset v)).card ≤ d * S.card := by
  calc
    _ ≤ ∑ v ∈ S, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, d := Finset.sum_le_sum fun v _ => by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]
      exact hdegree v
    _ = _ := by simp [Nat.mul_comm]

open Classical in
private theorem maxClusterIntersection_inter_le_of_avoid_incidence
    (G : SimpleGraph V) (S : Finset V) (ω η : Config V) (hG : openGraph ω ≤ G)
    (hη : (↑(S.biUnion (fun v => G.incidenceFinset v)) : Set (Sym2 V)) ⊆ ηᶜ)
    (t : ℝ) (ht : 1 ≤ t)
    (hS : ∀ x : ((↑S : Set V)ᶜ : Set V),
      ({y | ((openGraph ω).induce (↑S : Set V)ᶜ).Reachable x y}.ncard : ℝ) ≤ t) :
    (maxClusterIntersection Finset.univ (ω ∩ η) : ℝ) ≤ t := by
  have hle : openGraph (ω ∩ η) ≤ openGraph ω := openGraph_mono inter_subset_left
  have havoid {x y : V} (hxy : (openGraph (ω ∩ η)).Adj x y) : x ∉ S ∧ y ∉ S := by
    have hmem := ((openGraph_adj_iff _ _ _).mp hxy).1.2
    have hg := hG (hle hxy)
    constructor
    · intro hx
      exact (hη (Finset.mem_biUnion.mpr ⟨x, hx,
        SimpleGraph.mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_left_iff.mpr hg)⟩)) hmem
    · intro hy
      exact (hη (Finset.mem_biUnion.mpr ⟨y, hy,
        SimpleGraph.mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_right_iff.mpr hg)⟩)) hmem
  have hpath {x y : V} (p : (openGraph (ω ∩ η)).Walk x y) (hx : x ∉ S) :
      ∀ z ∈ p.support, z ∈ (↑S : Set V)ᶜ := by
    induction p with
    | nil => simpa using hx
    | cons hadj p ih =>
      intro z hz
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact ih (havoid hadj).2 z hz
  rw [maxClusterIntersection_univ_eq]
  -- Bound every rooted component, including the singleton components on the deleted vertices.
  have hbound (x : V) : ((cluster (ω ∩ η) x).ncard : ℝ) ≤ t := by
    by_cases hx : x ∈ S
    · have hsub : cluster (ω ∩ η) x ⊆ {x} := by
        intro y hy
        obtain ⟨p⟩ := (show (openGraph (ω ∩ η)).Reachable x y from hy)
        cases p with
        | nil => exact mem_singleton x
        | cons hadj _ => exact ((havoid hadj).1 hx).elim
      have hc := Set.ncard_le_ncard hsub
      rw [Set.ncard_singleton] at hc
      exact (by exact_mod_cast hc : ((cluster (ω ∩ η) x).ncard : ℝ) ≤ 1).trans ht
    · let D : Set V := (↑S : Set V)ᶜ
      let A : Set D := {y | ((openGraph ω).induce D).Reachable ⟨x, hx⟩ y}
      have hsub : cluster (ω ∩ η) x ⊆ Subtype.val '' A := by
        intro y hy
        obtain ⟨p⟩ := (show (openGraph (ω ∩ η)).Reachable x y from hy)
        have hp := hpath p hx
        refine ⟨⟨y, hp y p.end_mem_support⟩, ?_, rfl⟩
        apply SimpleGraph.Reachable.mono (G := (openGraph (ω ∩ η)).induce D)
          (fun _ _ hadj => hle hadj)
        exact ⟨p.induce D hp⟩
      have hc := Set.ncard_le_ncard hsub
      rw [Set.ncard_image_of_injective A Subtype.val_injective] at hc
      exact (by exact_mod_cast hc : ((cluster (ω ∩ η) x).ncard : ℝ) ≤ A.ncard).trans
        (hS ⟨x, hx⟩)
  exact (Nat.le_floor_iff (zero_le_one.trans ht)).mp
    (Finset.sup_le fun x _ => (Nat.le_floor_iff (zero_le_one.trans ht)).mpr (hbound x))

open Classical in
private theorem law_avoid_incidence_eq
    (G : SimpleGraph V) (S : Finset V) (r : unitInterval) :
    law (fun _ => r) {η | (↑(S.biUnion (fun v => G.incidenceFinset v)) : Set (Sym2 V)) ⊆ ηᶜ} =
      ENNReal.ofReal (1 - (r : ℝ)) ^ (S.biUnion (fun v => G.incidenceFinset v)).card := by
  let F := S.biUnion (fun v => G.incidenceFinset v)
  let C : Set (Config V) := {η | (↑F : Set (Sym2 V)) ⊆ η}
  change prodBernoulli (fun _ => r) (compl ⁻¹' C) = _
  rw [← Measure.map_apply measurable_compl (measurableSet_of_finite C), prodBernoulli_map_compl]
  change prodBernoulli (fun _ => unitInterval.symm r) {η | (↑F : Set (Sym2 V)) ⊆ η} = _
  rw [prodBernoulli_subset, Finset.prod_const]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  rfl

open Classical in
/-- The probability of a small-component configuration after deleting at most `k` vertices,
multiplied by `(1 - p₀/p)^(d*k)`, is bounded by the small-component probability at density `p₀`.
At each first configuration a single witnessing set is sufficient. -/
theorem law_small_after_vertex_deletion_mul_le_law_small_thinning
    (G : SimpleGraph V) (d k : ℕ) (hdegree : ∀ v, G.degree v ≤ d)
    (p₀ p : unitInterval) (hp₀ : 0 < p₀) (hp : p₀ < p) (t : ℝ) (ht : 1 ≤ t) :
    ENNReal.ofReal (1 - (p₀ : ℝ) / (p : ℝ)) ^ (d * k) *
      law (fun e => if e ∈ G.edgeSet then p else 0)
        {ω | ∃ S : Finset V, S.card ≤ k ∧ ∀ x : ((↑S : Set V)ᶜ : Set V),
          ({y | ((openGraph ω).induce (↑S : Set V)ᶜ).Reachable x y}.ncard : ℝ) ≤ t} ≤
      law (fun e => if e ∈ G.edgeSet then p₀ else 0)
        {ω | (maxClusterIntersection Finset.univ ω : ℝ) ≤ t} := by
  classical
  have hp' : 0 < (p : ℝ) := hp₀.trans hp
  let r : unitInterval := ⟨(p₀ : ℝ) / (p : ℝ),
    div_nonneg p₀.2.1 hp'.le, (div_le_one hp').mpr hp.le⟩
  let q := fun e => if e ∈ G.edgeSet then p else 0
  let q₀ := fun e => if e ∈ G.edgeSet then p₀ else 0
  let c := ENNReal.ofReal (1 - (r : ℝ))
  let A : Set (Config V) := {ω | ∃ S : Finset V, S.card ≤ k ∧
    ∀ x : ((↑S : Set V)ᶜ : Set V),
      ({y | ((openGraph ω).induce (↑S : Set V)ᶜ).Reachable x y}.ncard : ℝ) ≤ t}
  let B : Set (Config V) := {ω | (maxClusterIntersection Finset.univ ω : ℝ) ≤ t}
  let cap := fun ω : Config V × Config V => ω.1 ∩ ω.2
  have hcap : Measurable cap := measurable_fst.inter measurable_snd
  have hprofile : (fun e => q e * r) = q₀ := by
    funext e
    by_cases he : e ∈ G.edgeSet
    · simp only [q, q₀, he, ite_true]
      apply Subtype.ext
      change (p : ℝ) * ((p₀ : ℝ) / (p : ℝ)) = (p₀ : ℝ)
      field_simp
    · simp [q, q₀, he]
  have hmap : ((law q).prod (law (fun _ => r))).map cap = law q₀ := by
    change ((prodBernoulli q).prod (prodBernoulli (fun _ => r))).map
      (fun ω => ω.1 ∩ ω.2) = prodBernoulli q₀
    rw [prodBernoulli_prod_map_inter, hprofile]
  have hsupport : ∀ᵐ ω ∂law q, openGraph ω ≤ G :=
    ae_openGraph_le_host G q (fun e he => by simp [q, he])
  change c ^ (d * k) * law q A ≤ law q₀ B
  rw [← hmap, Measure.map_apply hcap (measurableSet_of_finite B),
    Measure.prod_apply (hcap (measurableSet_of_finite B))]
  calc
    _ = ∫⁻ ω, A.indicator (fun _ => c ^ (d * k)) ω ∂law q :=
      (lintegral_indicator_const (measurableSet_of_finite A) _).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hsupport] with ω hω
      by_cases ha : ω ∈ A
      · rw [indicator_of_mem ha]
        obtain ⟨S, hSk, hS⟩ := ha
        let D := S.biUnion (fun v => G.incidenceFinset v)
        have hD : D.card ≤ d * k :=
          (card_incident_edges_le G d S hdegree).trans (Nat.mul_le_mul_left d hSk)
        have hc : c ≤ 1 := ENNReal.ofReal_le_one.mpr (sub_le_self _ r.2.1)
        have hsub : {η | (↑D : Set (Sym2 V)) ⊆ ηᶜ} ⊆ Prod.mk ω ⁻¹' (cap ⁻¹' B) :=
          fun η hη => maxClusterIntersection_inter_le_of_avoid_incidence G S ω η hω hη t ht hS
        calc
          _ ≤ c ^ D.card := pow_right_anti₀ (zero_le : 0 ≤ c) hc hD
          _ = law (fun _ => r) {η | (↑D : Set (Sym2 V)) ⊆ ηᶜ} :=
            (law_avoid_incidence_eq G S r).symm
          _ ≤ _ := measure_mono hsub
      · simp only [indicator_of_notMem ha, zero_le]

end
end PercLib.Percolation.Bond
