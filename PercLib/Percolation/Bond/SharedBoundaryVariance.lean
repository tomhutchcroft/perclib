/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterLaw
public import PercLib.Probability.Cylinder
public import PercLib.Probability.DeterminedIndependence
public import PercLib.Probability.HarrisDecreasing
public import TauCeti.Algebra.Order.BigOperators.Ring.Multiset

/-!
# Shared boundaries of cluster atoms

## Main results

* `law_shared_boundary_closed_eq_prod`: the finite product of shared closing probabilities.
* `one_sub_law_shared_boundary_closed_toReal_le_sum`: the shared opening union bound.
* `law_cluster_eq_mul_law_cluster_eq_of_disjoint`: the exact shared-boundary factor
  for distinct prescribed cluster sets.
* `law_cluster_eq_inter_toReal_sub_mul_le_of_disjoint`: the disjoint atom covariance bound.
-/

@[expose] public section

open MeasureTheory Set PercLib.Probability

namespace PercLib.Percolation.Bond

variable {V : Type*} [Finite V]

open scoped ENNReal in
/-- The shared closing probability is a product over unordered pairs in the shared boundary.
If the profile vanishes off a host graph, pairs outside the host contribute one. -/
theorem law_shared_boundary_closed_eq_prod (q : Sym2 V → unitInterval) (C D : Finset V) :
    let F := (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).toFinset
    law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω} =
      ∏ e ∈ F, (1 - (unitInterval.toNNReal (q e) : ℝ≥0∞)) := by
  classical
  intro F
  let K : Set (Config V) := {ω | (F : Set (Sym2 V)) ⊆ ω}
  have hF (e : Sym2 V) : e ∈ F ↔ ∃ u ∈ C, ∃ v ∈ D, e = s(u, v) :=
    (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).mem_toFinset
  have hK : {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω} = compl ⁻¹' K := by
    ext ω
    constructor
    · rintro h e he
      obtain ⟨u, hu, v, hv, rfl⟩ := ((hF e).mp he)
      exact h u hu v hv
    · intro h u hu v hv
      exact h ((hF _).mpr ⟨u, hu, v, hv, rfl⟩)
  rw [hK]
  change prodBernoulli q (compl ⁻¹' K) = _
  rw [← Measure.map_apply measurable_compl (Set.toFinite K).measurableSet,
    prodBernoulli_map_compl]
  change prodBernoulli (fun e => unitInterval.symm (q e)) {ω | (F : Set (Sym2 V)) ⊆ ω} = _
  rw [prodBernoulli_subset]
  exact Finset.prod_congr rfl fun e _ => coe_toNNReal_symm_eq_one_sub _

/-- The probability that at least one shared pair opens is at most the sum of the
individual opening probabilities. -/
theorem one_sub_law_shared_boundary_closed_toReal_le_sum
    (q : Sym2 V → unitInterval) (C D : Finset V) :
    let F := (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).toFinset
    1 - (law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}).toReal ≤
      ∑ e ∈ F, (q e : ℝ) := by
  classical
  intro F
  have hprob : (law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}).toReal =
      ∏ e ∈ F, (1 - (q e : ℝ)) := by
    rw [law_shared_boundary_closed_eq_prod, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro e _
    rw [← coe_toNNReal_symm_eq_one_sub, ENNReal.coe_toReal, unitInterval.coe_toNNReal]
    rfl
  rw [hprob]
  let m := F.val.map (fun e => (q e : ℝ))
  have h₀ (t : ℝ) (ht : t ∈ m) : 0 ≤ t := by
    obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp ht
    exact (q e).2.1
  have h₁ (t : ℝ) (ht : t ∈ m) : t ≤ 1 := by
    obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp ht
    exact (q e).2.2
  change 1 - (F.val.map fun e => 1 - (q e : ℝ)).prod ≤ m.sum
  simpa only [m, Multiset.map_map, Function.comp_def] using
    Multiset.one_sub_prod_map_one_sub_le_sum h₀ h₁

/-- For two disjoint prescribed clusters, the product of the separate atom probabilities
is the joint atom probability times the probability that the shared boundary is closed. -/
theorem law_cluster_eq_mul_law_cluster_eq_of_disjoint (q : Sym2 V → unitInterval)
    (x y : V) (C D : Finset V) (hx : x ∈ C) (hy : y ∈ D) (hCD : Disjoint C D) :
    law q {ω | cluster ω x = (C : Set V)} * law q {ω | cluster ω y = (D : Set V)} =
      law q {ω | cluster ω x = (C : Set V) ∧ cluster ω y = (D : Set V)} *
        law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω} := by
  classical
  let A : Set (Config V) := {ω | cluster ω x = (C : Set V)}
  let B : Set (Config V) := {ω | cluster ω y = (D : Set V)}
  let J : Set (Config V) := {ω | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}
  let P : Set (Sym2 V) := {e | ∀ u ∈ e, u ∉ C}
  let Q : Set (Sym2 V) := {e | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}
  let P_D : Set (Sym2 V) := {e | ∃ v ∈ e, v ∈ D}
  let B' : Set (Config V) := (fun ω => ω ∩ P) ⁻¹' B
  have hd (u : V) (hu : u ∈ C) : u ∉ D := fun h => Finset.disjoint_left.mp hCD hu h
  have hA : A ⊆ J := by
    intro ω hω u hu v hv
    have hn : v ∉ C := fun h => hd v h hv
    exact ((cluster_eq_finset_iff ω x C hx).mp hω).2 u hu v hn
  have hB : B ⊆ J := by
    intro ω hω u hu v hv
    rw [Sym2.eq_swap]
    exact ((cluster_eq_finset_iff ω y D hy).mp hω).2 v hv u (hd u hu)
  have hcut (ω : Config V) (hω : ω ∈ J) : ω ∩ P_D = (ω ∩ P) ∩ P_D := by
    ext e
    constructor
    · rintro ⟨he, v, hv, hvD⟩
      refine ⟨⟨he, fun u hu huC => ?_⟩, v, hv, hvD⟩
      have hne : u ≠ v := fun h => hd u huC (h ▸ hvD)
      have heq := (Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩
      exact hω u huC v hvD (heq ▸ he)
    · rintro ⟨⟨he, _⟩, hd⟩
      exact ⟨he, hd⟩
  have hsplit : B = B' ∩ J := by
    ext ω
    have he (hJ : ω ∈ J) : ω ∈ B ↔ ω ∈ B' := by
      change ω ∈ B ↔ ω ∩ P ∈ B
      rw [cluster_eq_finset_determined y D hy ω, cluster_eq_finset_determined y D hy (ω ∩ P)]
      rw [hcut ω hJ]
    exact ⟨fun hw => ⟨(he (hB hw)).mp hw, hB hw⟩, fun ⟨hb, hj⟩ => (he hj).mpr hb⟩
  have hJm : MeasurableSet J := (Set.toFinite J).measurableSet
  have hB'm : MeasurableSet B' := (Set.toFinite B').measurableSet
  have hB'd (ω : Config V) : ω ∈ B' ↔ ω ∩ P ∈ B' := by
    change ω ∩ P ∈ B ↔ (ω ∩ P) ∩ P ∈ B
    rw [inter_assoc, inter_self]
  have hJd (ω : Config V) : ω ∈ J ↔ ω ∩ Q ∈ J := by
    change (∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω) ↔
      ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω ∩ Q
    refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun v =>
      forall_congr' fun hv => ?_
    have h : s(u, v) ∈ Q := ⟨u, hu, v, hv, rfl⟩
    simp [h]
  have hPQ : Disjoint P Q := Set.disjoint_left.mpr fun e hp ⟨u, hu, v, _, he⟩ =>
    hp u (he ▸ Sym2.mem_mk_left u v) hu
  have hBfactor : law q B = law q B' * law q J := by
    rw [hsplit]
    exact prodBernoulli_inter_of_determined_inter q P Q hPQ hB'm hJm hB'd hJd
  have hABfactor : law q (A ∩ B) = law q A * law q B' := by
    rw [hsplit, ← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans hA)]
    apply law_cluster_eq_inter q x C hx hB'm
    intro ω ω' h
    have he : ω ∩ P = ω' ∩ P := by
      ext e
      induction e using Sym2.inductionOn with
      | hf a b =>
        by_cases ha : a ∈ C
        · simp [P, Sym2.mem_iff, ha]
        by_cases hb : b ∈ C
        · simp [P, Sym2.mem_iff, hb]
        · have hP : s(a, b) ∈ P := by simp [P, Sym2.mem_iff, ha, hb]
          simp only [mem_inter_iff, hP, and_true, h a ha b hb]
    change ω ∩ P ∈ B ↔ ω' ∩ P ∈ B
    rw [he]
  change law q A * law q B = law q (A ∩ B) * law q J
  rw [hBfactor, hABfactor, mul_assoc]

/-- The covariance term for two disjoint prescribed clusters is at most the joint
atom probability times the sum of the shared opening probabilities. -/
theorem law_cluster_eq_inter_toReal_sub_mul_le_of_disjoint (q : Sym2 V → unitInterval)
    (x y : V) (C D : Finset V) (hx : x ∈ C) (hy : y ∈ D) (hCD : Disjoint C D) :
    let F := (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).toFinset
    let joint := (law q {ω | cluster ω x = (C : Set V) ∧
      cluster ω y = (D : Set V)}).toReal
    joint - (law q {ω | cluster ω x = (C : Set V)}).toReal *
        (law q {ω | cluster ω y = (D : Set V)}).toReal ≤
      joint * ∑ e ∈ F, (q e : ℝ) := by
  intro F joint
  have he := congrArg ENNReal.toReal
    (law_cluster_eq_mul_law_cluster_eq_of_disjoint q x y C D hx hy hCD)
  simp only [ENNReal.toReal_mul] at he
  rw [he]
  calc
    _ = joint * (1 - (law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}).toReal) := by
      dsimp only [joint]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_sub_law_shared_boundary_closed_toReal_le_sum q C D) ENNReal.toReal_nonneg

end PercLib.Percolation.Bond
