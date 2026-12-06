/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterPartition
public import PercLib.Percolation.Bond.ClusterCorrelation.RevealedCluster
public import PercLib.Percolation.Bond.LocalConnectivity
public import PercLib.Probability.ProdBernoulliIndependence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Complex.Exponential

/-!
# Superadditive weights on percolation clusters

A cluster of an induced finite graph can be exposed without inspecting the edges internal
to its complement. Superadditivity compares cluster sums in the induced and ambient graphs.

## Main results

* `integral_cluster_weight_prod_le_exp_partial_sum`: the finite exponential product bound.
* `integral_exp_cluster_mass_le`: the exponential comparisons for squared cluster sizes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set SimpleGraph Finset
open scoped BigOperators

namespace PercLib.Percolation.Bond

variable {V : Type*}

private theorem localCluster_eq_of_mem {ω : Config V} {S : Set V} {x y : V}
    (hxy : y ∈ localCluster ω S x) : localCluster ω S y = localCluster ω S x := by
  have hyx : ω ∈ localConn S y x := by rw [localConn_comm]; exact hxy
  ext v
  exact ⟨fun h => localConn_trans hxy h, fun h => localConn_trans hyx h⟩

private theorem localCluster_eq_or_disjoint {ω : Config V} {S : Set V} (x y : V) :
    localCluster ω S x = localCluster ω S y ∨
      Disjoint (localCluster ω S x) (localCluster ω S y) := by
  by_cases h : localCluster ω S x = localCluster ω S y
  · exact Or.inl h
  · right
    refine Set.disjoint_left.mpr fun v hx hy => h ?_
    exact (localCluster_eq_of_mem hx).symm.trans (localCluster_eq_of_mem hy)

private theorem localCluster_eq_of_closed {ω : Config V} {S T : Set V} {x : V}
    (hx : x ∈ S) (hST : S ⊆ T)
    (hclosed : ∀ a ∈ S, ∀ b ∈ T, (openGraph ω).Adj a b → b ∈ S) :
    localCluster ω T x = localCluster ω S x := by
  refine Set.Subset.antisymm ?_ (localCluster_mono_set ω hST x)
  intro y hy
  obtain ⟨_, hyT, hxy⟩ := mem_localCluster.mp hy
  rw [reachable_iff_reflTransGen] at hxy
  have go : ∀ {z : T}, Relation.ReflTransGen ((openGraph ω).induce T).Adj ⟨x, hST hx⟩ z →
      ∃ hz : (z : V) ∈ S, ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
    intro z h
    induction h with
    | refl => exact ⟨hx, Reachable.refl _⟩
    | tail _ hadj ih =>
      obtain ⟨ha, hr⟩ := ih
      exact ⟨hclosed _ ha _ (Subtype.property _) hadj, hr.trans (Adj.reachable hadj)⟩
  obtain ⟨hyS, hxyS⟩ := go hxy
  exact ⟨hx, hyS, hxyS⟩

private theorem adj_mem_localCluster {ω : Config V} {S : Set V} {x a b : V}
    (ha : a ∈ localCluster ω S x) (hb : b ∈ S) (he : (openGraph ω).Adj a b) :
    b ∈ localCluster ω S x := by
  obtain ⟨_, haS, _⟩ := mem_localCluster.mp ha
  exact localConn_trans ha ⟨haS, hb, Adj.reachable he⟩

private theorem localCluster_eq_of_agree_on_touching {ω η : Config V} {S A : Set V} {x : V}
    (hA : localCluster ω S x = A) (hx : x ∈ S)
    (hagree : ∀ a ∈ A, ∀ b, (s(a, b) ∈ ω ↔ s(a, b) ∈ η)) :
    localCluster η S x = A := by
  have hxA : x ∈ A := hA ▸ mem_localCluster_self ω hx
  have hAS : A ⊆ S := fun _ hy => (localCluster_subset ω S x (hA.symm ▸ hy)).2
  have hclosed (ξ : Config V) (heq : ∀ a ∈ A, ∀ b, (s(a, b) ∈ ξ ↔ s(a, b) ∈ ω)) :
      ∀ a ∈ A, ∀ b ∈ S, (openGraph ξ).Adj a b → b ∈ A := by
    intro a ha b hb he
    rw [openGraph_adj_iff, heq a ha b] at he
    rw [← hA]
    exact adj_mem_localCluster (hA.symm ▸ ha) hb ((openGraph_adj_iff _ _ _).mpr he)
  have hω := localCluster_eq_of_closed hxA hAS (hclosed ω fun _ _ _ => Iff.rfl)
  have hη := localCluster_eq_of_closed hxA hAS
    (hclosed η fun a ha b => (hagree a ha b).symm)
  have hcomp : localCluster η A x = localCluster ω A x := by
    ext y
    by_cases hy : y ∈ A
    · exact (mem_localConn_iff_reachable hxA hy η).trans
        ((localConn_iff_of_agree A ⟨x, hxA⟩ ⟨y, hy⟩
          (fun a ha b _ => (hagree a ha b).symm)).trans
          (mem_localConn_iff_reachable hxA hy ω).symm)
    · exact iff_of_false (fun h => hy (localCluster_subset η A x h).2)
        (fun h => hy (localCluster_subset ω A x h).2)
  exact hη.trans (hcomp.trans (hω.symm.trans hA))

section Families

variable [Fintype V] [DecidableEq V]

variable (K : Finset V → Config V → Finset (Finset V))
variable (hK : ∀ L ω A, A ∈ K L ω ↔ ∃ x ∈ L, localCluster ω (L : Set V) x = (A : Set V))

include hK

omit [Fintype V] [DecidableEq V] in
private theorem clusterFamily_nonempty_subset {L : Finset V} {ω : Config V} {A : Finset V}
    (hA : A ∈ K L ω) : A.Nonempty ∧ A ⊆ L := by
  obtain ⟨x, hx, he⟩ := (hK _ _ _).mp hA
  have hxx : x ∈ (A : Set V) := he ▸ mem_localCluster_self ω hx
  exact ⟨⟨x, hxx⟩, fun y hy =>
    (localCluster_subset ω (L : Set V) x (he.symm ▸ (show y ∈ (A : Set V) from hy))).2⟩

omit [Fintype V] [DecidableEq V] in
private theorem clusterFamily_pairwise_disjoint (L : Finset V) (ω : Config V) :
    (↑(K L ω) : Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨x, _, hx⟩ := (hK _ _ _).mp hA
  obtain ⟨y, _, hy⟩ := (hK _ _ _).mp hB
  rcases localCluster_eq_or_disjoint (ω := ω) (S := (L : Set V)) x y with h | h
  · exact (hne (Finset.coe_injective (hx.symm.trans (h.trans hy)))).elim
  · exact Finset.disjoint_coe.mp (hx ▸ hy ▸ h)

omit [DecidableEq V] in
private theorem clusterFamily_subset_full {L : Finset V} {ω : Config V} {A : Finset V}
    (hA : A ∈ K L ω) : ∃ B ∈ K Finset.univ ω, A ⊆ B := by
  obtain ⟨x, _, hx⟩ := (hK _ _ _).mp hA
  classical
  let B := Finset.univ.filter (fun z => z ∈ localCluster ω ((Finset.univ : Finset V) : Set V) x)
  have hB : (B : Set V) = localCluster ω ((Finset.univ : Finset V) : Set V) x := by
    ext z
    simp [B]
  refine ⟨B, (hK _ _ _).mpr ⟨x, Finset.mem_univ x, hB.symm⟩, ?_⟩
  intro a ha
  change a ∈ (B : Set V)
  rw [hB]
  exact localCluster_mono_set ω (by simp)
    x (hx.symm ▸ (show a ∈ (A : Set V) from ha))

omit [Fintype V] in
private theorem clusterFamily_erase {L : Finset V} {ω : Config V} {A : Finset V}
    (hA : A ∈ K L ω) : K (L \ A) ω = (K L ω).erase A := by
  obtain ⟨r, _, hr⟩ := (hK _ _ _).mp hA
  have hsame (x : V) (hx : x ∈ L \ A) :
      localCluster ω (L : Set V) x = localCluster ω ((L \ A : Finset V) : Set V) x := by
    refine localCluster_eq_of_closed (show x ∈ ((L \ A : Finset V) : Set V) from hx)
      (fun _ hy => (Finset.mem_sdiff.mp hy).1) ?_
    intro a ha b hb hab
    refine Finset.mem_sdiff.mpr ⟨hb, fun hbA => ?_⟩
    have hb' : b ∈ localCluster ω (L : Set V) r := by rw [hr]; exact hbA
    have ha' := adj_mem_localCluster hb' (show a ∈ (L : Set V) from
      (Finset.mem_sdiff.mp ha).1) hab.symm
    rw [hr] at ha'
    exact (Finset.mem_sdiff.mp ha).2 ha'
  ext B
  rw [Finset.mem_erase, hK L ω B, hK (L \ A) ω B]
  constructor
  · rintro ⟨x, hx, he⟩
    have he' : localCluster ω (L : Set V) x = (B : Set V) := (hsame x hx).trans he
    have hxL := (Finset.mem_sdiff.mp hx).1
    refine ⟨fun e => (Finset.mem_sdiff.mp hx).2 ?_, x, hxL, he'⟩
    rw [← e]
    change x ∈ (B : Set V)
    exact he' ▸ mem_localCluster_self ω hxL
  · rintro ⟨hne, x, hx, he⟩
    have hxA : x ∉ A := by
      intro hxA
      have hx' : x ∈ localCluster ω (L : Set V) r := hr.symm ▸ (show x ∈ (A : Set V) from hxA)
      exact hne (Finset.coe_injective (he.symm.trans ((localCluster_eq_of_mem hx').trans hr)))
    have hmem := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
    exact ⟨x, hmem, (hsame x hmem).symm.trans he⟩

omit [Fintype V] [DecidableEq V] in
private theorem clusterFamily_mem_congr_touching (L A : Finset V) {ω η : Config V}
    (h : ∀ a ∈ A, ∀ b, (s(a, b) ∈ ω ↔ s(a, b) ∈ η)) :
    A ∈ K L ω ↔ A ∈ K L η := by
  rw [hK L ω A, hK L η A]
  exact ⟨fun ⟨x, hx, hxA⟩ => ⟨x, hx, localCluster_eq_of_agree_on_touching hxA hx h⟩,
    fun ⟨x, hx, hxA⟩ => ⟨x, hx, localCluster_eq_of_agree_on_touching hxA hx
      (fun a ha b => (h a ha b).symm)⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem clusterFamily_congr_internal (L : Finset V) {ω η : Config V}
    (h : ∀ a ∈ L, ∀ b ∈ L, (s(a, b) ∈ ω ↔ s(a, b) ∈ η)) :
    K L ω = K L η := by
  have hh := openGraph_induce_eq_of_agree (L : Set V) h
  have hc (x : V) : localCluster ω (L : Set V) x = localCluster η (L : Set V) x := by
    ext y
    simp only [mem_localCluster, mem_localConn, hh]
  ext A
  simp only [hK L ω A, hK L η A, hc]

private theorem integral_cluster_indicator_mul (q : Sym2 V → unitInterval) (L A : Finset V)
    (w : ℝ) (g : Finset (Finset V) → ℝ) :
    (∫ ω, (if A ∈ K L ω then w else 0) * g (K (L \ A) ω) ∂law q) =
      (∫ ω, (if A ∈ K L ω then w else 0) ∂law q) *
        (∫ ω, g (K (L \ A) ω) ∂law q) := by
  classical
  let S : Set (Sym2 V) := {e | ∃ a ∈ e, a ∈ A}
  let T : Set (Sym2 V) := {e | ∀ b ∈ e, b ∈ L \ A}
  have hST : Disjoint S T := by
    refine Set.disjoint_left.mpr ?_
    rintro e ⟨a, ha, haA⟩ he
    exact (Finset.mem_sdiff.mp (he a ha)).2 haA
  let F (ξ : Set S) : ℝ := if A ∈ K L (Subtype.val '' ξ) then w else 0
  let G (ξ : Set T) : ℝ := g (K (L \ A) (Subtype.val '' ξ))
  have hF (ω : Config V) : F {i : S | (i : Sym2 V) ∈ ω} =
      if A ∈ K L ω then w else 0 := by
    unfold F
    apply if_congr (clusterFamily_mem_congr_touching K hK L A ?_) rfl rfl
    intro a ha b
    have hs : s(a, b) ∈ S := ⟨a, Sym2.mem_iff.mpr (Or.inl rfl), ha⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  have hG (ω : Config V) : G {i : T | (i : Sym2 V) ∈ ω} = g (K (L \ A) ω) := by
    unfold G
    congr 1
    apply clusterFamily_congr_internal K hK
    intro a ha b hb
    have ht : s(a, b) ∈ T := by
      intro i hi
      rcases Sym2.mem_iff.mp hi with rfl | rfl
      exacts [ha, hb]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  have hi := PercLib.Probability.prodBernoulli_indepFun_block_observables q S T hST F G
    (measurable_of_countable _) (measurable_of_countable _)
  have he := hi.integral_fun_mul_eq_mul_integral
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable
  simpa only [hF, hG, law] using he

omit [Fintype V] in
private theorem clusterFamily_card_le (L : Finset V) (ω : Config V) :
    (K L ω).card ≤ L.card := by
  calc
    (K L ω).card = ∑ A ∈ K L ω, 1 := by simp
    _ ≤ ∑ A ∈ K L ω, A.card := Finset.sum_le_sum fun A hA =>
      (clusterFamily_nonempty_subset K hK hA).1.card_pos
    _ = ((K L ω).biUnion id).card := (Finset.card_biUnion
      (clusterFamily_pairwise_disjoint K hK L ω)).symm
    _ ≤ L.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
      exact (clusterFamily_nonempty_subset K hK hA).2 hxA)

omit [Fintype V] [DecidableEq V] hK in
private theorem sum_cluster_sizes_apply_le {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    {f : ℕ → ℝ} {N : ℕ} (hf : ∀ n ≤ N, 0 ≤ f n) (hzero : f 0 = 0)
    (hadd : ∀ u v, u + v ≤ N → f u + f v ≤ f (u + v))
    {B : ℕ} (hB : B ≤ N) (h : ∑ i ∈ s, a i ≤ B) :
    ∑ i ∈ s, f (a i) ≤ f B := by
  classical
  have step : ∀ t : Finset ι, (∑ i ∈ t, a i) ≤ N →
      (∑ i ∈ t, f (a i)) ≤ f (∑ i ∈ t, a i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [hzero]
    | insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      intro hsum
      exact (add_le_add_right (ih ((Nat.le_add_left _ _).trans hsum)) (f (a j))).trans
        (hadd (a j) _ hsum)
  have hs := step s (h.trans hB)
  refine hs.trans ?_
  obtain ⟨m, hm⟩ := Nat.le.dest h
  have hh := hadd (∑ i ∈ s, a i) m (hm ▸ hB)
  rw [hm] at hh
  exact (le_add_of_nonneg_right (hf m ((Nat.le_add_left _ _).trans (hm ▸ hB)))).trans hh

private theorem sum_cluster_weights_le_full (ω : Config V) (L : Finset V)
    (f : ℕ → ℝ) (hf : ∀ n ≤ Fintype.card V, 0 ≤ f n) (hzero : f 0 = 0)
    (hadd : ∀ u v, u + v ≤ Fintype.card V → f u + f v ≤ f (u + v)) :
    (∑ A ∈ K L ω, f A.card) ≤ ∑ B ∈ K Finset.univ ω, f B.card := by
  classical
  let parent (A : Finset V) : Finset V := if ha : A ∈ K L ω then
    Classical.choose (clusterFamily_subset_full K hK ha) else ∅
  have hparent (A : Finset V) (ha : A ∈ K L ω) :
      parent A ∈ K Finset.univ ω ∧ A ⊆ parent A := by
    simpa only [parent, dite_eq_left ha] using
      Classical.choose_spec (clusterFamily_subset_full K hK ha)
  rw [← Finset.sum_fiberwise_of_maps_to (fun A ha => (hparent A ha).1) (fun A => f A.card)]
  refine Finset.sum_le_sum fun B _ => ?_
  apply sum_cluster_sizes_apply_le _ _ hf hzero hadd (Finset.card_le_univ _)
  let parts := (K L ω).filter (fun A => parent A = B)
  have hparts : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA D hD hne
    exact clusterFamily_pairwise_disjoint K hK _ ω
      (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hD).1 hne
  change (∑ A ∈ parts, A.card) ≤ B.card
  have hc : (∑ A ∈ parts, A.card) = (parts.biUnion id).card :=
    (Finset.card_biUnion hparts).symm
  rw [hc]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨hA', he⟩ := Finset.mem_filter.mp hA
  exact he ▸ (hparent A hA').2 haA

end Families

private theorem sum_powersetCard_erase_mul {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (k : ℕ) :
    (k + 1 : ℝ) * (∑ B ∈ s.powersetCard (k + 1), ∏ b ∈ B, w b) =
      ∑ a ∈ s, w a * ∑ B ∈ (s.erase a).powersetCard k, ∏ b ∈ B, w b := by
  have hi (a : ι) (ha : a ∈ s) :
      w a * (∑ B ∈ (s.erase a).powersetCard k, ∏ b ∈ B, w b) =
        ∑ B ∈ s.powersetCard (k + 1) with a ∈ B, ∏ b ∈ B, w b := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun B _ => insert a B) ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨hBs, hc⟩ := Finset.mem_powersetCard.mp hB
      have hn : a ∉ B := fun h => Finset.notMem_erase a s (hBs h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset ha (hBs.trans (Finset.erase_subset _ _)),
          (Finset.card_insert_of_notMem hn).trans (congrArg (· + 1) hc)⟩,
        Finset.mem_insert_self _ _⟩
    · intro B hB C hC he
      have hn {D : Finset ι} (hD : D ∈ (s.erase a).powersetCard k) : a ∉ D :=
        fun h => Finset.notMem_erase a s ((Finset.mem_powersetCard.mp hD).1 h)
      simpa only [Finset.erase_insert (hn hB), Finset.erase_insert (hn hC)]
        using congrArg (fun D => D.erase a) he
    · intro B hB
      obtain ⟨hBk, haB⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBs, hc⟩ := Finset.mem_powersetCard.mp hBk
      refine ⟨B.erase a, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase haB⟩
      · exact fun b hb => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hb).1, hBs (Finset.mem_of_mem_erase hb)⟩
      · exact Nat.add_right_cancel ((Finset.card_erase_add_one haB).trans hc)
    · intro B hB
      rw [Finset.prod_insert (fun h => Finset.notMem_erase a s
        ((Finset.mem_powersetCard.mp hB).1 h))]
  rw [Finset.sum_congr rfl hi]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [← Finset.sum_filter]
  obtain ⟨hBs, hc⟩ := Finset.mem_powersetCard.mp hB
  have hfil : s.filter (fun a => a ∈ B) = B := by
    ext a
    simp only [Finset.mem_filter, and_iff_right_of_imp (fun h => hBs h)]
  rw [hfil, Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_one]

private theorem sum_weighted_powersetCard_eq_sum_range {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) {N : ℕ} (hN : s.card ≤ N) :
    ∏ a ∈ s, (1 + w a) =
      ∑ k ∈ Finset.range (N + 1), ∑ B ∈ s.powersetCard k, ∏ b ∈ B, w b := by
  rw [Finset.prod_one_add]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (N + 1))
    (fun B hB => Finset.mem_range.mpr
      ((Finset.card_le_card (Finset.mem_powerset.mp hB)).trans_lt (Nat.lt_succ_of_le hN)))]
  simp only [Finset.powersetCard_eq_filter]

section Expectation

variable [Fintype V] [DecidableEq V]
variable (K : Finset V → Config V → Finset (Finset V))
variable (hK : ∀ L ω A, A ∈ K L ω ↔ ∃ x ∈ L, localCluster ω (L : Set V) x = (A : Set V))

include hK

private theorem integral_cluster_powersetCard_le (q : Sym2 V → unitInterval)
    (f : ℕ → ℝ) (hf : ∀ n ≤ Fintype.card V, 0 ≤ f n) (hzero : f 0 = 0)
    (hadd : ∀ u v, u + v ≤ Fintype.card V → f u + f v ≤ f (u + v)) :
    let U := ∫ ω, ∑ A ∈ K Finset.univ ω, f A.card ∂law q
    ∀ (k : ℕ) (L : Finset V),
      (∫ ω, ∑ B ∈ (K L ω).powersetCard k, ∏ b ∈ B, f b.card ∂law q) ≤
        U ^ k / (k.factorial : ℝ) := by
  classical
  intro U k
  let weight (A : Finset V) : ℝ := f A.card
  let term (k : ℕ) (F : Finset (Finset V)) : ℝ :=
    ∑ B ∈ F.powersetCard k, ∏ b ∈ B, weight b
  change ∀ L : Finset V, (∫ ω, term k (K L ω) ∂law q) ≤ U ^ k / (k.factorial : ℝ)
  induction k with
  | zero => intro L; simp [term, integral_const]
  | succ k ih =>
    intro L
    let J := U ^ k / (k.factorial : ℝ)
    have hw (A : Finset V) : 0 ≤ weight A := hf _ (Finset.card_le_univ _)
    have hU : 0 ≤ U := integral_nonneg fun ω => Finset.sum_nonneg fun A _ => hw A
    have hJ : 0 ≤ J := div_nonneg (pow_nonneg hU _) (by positivity)
    have I (ω : Config V) : (k + 1 : ℝ) * term (k + 1) (K L ω) =
        ∑ A : Finset V, (if A ∈ K L ω then weight A else 0) * term k (K (L \ A) ω) := by
      rw [show term (k + 1) (K L ω) =
        (∑ B ∈ (K L ω).powersetCard (k + 1), ∏ b ∈ B, weight b) from rfl,
        sum_powersetCard_erase_mul]
      simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [clusterFamily_erase K hK hA]
    have hmass : (∑ A : Finset V, ∫ ω, (if A ∈ K L ω then weight A else 0) ∂law q) ≤ U := by
      rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact integral_mono (Integrable.of_finite) (Integrable.of_finite)
        (fun ω => sum_cluster_weights_le_full K hK ω L f hf hzero hadd)
    have hmul : (k + 1 : ℝ) * (∫ ω, term (k + 1) (K L ω) ∂law q) ≤ U * J := by
      calc
        _ = ∑ A : Finset V,
            (∫ ω, if A ∈ K L ω then weight A else 0 ∂law q) *
              (∫ ω, term k (K (L \ A) ω) ∂law q) := by
          rw [← integral_const_mul]
          simp_rw [I]
          rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
          simp_rw [integral_cluster_indicator_mul K hK]
        _ ≤ ∑ A : Finset V, (∫ ω, if A ∈ K L ω then weight A else 0 ∂law q) * J := by
          refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (ih (L \ A)) ?_
          exact integral_nonneg fun ω => by split_ifs <;> simp [hw]
        _ ≤ U * J := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmass hJ
    apply (le_div_iff₀ (show 0 < (k.succ.factorial : ℝ) by positivity)).2
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← mul_assoc, mul_comm _ (k + 1 : ℝ)]
    have hh := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (k.factorial : ℝ) by positivity)
    convert hh using 1
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    dsimp only [J]
    rw [pow_succ]
    field_simp

end Expectation

open Classical in
/-- The expected product of one plus a nonnegative superadditive cluster weight is
bounded by the exponential series cut off at the number of vertices. -/
theorem integral_cluster_weight_prod_le_exp_partial_sum [Fintype V] [Nonempty V]
    (q : Sym2 V → unitInterval) (f : ℕ → ℝ) (hf : ∀ n ≤ Fintype.card V, 0 ≤ f n)
    (hzero : f 0 = 0) (hadd : ∀ u v, u + v ≤ Fintype.card V → f u + f v ≤ f (u + v)) :
    let K (ω : Config V) := (Finset.univ : Finset V).image
      (fun x => Finset.univ.filter (fun y => y ∈ cluster ω x))
    let U := ∫ ω, ∑ A ∈ K ω, f A.card ∂law q
    let seriesSum := ∑ k ∈ Finset.range (Fintype.card V + 1), U ^ k / (k.factorial : ℝ)
    (∫ ω, ∏ A ∈ K ω, (1 + f A.card) ∂law q) ≤ seriesSum ∧ seriesSum ≤ Real.exp U := by
  classical
  intro K U seriesSum
  let family (L : Finset V) (ω : Config V) :=
    L.image (fun v => Finset.univ.filter (fun y => y ∈ localCluster ω (L : Set V) v))
  have hfamily (L : Finset V) (ω : Config V) (A : Finset V) :
      A ∈ family L ω ↔ ∃ x ∈ L, localCluster ω (L : Set V) x = (A : Set V) := by
    simp only [family, Finset.mem_image]
    refine exists_congr fun x => and_congr_right' ?_
    have hset : ((Finset.univ.filter (fun y => y ∈ localCluster ω (L : Set V) x) :
        Finset V) : Set V) = localCluster ω (L : Set V) x := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.coe_inj, hset]
  have huniv : family Finset.univ = K := by
    funext ω
    simp only [family, K, Finset.coe_univ, localCluster_univ]
  have hc (k : ℕ) := integral_cluster_powersetCard_le family hfamily q f hf hzero hadd k Finset.univ
  simp only [huniv] at hc
  have hh (ω : Config V) : (K ω).card ≤ Fintype.card V := by
    rw [← huniv, ← Finset.card_univ]
    exact clusterFamily_card_le family hfamily Finset.univ ω
  constructor
  · simp_rw [sum_weighted_powersetCard_eq_sum_range _ _ (hh _)]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    exact Finset.sum_le_sum fun k _ => hc k
  · exact Real.sum_le_exp_of_nonneg
      (integral_nonneg fun ω => Finset.sum_nonneg fun A _ => hf _ (Finset.card_le_univ _)) _

private theorem integral_mul_le_sqrt_mul_sqrt_of_finite
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (u v : Ω → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (∫ x, u x * v x ∂μ) ≤
      Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  classical
  have hLp (f : Ω → ℝ) : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable (∑ x, ‖f x‖)
      (ae_of_all _ fun x => Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x))
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hLp u) (hLp v)
  simpa only [Real.norm_of_nonneg (hu _), Real.norm_of_nonneg (hv _), Real.sqrt_eq_rpow,
    Real.rpow_two] using h

private theorem exp_sub_one_le_mul_exp_real (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_mul, neg_mul, one_mul] at h
  linarith

open Classical in
/-- The exponential moment of normalized squared cluster mass is bounded by the exponential
of the first cluster sum, which in turn is bounded by Cauchy–Schwarz using the largest cluster. -/
theorem integral_exp_cluster_mass_le [Fintype V] [Nonempty V]
    (q : Sym2 V → unitInterval) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    let K (ω : Config V) := (Finset.univ : Finset V).image
      (fun x => Finset.univ.filter (fun y => y ∈ cluster ω x))
    let S (ω : Config V) := (∑ C ∈ K ω, (C.card : ℝ) ^ 2) / a ^ 2
    let R (ω : Config V) := (↑((K ω).sup (Finset.card : Finset V → ℕ)) : ℝ) / a
    let U := ∫ ω, ∑ C ∈ K ω, (Real.exp (t * (C.card : ℝ) ^ 2 / a ^ 2) - 1) ∂law q
    (∫ ω, Real.exp (t * S ω) ∂law q) ≤ Real.exp U ∧
      Real.exp U ≤ Real.exp
        (t * Real.sqrt (∫ ω, S ω ^ 2 ∂law q) *
          Real.sqrt (∫ ω, Real.exp (2 * t * R ω ^ 2) ∂law q)) := by
  classical
  intro K S R U
  let x (n : ℕ) := t * (n : ℝ) ^ 2 / a ^ 2
  let f (n : ℕ) := Real.exp (x n) - 1
  have hx (n : ℕ) : 0 ≤ x n := by dsimp only [x]; positivity
  have hnonneg (n : ℕ) : 0 ≤ f n := sub_nonneg.mpr (Real.one_le_exp (hx n))
  have hzero : f 0 = 0 := by simp [f, x]
  have hadd (u v : ℕ) : f u + f v ≤ f (u + v) := by
    have h₁ : x u + x v ≤ x (u + v) := by
      dsimp only [x]
      have hp : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≤ ((u : ℝ) + v) ^ 2 := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (Nat.cast_nonneg (α := ℝ) v)]
      rw [← add_div, ← mul_add, Nat.cast_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp ht) (sq_nonneg a)
    have h₂ := Real.exp_le_exp.mpr h₁
    rw [Real.exp_add] at h₂
    have h₃ := mul_nonneg (hnonneg u) (hnonneg v)
    dsimp only [f] at h₃ ⊢
    nlinarith only [h₂, h₃]
  have hK (ω : Config V) : (∑ C ∈ K ω, x C.card) = t * S ω := by
    dsimp only [x, S]
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  have hprod (ω : Config V) : Real.exp (t * S ω) = ∏ C ∈ K ω, (1 + f C.card) := by
    rw [← hK, Real.exp_sum]
    exact Finset.prod_congr rfl (fun C _ => by dsimp only [f]; ring)
  constructor
  · simp_rw [hprod]
    exact (integral_cluster_weight_prod_le_exp_partial_sum q f
      (fun n _ => hnonneg n) hzero (fun u v _ => hadd u v)).1.trans
      (integral_cluster_weight_prod_le_exp_partial_sum q f
        (fun n _ => hnonneg n) hzero (fun u v _ => hadd u v)).2
  · apply Real.exp_le_exp.mpr
    let E (ω : Config V) := Real.exp (t * R ω ^ 2)
    have hposS (ω : Config V) : 0 ≤ S ω :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg a)
    have hposE (ω : Config V) : 0 ≤ E ω := (Real.exp_pos _).le
    have hpoint (ω : Config V) : (∑ C ∈ K ω, f C.card) ≤ t * (S ω * E ω) := by
      rw [← mul_assoc, ← hK, Finset.sum_mul]
      refine Finset.sum_le_sum fun C hC => ?_
      apply (exp_sub_one_le_mul_exp_real _).trans
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hx _)
      have hcard : (C.card : ℝ) ≤ (↑((K ω).sup (Finset.card : Finset V → ℕ)) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := Finset.card) hC
      dsimp only [x, R]
      rw [div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) ht) (sq_nonneg a)
    have hi : U ≤ t * ∫ ω, S ω * E ω ∂law q := by
      rw [← integral_const_mul]
      exact integral_mono Integrable.of_finite Integrable.of_finite hpoint
    have hh := integral_mul_le_sqrt_mul_sqrt_of_finite (law q) S E hposS hposE
    have hE (ω : Config V) : E ω ^ 2 = Real.exp (2 * t * R ω ^ 2) := by
      dsimp only [E]
      rw [← Real.exp_nat_mul]
      norm_num [mul_assoc]
    simp_rw [hE] at hh
    rw [mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left hh ht)

end PercLib.Percolation.Bond
