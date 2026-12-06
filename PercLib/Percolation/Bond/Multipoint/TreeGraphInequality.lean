/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterTails
public import PercLib.Percolation.Bond.Multipoint.Defs
import PercLib.Percolation.Bond.Multipoint.ShapeCount
import PercLib.Percolation.Bond.Multipoint.TrivalentCount
import PercLib.Probability.CountableBK
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PercLib.Combinatorics.TreeSplitting

/-!
# The multipoint tree-graph inequality

Finite connectivity witnesses are assembled into a leaf-labelled trivalent tree. A path from
a new mark is stopped at the first vertex on an existing edge path, which is split at that
vertex. Grafting the new leaf therefore keeps the physical bonds of the edge paths disjoint,
even when some of the paths are empty. The countable BK inequality bounds the probability
for each shape and each choice of internal positions, and the union bound sums these terms.
-/

public section

namespace PercLib.Percolation.Bond

/-- A finite family of pairwise connections has a common finite open-bond witness.
The family is indexed, so repeated marked vertices are allowed. -/
theorem exists_finset_of_pairwise_conn_marks {V ι : Type*} [Fintype ι]
    (x : ι → V) {ω : Config V} (h : ∀ i j, ω ∈ conn (x i) (x j)) :
    ∃ F : Finset (Sym2 V), (F : Config V) ⊆ ω ∧
      ∀ i j, (F : Config V) ∈ conn (x i) (x j) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ⟨∅, by simp, fun i ↦ (he.false i).elim⟩
  | inr hn =>
    let i₀ := Classical.choice hn
    obtain ⟨F, hF, hconn⟩ := exists_finset_of_forall_conn (x i₀)
      (Finset.univ.image x) (fun y hy ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact h i₀ i)
    have hx (i : ι) := hconn (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
    refine ⟨F, hF, fun i j ↦ conn_trans ?_ (hx j)⟩
    rw [conn_symm]
    exact hx i

/-- Pairwise connectivity is exhausted by configurations restricted to finite sets of bonds. -/
theorem pairwise_conn_marks_iff_exists_finset_restrict {V ι : Type*} [Fintype ι]
    (x : ι → V) (ω : Config V) :
    (∀ i j, ω ∈ conn (x i) (x j)) ↔
      ∃ F : Finset (Sym2 V), ∀ i j, ω ∩ (F : Config V) ∈ conn (x i) (x j) := by
  constructor
  · intro h
    obtain ⟨F, hF, hconn⟩ := exists_finset_of_pairwise_conn_marks x h
    exact ⟨F, fun i j ↦ conn_mono (Set.subset_inter hF Set.Subset.rfl) (hconn i j)⟩
  · rintro ⟨F, hF⟩ i j
    exact conn_mono Set.inter_subset_left (hF i j)

/-- A finite connected core admits a tree with separately labelled leaves attached at the marked
vertices. Different labels remain different leaves even when their attachments coincide. -/
theorem exists_tree_with_marked_leaves {W ι : Type*} [Finite W] [Finite ι]
    {H : SimpleGraph W} (hH : H.Connected) (x : ι → W) :
    ∃ T : SimpleGraph (ι ⊕ W), T.IsTree ∧
      (∀ i v, T.Adj (Sum.inl i) v ↔ v = Sum.inr (x i)) ∧
      ∀ u v, T.Adj (Sum.inr u) (Sum.inr v) → H.Adj u v := by
  let r : (ι ⊕ W) → (ι ⊕ W) → Prop
    | .inl i, .inr v => x i = v
    | .inr u, .inr v => H.Adj u v
    | _, _ => False
  let G := SimpleGraph.fromRel r
  have hleaf (i : ι) (v : ι ⊕ W) : G.Adj (Sum.inl i) v ↔ v = Sum.inr (x i) := by
    cases v <;> simp [G, r, eq_comm]
  have hcore (u v : W) : G.Adj (Sum.inr u) (Sum.inr v) ↔ H.Adj u v := by
    change (_ ≠ _ ∧ (H.Adj u v ∨ H.Adj v u)) ↔ _
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · exact fun h ↦ ⟨by simpa using h.ne, Or.inl h⟩
  let f : H →g G := ⟨Sum.inr, fun {_ _} h ↦ (hcore _ _).mpr h⟩
  obtain ⟨w⟩ := hH.nonempty
  have hroot : ∀ v : ι ⊕ W, G.Reachable v (.inr w)
    | .inr v => (hH v w).map f
    | .inl i => ((hleaf i (.inr (x i))).mpr rfl).reachable.trans ((hH (x i) w).map f)
  have : Nonempty (ι ⊕ W) := ⟨.inr w⟩
  have hG : G.Connected := ⟨fun a b ↦ (hroot a).trans (hroot b).symm⟩
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  refine ⟨T, hT, ?_, fun u v hv ↦ (hcore u v).mp (hTG hv)⟩
  intro i v
  constructor
  · exact fun h ↦ (hleaf i v).mp (hTG h)
  · rintro rfl
    have : Nontrivial (ι ⊕ W) := ⟨⟨.inl i, .inr (x i), by simp⟩⟩
    obtain ⟨v, hv⟩ := hT.connected.preconnected.exists_adj_of_nontrivial (.inl i)
    rwa [(hleaf i v).mp (hTG hv)] at hv

/-- Pairwise connected marks admit a finite tree with one distinct leaf per label.
Core edges lie in a finite open-bond witness. Each label edge has the same spatial
mark at its two ends and therefore needs no open bond. -/
theorem exists_finite_tree_of_pairwise_conn_marks {V ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → V) {ω : Config V} (h : ∀ i j, ω ∈ conn (x i) (x j)) :
    ∃ (F : Finset (Sym2 V)) (S : Set V), (F : Config V) ⊆ ω ∧ S.Finite ∧
      ∃ (m : ι → S) (T : SimpleGraph (ι ⊕ S)), (∀ i, (m i : V) = x i) ∧ T.IsTree ∧
        (∀ i v, T.Adj (Sum.inl i) v ↔ v = Sum.inr (m i)) ∧
        ∀ u v : S, T.Adj (Sum.inr u) (Sum.inr v) → s(u.val, v.val) ∈ F := by
  classical
  obtain ⟨F, hF, hconn⟩ := exists_finset_of_pairwise_conn_marks x h
  let a := x (Classical.choice (inferInstance : Nonempty ι))
  let G := openGraph (F : Config V)
  let C := G.connectedComponentMk a
  have hS : C.supp.Finite := by
    apply (Finset.finite_toSet (insert a (F.biUnion Sym2.toFinset))).subset
    intro v hv
    have hr : G.Reachable v a := SimpleGraph.ConnectedComponent.eq.mp hv
    by_cases hne : v = a
    · subst v
      exact Finset.mem_insert_self _ _
    · obtain ⟨e, he, hev⟩ := exists_mem_of_reachable_ne hr hne
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hev⟩)
  let m (i : ι) : C.supp := ⟨x i, SimpleGraph.ConnectedComponent.eq.mpr (hconn i _)⟩
  have : Finite C.supp := hS.to_subtype
  obtain ⟨T, hT, hleaf, hcore⟩ := exists_tree_with_marked_leaves C.connected_toSimpleGraph m
  refine ⟨F, C.supp, hF, hS, m, T, fun _ ↦ rfl, hT, hleaf, ?_⟩
  intro u v huv
  exact ((openGraph_adj_iff _ _ _).mp (hcore u v huv)).1

open MeasureTheory PercLib.Probability SimpleGraph TrivalentTree
open scoped BigOperators ENNReal

open Classical in
private theorem law_disjoint_conn_witness_le_prod_tau {V ι : Type*} [Countable V]
    (q : Sym2 V → unitInterval) (a b : ι → V) (s : Finset ι) :
    law q {ω | ∃ w : ι → Finset (Sym2 V),
        (∀ i ∈ s, (w i : Config V) ⊆ ω ∧ (w i : Config V) ∈ conn (a i) (b i)) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (w i) (w j))} ≤
      ∏ i ∈ s, tau q (a i) (b i) := by
  let E (t : Finset ι) : Set (Config V) := {ω | ∃ w : ι → Finset (Sym2 V),
    (∀ i ∈ t, (w i : Config V) ⊆ ω ∧ (w i : Config V) ∈ conn (a i) (b i)) ∧
    (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (w i) (w j))}
  change law q (E s) ≤ _
  have hupper (t : Finset ι) : IsUpperSet (E t) := by
    rintro ω η hωη ⟨w, hw, hd⟩
    exact ⟨w, fun i hi ↦ ⟨(hw i hi).1.trans hωη, (hw i hi).2⟩, hd⟩
  induction s using Finset.induction_on with
  | empty => simp [E]
  | @insert i t hi ih =>
    have hsub : E (insert i t) ⊆ disjointOccurrence (conn (a i) (b i)) (E t) := by
      rintro ω ⟨w, hw, hd⟩
      let W := t.biUnion w
      have hwt (j : ι) (hj : j ∈ t) := hw j (Finset.mem_insert_of_mem hj)
      refine (mem_disjointOccurrence_iff_open (isUpperSet_conn (a i) (b i)) (hupper t) ω).mpr
        ⟨w i, W, Finset.finite_toSet _, Finset.finite_toSet _, ?_,
          (hw i (Finset.mem_insert_self _ _)).1, ?_,
          (hw i (Finset.mem_insert_self _ _)).2, ?_⟩
      · refine Set.disjoint_left.mpr fun e hei heW ↦ ?_
        obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp heW
        exact Finset.disjoint_left.mp (hd i (Finset.mem_insert_self _ _)
          j (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))) hei hej
      · intro e he
        obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.mp he
        exact (hwt j hj).1 hej
      · exact ⟨w, fun j hj ↦ ⟨Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem w hj),
          (hwt j hj).2⟩, fun j hj k hk ↦ hd j (Finset.mem_insert_of_mem hj)
            k (Finset.mem_insert_of_mem hk)⟩
    rw [Finset.prod_insert hi]
    exact (measure_mono hsub).trans
      ((countable_profile_bk q (isUpperSet_conn (a i) (b i)) (hupper t)).trans
        (mul_le_mul_right ih _))


open Classical in
private theorem law_pairwise_conn_marks_le_sum_treeWeight_of_witness
    {V : Type*} [Countable V] (q : Sym2 V → unitInterval) (k : ℕ) (x : Fin k → V)
    (h : ∀ ω : Config V, (∀ i j, ω ∈ conn (x i) (x j)) →
      ∃ (T : TreeShape k) (z : Fin (k - 2) → V)
        (w : Sym2 (Fin k ⊕ Fin (k - 2)) → Finset (Sym2 V)),
        (∀ e ∈ T.out.1.edgeSet, (w e : Config V) ⊆ ω ∧
          (w e : Config V) ∈ conn (Sum.elim x z e.out.1) (Sum.elim x z e.out.2)) ∧
        (∀ e ∈ T.out.1.edgeSet, ∀ f ∈ T.out.1.edgeSet, e ≠ f → Disjoint (w e) (w f))) :
    law q {ω | ∀ i j, ω ∈ conn (x i) (x j)} ≤
      ∑' T : TreeShape k, treeWeight q x T.out.1 := by
  have : Finite (TreeShape k) := finite_treeShape k
  let E (T : TreeShape k) (z : Fin (k - 2) → V) : Set (Config V) :=
    {ω | ∃ w : Sym2 (Fin k ⊕ Fin (k - 2)) → Finset (Sym2 V),
      (∀ e ∈ T.out.1.edgeSet, (w e : Config V) ⊆ ω ∧
        (w e : Config V) ∈ conn (Sum.elim x z e.out.1) (Sum.elim x z e.out.2)) ∧
      (∀ e ∈ T.out.1.edgeSet, ∀ f ∈ T.out.1.edgeSet, e ≠ f → Disjoint (w e) (w f))}
  have hsub : {ω | ∀ i j, ω ∈ conn (x i) (x j)} ⊆ ⋃ T, ⋃ z, E T z := by
    intro ω hw
    obtain ⟨T, z, w, hw₁, hw₂⟩ := h ω hw
    exact Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨z, w, hw₁, hw₂⟩⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun T ↦ ?_))
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun z ↦ ?_)
  let G := T.out.1
  let ξ := Sum.elim x z
  have hb := law_disjoint_conn_witness_le_prod_tau q
    (fun e ↦ ξ e.out.1) (fun e ↦ ξ e.out.2) G.edgeFinset
  refine (show law q (E T z) ≤ ∏ e ∈ G.edgeFinset, tau q (ξ e.out.1) (ξ e.out.2) by
    simpa [E, G, ξ, mem_edgeFinset] using hb).trans_eq ?_
  rw [← coe_edgeFinset, finprod_mem_coe_finset]
  apply Finset.prod_congr rfl
  intro e _
  conv_rhs => rw [← e.out_eq]
  rfl


private theorem exists_treeShape_conn_witness_of_trivalent
    {V : Type*} {ω : Config V} {k : ℕ} (x : Fin k → V) (z : Fin (k - 2) → V)
    {G : SimpleGraph (Fin k ⊕ Fin (k - 2))} (hG : IsTrivalentTree k G)
    (w : Sym2 (Fin k ⊕ Fin (k - 2)) → Finset (Sym2 V))
    (hw : ∀ u v, G.Adj u v → (w s(u, v) : Config V) ⊆ ω ∧
      (w s(u, v) : Config V) ∈ conn (Sum.elim x z u) (Sum.elim x z v))
    (hd : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → Disjoint (w e) (w f)) :
    ∃ (T : TreeShape k) (z' : Fin (k - 2) → V)
      (w' : Sym2 (Fin k ⊕ Fin (k - 2)) → Finset (Sym2 V)),
      (∀ e ∈ T.out.1.edgeSet, (w' e : Config V) ⊆ ω ∧
        (w' e : Config V) ∈ conn (Sum.elim x z' e.out.1) (Sum.elim x z' e.out.2)) ∧
      (∀ e ∈ T.out.1.edgeSet, ∀ f ∈ T.out.1.edgeSet, e ≠ f → Disjoint (w' e) (w' f)) := by
  let T : TreeShape k := Quotient.mk _ ⟨G, hG⟩
  obtain ⟨φ, hφ⟩ := (treeShape_eq_iff).mp (show T = Quotient.mk _ T.out from
    (Quotient.out_eq T).symm)
  let ξ := Sum.elim x z
  let z' (j : Fin (k - 2)) := ξ (φ.symm (Sum.inr j))
  have heval (v : Fin k ⊕ Fin (k - 2)) : Sum.elim x z' v = ξ (φ.symm v) := by
    cases v with
    | inl i =>
      have hi : φ.symm (Sum.inl i) = Sum.inl i := by
        apply φ.injective
        rw [RelIso.apply_symm_apply, hφ i]
      simp [ξ, hi]
    | inr j => rfl
  let g := Sym2.map (φ.symm : (Fin k ⊕ Fin (k - 2)) → Fin k ⊕ Fin (k - 2))
  have hg : Function.Injective g := by
    intro e f hef
    have h := congrArg (Sym2.map (φ : (Fin k ⊕ Fin (k - 2)) → Fin k ⊕ Fin (k - 2))) hef
    simpa [g, Sym2.map_map, Function.comp_def, RelIso.apply_symm_apply, Sym2.map_id] using h
  have hadj {e} (he : e ∈ T.out.1.edgeSet) : T.out.1.Adj e.out.1 e.out.2 := by
    rwa [← mem_edgeSet, Sym2.mk, e.out_eq]
  have hmap (e) : g e = s(φ.symm e.out.1, φ.symm e.out.2) := by
    change Sym2.map _ e = _
    conv_lhs => rw [← e.out_eq]
    rfl
  have hmem {e} (he : e ∈ T.out.1.edgeSet) : g e ∈ G.edgeSet := by
    rw [hmap, mem_edgeSet]
    exact φ.symm.map_rel_iff.mpr (hadj he)
  refine ⟨T, z', w ∘ g, ?_, ?_⟩
  · intro e he
    rw [heval, heval]
    simpa only [Function.comp_apply, hmap] using hw _ _ (φ.symm.map_rel_iff.mpr (hadj he))
  · exact fun e he f hf hne ↦ hd _ (hmem he) _ (hmem hf) (fun h ↦ hne (hg h))


private theorem exists_walk_to_first_hit {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (S : Set V) (hv : v ∈ S) :
    ∃ z ∈ S, ∃ q : G.Walk u z, ∀ e ∈ q.edges, ∃ t ∈ e, t ∉ S := by
  classical
  induction p with
  | nil => exact ⟨_, hv, .nil, by simp⟩
  | @cons a b c hab p ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, .nil, by simp⟩
    · obtain ⟨z, hz, q, hq⟩ := ih hv
      refine ⟨z, hz, .cons hab q, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨a, Sym2.mem_mk_left _ _, ha⟩
      · exact hq e he

open Classical in
/-- A new path can attach to an existing path family without using its bonds.
The two pieces at the attachment vertex are edge-disjoint, including when one piece is empty. -/
private theorem exists_path_to_split_attachment {V ι : Type*} {G : SimpleGraph V}
    {u : V} {a b : ι → V} (p : ∀ i, G.Path (a i) (b i)) {i₀ : ι}
    (hu : G.Reachable u (a i₀)) :
    ∃ (i : ι) (z : V) (hz : z ∈ (p i : G.Walk (a i) (b i)).support) (r : G.Path u z),
      (∀ j, (r : G.Walk u z).edges.Disjoint (p j : G.Walk (a j) (b j)).edges) ∧
      ((p i : G.Walk (a i) (b i)).takeUntil z hz).edges.Disjoint
        ((p i : G.Walk (a i) (b i)).dropUntil z hz).edges := by
  classical
  let S : Set V := {v | ∃ i, v ∈ (p i : G.Walk (a i) (b i)).support}
  have hS : a i₀ ∈ S := ⟨i₀, Walk.start_mem_support _⟩
  obtain ⟨z, hz, q, hq⟩ := exists_walk_to_first_hit hu.some S hS
  obtain ⟨i, hi⟩ := hz
  refine ⟨i, z, hi, q.toPath, ?_, (p i).property.isTrail.disjoint_edges_takeUntil_dropUntil hi⟩
  intro j e heq hep
  obtain ⟨t, hte, ht⟩ := hq e (q.edges_bypass_subset_edges heq)
  exact ht ⟨j, (p j : G.Walk (a j) (b j)).mem_support_of_mem_edges hep hte⟩


private theorem graft_edge_cases {n : ℕ} {X : SimpleGraph (Vtx n)} {u v : Vtx n}
    {e : Sym2 (Vtx (n + 1))} (he : e ∈ (graft X s(u, v)).edgeSet) :
    e = s(Sum.inr 0, Sum.inl 0) ∨
      e = s(Sum.inr 0, embed n u) ∨ e = s(Sum.inr 0, embed n v) ∨
      ∃ f ∈ X.edgeSet, f ≠ s(u, v) ∧ e = f.map (embed n) := by
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet] at he
    rcases vtx_cases a with rfl | rfl | ⟨c, rfl⟩ <;>
      rcases vtx_cases b with rfl | rfl | ⟨d, rfl⟩
    · exact (he.ne rfl).elim
    · exact Or.inl (Sym2.eq_swap)
    · exact (graft_not_adj_leaf_embed he).elim
    · exact Or.inl rfl
    · exact (he.ne rfl).elim
    · have hd := graft_adj_hub_embed.mp he
      rcases Sym2.mem_iff.mp hd with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (graft_not_adj_embed_leaf he).elim
    · have hc := graft_adj_embed_hub.mp he
      rcases Sym2.mem_iff.mp hc with rfl | rfl
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · obtain ⟨hcd, hn⟩ := graft_adj_embed.mp he
      refine Or.inr (Or.inr (Or.inr ⟨s(c, d), hcd, ?_, rfl⟩))
      intro h
      apply hn
      rw [← h]
      exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩

private theorem conn_of_walk_edges {V : Type*} {ω : Config V} {u v : V}
    (p : (openGraph ω).Walk u v) :
    ∃ F : Finset (Sym2 V), (F : Config V) ⊆ ω ∧ (F : Config V) ∈ conn u v ∧
      ∀ e, e ∈ F ↔ e ∈ p.edges := by
  classical
  have he (e : Sym2 V) (h : e ∈ p.edges) := p.edges_subset_edgeSet h
  refine ⟨p.edges.toFinset, ?_, ?_, fun _ ↦ List.mem_toFinset⟩
  · intro e h
    have hh := he e (List.mem_toFinset.mp h)
    induction e using Sym2.ind with
    | h a b => exact ((openGraph_adj_iff ω _ _).mp (show (openGraph ω).Adj a b from hh)).1
  · refine ⟨p.transfer _ (fun e h ↦ ?_)⟩
    have hh := he e h
    induction e using Sym2.ind with
    | h a b =>
      exact (openGraph_adj_iff _ _ _).mpr
        ⟨List.mem_toFinset.mpr h, (show (openGraph ω).Adj a b from hh).ne⟩


private theorem exists_graft_disjoint_family {α : Type*} {n : ℕ}
    {X : SimpleGraph (Vtx n)} {u v : Vtx n} (huv : u ≠ v)
    (w : Sym2 (Vtx n) → Finset α) (A B C : Finset α)
    (hw : ∀ e ∈ X.edgeSet, ∀ f ∈ X.edgeSet, e ≠ f → Disjoint (w e) (w f))
    (he : s(u, v) ∈ X.edgeSet) (hA : A ⊆ w s(u, v)) (hB : B ⊆ w s(u, v))
    (hAB : Disjoint A B) (hC : ∀ e ∈ X.edgeSet, Disjoint C (w e)) :
    ∃ w' : Sym2 (Vtx (n + 1)) → Finset α,
      w' s(Sum.inr 0, Sum.inl 0) = C ∧
      w' s(Sum.inr 0, embed n u) = A ∧
      w' s(Sum.inr 0, embed n v) = B ∧
      (∀ f, w' (f.map (embed n)) = w f) ∧
      ∀ e ∈ (graft X s(u, v)).edgeSet, ∀ f ∈ (graft X s(u, v)).edgeSet,
        e ≠ f → Disjoint (w' e) (w' f) := by
  classical
  let eC : Sym2 (Vtx (n + 1)) := s(Sum.inr 0, Sum.inl 0)
  let eA : Sym2 (Vtx (n + 1)) := s(Sum.inr 0, embed n u)
  let eB : Sym2 (Vtx (n + 1)) := s(Sum.inr 0, embed n v)
  let g := Function.invFun (embed n)
  have hg : Function.LeftInverse g (embed n) := Function.leftInverse_invFun (embed_injective n)
  let w' (e : Sym2 (Vtx (n + 1))) := if e = eC then C else if e = eA then A else
    if e = eB then B else w (e.map g)
  have hCA : eC ≠ eA := by simp [eC, eA]
  have hCB : eC ≠ eB := by simp [eC, eB]
  have hnAB : eA ≠ eB := by simp [eA, eB, huv]
  have hC' : w' eC = C := by simp [w']
  have hA' : w' eA = A := by simp [w', hCA.symm]
  have hB' : w' eB = B := by simp [w', hCB.symm, hnAB.symm]
  have hmap (f : Sym2 (Vtx n)) : w' (f.map (embed n)) = w f := by
    have hf : Sum.inr 0 ∉ f.map (embed n) := by simp [Sym2.mem_map]
    have hnC : f.map (embed n) ≠ eC :=
      fun h ↦ hf (h ▸ Sym2.mem_mk_left _ _)
    have hnA : f.map (embed n) ≠ eA :=
      fun h ↦ hf (h ▸ Sym2.mem_mk_left _ _)
    have hnB : f.map (embed n) ≠ eB :=
      fun h ↦ hf (h ▸ Sym2.mem_mk_left _ _)
    rw [show w' (f.map (embed n)) = w ((f.map (embed n)).map g) by
      simp [w', hnC, hnA, hnB], Sym2.map_map, show g ∘ embed n = id from funext hg,
      Sym2.map_id, id_eq]
  refine ⟨w', hC', hA', hB', hmap, ?_⟩
  intro e he' f hf' hne
  rcases graft_edge_cases he' with rfl | rfl | rfl | ⟨e₀, he₀, hne₀, rfl⟩ <;>
    rcases graft_edge_cases hf' with rfl | rfl | rfl | ⟨f₀, hf₀, hnf₀, rfl⟩
  all_goals try exact (hne rfl).elim
  all_goals repeat first | rw [hC'] | rw [hA'] | rw [hB'] | rw [hmap]
  · exact (hC _ he).mono_right hA
  · exact (hC _ he).mono_right hB
  · exact hC _ hf₀
  · exact ((hC _ he).mono_right hA).symm
  · exact hAB
  · exact (hw _ he _ hf₀ hnf₀.symm).mono_left hA
  · exact ((hC _ he).mono_right hB).symm
  · exact hAB.symm
  · exact (hw _ he _ hf₀ hnf₀.symm).mono_left hB
  · exact (hC _ he₀).symm
  · exact (hw _ he₀ _ he hne₀).mono_right hA
  · exact (hw _ he₀ _ he hne₀).mono_right hB
  · exact hw _ he₀ _ hf₀ (fun h ↦ hne (congrArg (Sym2.map (embed n)) h))


open Classical in
private theorem exists_graft_conn_witness {V : Type*} {ω : Config V} {n : ℕ}
    (x : Fin (n + 1 + 2) → V) (z : Fin n → V)
    {X : SimpleGraph (Vtx n)} (hX : IsTrivalentTree (n + 2) X)
    (w : Sym2 (Vtx n) → Finset (Sym2 V))
    (hw : ∀ a b, X.Adj a b → (w s(a, b) : Config V) ⊆ ω ∧
      (w s(a, b) : Config V) ∈ conn (Sum.elim (x ∘ Fin.succ) z a) (Sum.elim (x ∘ Fin.succ) z b))
    (hd : ∀ e ∈ X.edgeSet, ∀ f ∈ X.edgeSet, e ≠ f → Disjoint (w e) (w f))
    (hx : ω ∈ conn (x 0) (x (Fin.succ 0))) :
    ∃ (Y : SimpleGraph (Vtx (n + 1))) (z' : Fin (n + 1) → V)
      (w' : Sym2 (Vtx (n + 1)) → Finset (Sym2 V)), IsTrivalentTree (n + 1 + 2) Y ∧
      (∀ a b, Y.Adj a b → (w' s(a, b) : Config V) ⊆ ω ∧
        (w' s(a, b) : Config V) ∈ conn (Sum.elim x z' a) (Sum.elim x z' b)) ∧
      (∀ e ∈ Y.edgeSet, ∀ f ∈ Y.edgeSet, e ≠ f → Disjoint (w' e) (w' f)) := by
  let ξ := Sum.elim (x ∘ Fin.succ) z
  have hconn {a b : Vtx n} (p : X.Walk a b) : ω ∈ conn (ξ a) (ξ b) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons hab _ ih => exact conn_trans (conn_mono (hw _ _ hab).1 (hw _ _ hab).2) ih
  have hreach (a : Vtx n) : ω ∈ conn (x 0) (ξ a) :=
    conn_trans hx (hconn ((hX.isTree.connected (Sum.inl 0) a).some))
  have : Nontrivial (Vtx n) := ⟨⟨.inl 0, .inl 1, by simp⟩⟩
  obtain ⟨v₀, hv₀⟩ := hX.isTree.connected.preconnected.exists_adj_of_nontrivial (Sum.inl 0)
  let e₀ : X.edgeSet := ⟨s(Sum.inl 0, v₀), hv₀⟩
  have hp (e : X.edgeSet) :
      ∃ p : (openGraph ω).Path (ξ e.val.out.1) (ξ e.val.out.2),
        ∀ f ∈ p.val.edges, f ∈ w e.val := by
    let a := e.val.out.1
    let b := e.val.out.2
    have he : s(a, b) = e.val := e.val.out_eq
    have hab : X.Adj a b := by rw [← mem_edgeSet, he]; exact e.property
    obtain ⟨hs, hc⟩ := hw a b hab
    rw [he] at hs hc
    let p := hc.some.mapLe (openGraph_mono hs)
    refine ⟨p.toPath, fun f hf ↦ ?_⟩
    have hfp := p.edges_bypass_subset_edges hf
    rw [show p.edges = hc.some.edges from Walk.edges_mapLe_eq_edges _ _] at hfp
    have hfG := hc.some.edges_subset_edgeSet hfp
    induction f using Sym2.ind with
    | h v₁ v₂ => exact ((openGraph_adj_iff _ _ _).mp hfG).1
  choose p hp using hp
  obtain ⟨e, c, hc, r, hr, hsplit⟩ :=
    exists_path_to_split_attachment p (i₀ := e₀) (hreach _)
  let u := e.val.out.1
  let v := e.val.out.2
  have he : s(u, v) = e.val := e.val.out_eq
  have heX : s(u, v) ∈ X.edgeSet := he ▸ e.property
  have huv : X.Adj u v := heX
  let P := (p e).val
  obtain ⟨A, hAω, hAc, hA⟩ := conn_of_walk_edges (P.takeUntil c hc)
  obtain ⟨B, hBω, hBc, hB⟩ := conn_of_walk_edges (P.dropUntil c hc)
  obtain ⟨C, hCω, hCc, hC⟩ := conn_of_walk_edges r.val
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun f ha hb ↦
    hsplit ((hA f).mp ha) ((hB f).mp hb)
  let bnd (f : Sym2 (Vtx n)) : Finset (Sym2 V) :=
    if hf : f ∈ X.edgeSet then (p ⟨f, hf⟩).val.edges.toFinset else ∅
  have hbnd (f) (hf : f ∈ X.edgeSet) : bnd f = (p ⟨f, hf⟩).val.edges.toFinset :=
    dite_eq_left hf
  have hbndSub (f) (hf : f ∈ X.edgeSet) : bnd f ⊆ w f := by
    rw [hbnd f hf]
    exact fun g hg ↦ hp ⟨f, hf⟩ g (List.mem_toFinset.mp hg)
  have hAd : A ⊆ bnd s(u, v) := by
    rw [he, hbnd _ e.property]
    exact fun f hf ↦ List.mem_toFinset.mpr (P.edges_takeUntil_subset_edges hc ((hA f).mp hf))
  have hBd : B ⊆ bnd s(u, v) := by
    rw [he, hbnd _ e.property]
    exact fun f hf ↦ List.mem_toFinset.mpr (P.edges_dropUntil_subset_edges hc ((hB f).mp hf))
  have hbd : ∀ e ∈ X.edgeSet, ∀ f ∈ X.edgeSet, e ≠ f → Disjoint (bnd e) (bnd f) :=
    fun e he f hf hne ↦ (hd e he f hf hne).mono (hbndSub e he) (hbndSub f hf)
  have hCb (f) (hf : f ∈ X.edgeSet) : Disjoint C (bnd f) := by
    rw [hbnd f hf]
    exact Finset.disjoint_left.mpr fun e he hf' ↦ hr ⟨f, hf⟩ ((hC e).mp he)
      (List.mem_toFinset.mp hf')
  obtain ⟨w', hC', hA', hB', hw', hd'⟩ :=
    exists_graft_disjoint_family huv.ne bnd A B C hbd heX hAd hBd hAB hCb
  let Y := graft X s(u, v)
  let z' : Fin (n + 1) → V := Fin.cases c z
  let η := Sum.elim x z'
  have hη (a : Vtx n) : η (embed n a) = ξ a := by cases a <;> rfl
  have htransport {a b r s : Vtx (n + 1)} (h : s(a, b) = s(r, s))
      (h₀ : (w' s(r, s) : Config V) ⊆ ω ∧ (w' s(r, s) : Config V) ∈ conn (η r) (η s)) :
      (w' s(a, b) : Config V) ⊆ ω ∧ (w' s(a, b) : Config V) ∈ conn (η a) (η b) := by
    rw [h]
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₀
    · exact ⟨h₀.1, by rw [conn_symm]; exact h₀.2⟩
  refine ⟨Y, z', w', isTrivalentTree_graft hX heX, ?_, hd'⟩
  intro a b hab
  rcases graft_edge_cases (show s(a, b) ∈ Y.edgeSet from hab) with h | h | h | ⟨f, hf, _, h⟩
  · apply htransport h
    rw [hC']
    exact ⟨hCω, by rwa [conn_symm]⟩
  · apply htransport h
    rw [hA', hη]
    exact ⟨hAω, by rwa [conn_symm]⟩
  · apply htransport h
    rw [hB', hη]
    exact ⟨hBω, hBc⟩
  · induction f using Sym2.ind with
    | h r s =>
      apply htransport (r := embed n r) (s := embed n s) h
      rw [show s(embed n r, embed n s) = (s(r, s) : Sym2 (Vtx n)).map (embed n) from rfl,
        hw', hbnd _ hf, hη, hη]
      obtain ⟨_, hF, hc, heq⟩ := conn_of_walk_edges (p ⟨s(r, s), hf⟩).val
      have heq' : _ = (p ⟨s(r, s), hf⟩).val.edges.toFinset :=
        Finset.ext fun e ↦ (heq e).trans List.mem_toFinset.symm
      rw [← heq']
      -- The two orientations of the chosen edge give the same connection event.
      obtain h₁ | h₁ := Sym2.eq_iff.mp (show s((s(r, s) : Sym2 (Vtx n)).out.1,
        (s(r, s) : Sym2 (Vtx n)).out.2) = s(r, s) from (s(r, s) : Sym2 (Vtx n)).out_eq)
      · exact ⟨hF, by rwa [h₁.1, h₁.2] at hc⟩
      · exact ⟨hF, by rwa [h₁.1, h₁.2, conn_symm] at hc⟩


private theorem exists_trivalent_conn_witness {V : Type*} {ω : Config V}
    (n : ℕ) (x : Fin (n + 2) → V) (h : ∀ i j, ω ∈ conn (x i) (x j)) :
    ∃ (X : SimpleGraph (Vtx n)) (z : Fin n → V) (w : Sym2 (Vtx n) → Finset (Sym2 V)),
      IsTrivalentTree (n + 2) X ∧
      (∀ a b, X.Adj a b → (w s(a, b) : Config V) ⊆ ω ∧
        (w s(a, b) : Config V) ∈ conn (Sum.elim x z a) (Sum.elim x z b)) ∧
      (∀ e ∈ X.edgeSet, ∀ f ∈ X.edgeSet, e ≠ f → Disjoint (w e) (w f)) := by
  induction n with
  | zero =>
    obtain ⟨F, hF, hconn⟩ := exists_finset_of_mem_conn (h 0 1)
    let X : SimpleGraph (Vtx 0) := starGraph (Sum.inl 0)
    have hX : IsTrivalentTree 2 X := isTrivalentTree_two
    have hrev : (F : Config V) ∈ conn (x 1) (x 0) := by rw [conn_symm]; exact hconn
    have hpair (a b : Vtx 0) (hab : X.Adj a b) :
        (a = Sum.inl 0 ∧ b = Sum.inl 1) ∨ (a = Sum.inl 1 ∧ b = Sum.inl 0) := by
      cases a with
      | inr i => exact i.elim0
      | inl i =>
        cases b with
        | inr j => exact j.elim0
        | inl j =>
          fin_cases i <;> fin_cases j
          · exact (hab.ne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab.ne rfl).elim
    have hedge (e : Sym2 (Vtx 0)) (he : e ∈ X.edgeSet) :
        e = s(Sum.inl 0, Sum.inl 1) := by
      induction e using Sym2.ind with
      | h a b =>
        rcases hpair a b he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    refine ⟨X, Fin.elim0, fun _ ↦ F, hX, ?_, ?_⟩
    · intro a b hab
      rcases hpair a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hF, hconn⟩
      · exact ⟨hF, hrev⟩
    · exact fun e he f hf hne ↦ (hne ((hedge e he).trans (hedge f hf).symm)).elim
  | succ n ih =>
    obtain ⟨X, z, w, hX, hw, hd⟩ := ih (x ∘ Fin.succ) (fun i j ↦ h i.succ j.succ)
    exact exists_graft_conn_witness x z hX w hw hd (h 0 (Fin.succ 0))

/-- The multipoint tree-graph inequality for an arbitrary countable bond profile. -/
theorem law_forall_conn_le_sum_treeWeight
    {V : Type*} [Countable V] (q : Sym2 V → unitInterval)
    (k : ℕ) (x : Fin k → V) (hk : 2 ≤ k) :
    law q {ω | ∀ i j, ω ∈ conn (x i) (x j)} ≤
      ∑' T : TreeShape k, treeWeight q x T.out.1 := by
  apply law_pairwise_conn_marks_le_sum_treeWeight_of_witness
  intro ω h
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨G, z, w, hG, hw, hd⟩ := exists_trivalent_conn_witness n x h
  exact exists_treeShape_conn_witness_of_trivalent x z hG w hw hd

end PercLib.Percolation.Bond
