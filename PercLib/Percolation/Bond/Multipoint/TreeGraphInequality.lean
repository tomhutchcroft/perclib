/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterTails
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import PercLib.Combinatorics.TreeSplitting

/-!
# Finite witnesses for the multipoint tree-graph inequality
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

end PercLib.Percolation.Bond
