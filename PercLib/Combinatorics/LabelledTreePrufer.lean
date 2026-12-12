/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Prüfer codes for labelled trees

## Main results

* `SimpleGraph.IsTree.induce_compl_singleton_of_degree_eq_one`: deleting a leaf from a
  tree leaves a tree on the remaining vertices.
* `SimpleGraph.existsUnique_adj_and_card_erase_add_one_of_induce_degree_eq_one`: one
  deletion step records the neighbor's original label and removes exactly one label.
* `SimpleGraph.IsTree.induce_erase_of_induce_neighborSet_ncard_eq_one`: erasing such a
  leaf preserves the induced-tree invariant on the original labels.
-/

namespace SimpleGraph

public section

/-- Deleting a degree-one vertex from a tree leaves a tree on the remaining vertices. -/
theorem IsTree.induce_compl_singleton_of_degree_eq_one {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {v : V} [Fintype ↑(G.neighborSet v)] (hdeg : G.degree v = 1) :
    (G.induce {v}ᶜ).IsTree :=
  ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdeg, hG.isAcyclic.induce _⟩

/-- A degree-one vertex in the graph induced by `S` has a unique neighbor carrying an
original label in `S`, and erasing the leaf removes exactly one label. -/
theorem existsUnique_adj_and_card_erase_add_one_of_induce_degree_eq_one {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} (S : Finset V) {v : V} (hv : v ∈ S)
    (hdeg : ((G.induce (↑S : Set V)).neighborSet ⟨v, hv⟩).ncard = 1) :
    (∃! w : V, w ∈ S ∧ G.Adj v w) ∧ (S.erase v).card + 1 = S.card := by
  constructor
  · obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdeg
    refine ⟨w, ⟨w.property, ?_⟩, fun y hy ↦ ?_⟩
    · change w ∈ (G.induce (↑S : Set V)).neighborSet ⟨v, hv⟩
      simp [hw]
    · have hy' : (⟨y, hy.1⟩ : (↑S : Set V)) ∈
          (G.induce (↑S : Set V)).neighborSet ⟨v, hv⟩ := hy.2
      rw [hw] at hy'
      exact congrArg Subtype.val (Set.mem_singleton_iff.mp hy')
  · exact Finset.card_erase_add_one hv

/-- If the graph induced by `S` is a tree and `v` is a leaf of that induced graph, then
the graph induced by `S.erase v` is again a tree. The remaining vertices keep their
original labels in `V`. -/
theorem IsTree.induce_erase_of_induce_neighborSet_ncard_eq_one {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} (S : Finset V) {v : V} (hv : v ∈ S)
    (hT : (G.induce (↑S : Set V)).IsTree)
    (hdeg : ((G.induce (↑S : Set V)).neighborSet ⟨v, hv⟩).ncard = 1) :
    (G.induce (↑(S.erase v) : Set V)).IsTree := by
  let H := G.induce (↑S : Set V)
  let vS : (↑S : Set V) := ⟨v, hv⟩
  let _ : Fintype ↑(H.neighborSet vS) := Fintype.ofFinite _
  have hdegree : H.degree vS = 1 := by
    rw [← ncard_neighborSet]
    exact hdeg
  have hdelete : (H.induce {vS}ᶜ).IsTree :=
    hT.induce_compl_singleton_of_degree_eq_one hdegree
  let e : (↑(S.erase v) : Set V) ≃ ({vS}ᶜ : Set (↑S : Set V)) :=
    { toFun := fun x ↦
        ⟨⟨x, (Finset.mem_erase.mp x.property).2⟩, by
          simpa [vS] using (Finset.mem_erase.mp x.property).1⟩
      invFun := fun x ↦
        ⟨x.1, Finset.mem_erase.mpr ⟨by
          intro hx
          apply x.2
          ext
          exact hx, x.1.property⟩⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun x ↦ by ext; rfl }
  let iso : G.induce (↑(S.erase v) : Set V) ≃g H.induce {vS}ᶜ :=
    { __ := e
      map_rel_iff' := by rfl }
  exact iso.isTree_iff.mpr hdelete

end

end SimpleGraph
