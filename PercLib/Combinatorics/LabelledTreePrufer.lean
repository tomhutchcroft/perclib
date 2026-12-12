/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Combinatorics.LabelledTreePrufer.Defs

/-!
# Prüfer codes for labelled trees

## Main results

* `SimpleGraph.IsTree.induce_compl_singleton_of_degree_eq_one`: deleting a leaf from a
  tree leaves a tree on the remaining vertices.
* `SimpleGraph.existsUnique_adj_and_card_erase_add_one_of_induce_degree_eq_one`: one
  deletion step records the neighbor's original label and removes exactly one label.
* `SimpleGraph.IsTree.induce_erase_of_induce_neighborSet_ncard_eq_one`: erasing such a
  leaf preserves the induced-tree invariant on the original labels.
* `SimpleGraph.IsTree.exists_least_induce_leaf_of_two_lt_card`: a remaining tree on
  more than two ordered labels has a least leaf.
* `SimpleGraph.IsTree.exists_least_leaf_step_of_two_lt_card`: one encoder step packages
  the least leaf, its unique neighbor, the successor tree and the cardinality decrease.
* `SimpleGraph.IsTree.exists_isPruferCodeList`: the recursive encoder produces a list of
  original neighbor labels of length two less than the initial label count.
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

/-- A tree induced on more than two linearly ordered labels has a least leaf, where
leastness refers to the original labels rather than a relabelling of the induced graph. -/
theorem IsTree.exists_least_induce_leaf_of_two_lt_card {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (S : Finset V) (hT : (G.induce (↑S : Set V)).IsTree)
    (hcard : 2 < S.card) :
    ∃ v : V, ∃ hv : v ∈ S,
      ((G.induce (↑S : Set V)).neighborSet ⟨v, hv⟩).ncard = 1 ∧
      ∀ w : V, ∀ hw : w ∈ S,
        ((G.induce (↑S : Set V)).neighborSet ⟨w, hw⟩).ncard = 1 → v ≤ w := by
  classical
  let H := G.induce (↑S : Set V)
  have hS : S.Nontrivial := Finset.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : Nontrivial (↑S : Set V) := hS.coe.coe_sort
  obtain ⟨u, hu⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hleaf : (H.neighborSet u).ncard = 1 := by
    rw [ncard_neighborSet]
    exact hu
  let leaves : Finset (↑S : Set V) :=
    Finset.univ.filter fun x ↦ (H.neighborSet x).ncard = 1
  have hleaves : leaves.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleaf⟩⟩
  let vS := leaves.min' hleaves
  have hvS : vS ∈ leaves := leaves.min'_mem hleaves
  refine ⟨vS, vS.property, (Finset.mem_filter.mp hvS).2, fun w hw hwleaf ↦ ?_⟩
  let wS : (↑S : Set V) := ⟨w, hw⟩
  have hwS : wS ∈ leaves :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwleaf⟩
  exact leaves.min'_le wS hwS

/-- One Prüfer-encoder step on more than two remaining labels: select the least leaf,
record its unique neighbor in the original label type, erase the leaf, and retain a tree
whose label set has cardinality one smaller. -/
theorem IsTree.exists_least_leaf_step_of_two_lt_card {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (S : Finset V) (hT : (G.induce (↑S : Set V)).IsTree)
    (hcard : 2 < S.card) :
    ∃ v : V, ∃ hv : v ∈ S, ∃ w : V,
      ((G.induce (↑S : Set V)).neighborSet ⟨v, hv⟩).ncard = 1 ∧
      (∀ z : V, ∀ hz : z ∈ S,
        ((G.induce (↑S : Set V)).neighborSet ⟨z, hz⟩).ncard = 1 → v ≤ z) ∧
      w ∈ S ∧ G.Adj v w ∧
      (∀ z : V, z ∈ S → G.Adj v z → z = w) ∧
      (G.induce (↑(S.erase v) : Set V)).IsTree ∧
      (S.erase v).card = S.card - 1 := by
  obtain ⟨v, hv, hleaf, hleast⟩ := hT.exists_least_induce_leaf_of_two_lt_card S hcard
  obtain ⟨⟨w, hw, huniq⟩, _⟩ :=
    existsUnique_adj_and_card_erase_add_one_of_induce_degree_eq_one S hv hleaf
  refine ⟨v, hv, w, hleaf, hleast, hw.1, hw.2, ?_,
    hT.induce_erase_of_induce_neighborSet_ncard_eq_one S hv hleaf,
    Finset.card_erase_of_mem hv⟩
  intro z hz hadj
  exact huniq z ⟨hz, hadj⟩

/-- Repeatedly deleting the least remaining leaf of a labelled tree produces a Prüfer
list of original neighbor labels, with one entry for every vertex beyond the final two. -/
theorem IsTree.exists_isPruferCodeList {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (S : Finset V) (hT : (G.induce (↑S : Set V)).IsTree) (hcard : 2 ≤ S.card) :
    ∃ code : List V, IsPruferCodeList G S code ∧ code.length = S.card - 2 := by
  induction hS : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
      by_cases htwo : S.card = 2
      · exact ⟨[], .stop htwo, by simp only [List.length_nil]; omega⟩
      · have hmore : 2 < S.card := lt_of_le_of_ne hcard (Ne.symm htwo)
        obtain ⟨v, hv, w, hleaf, hleast, hw, hadj, huniq, hT', hcard'⟩ :=
          hT.exists_least_leaf_step_of_two_lt_card S hmore
        have hlt : (S.erase v).card < n := by omega
        have htwo' : 2 ≤ (S.erase v).card := by omega
        obtain ⟨code, hcode, hlength⟩ :=
          ih (S.erase v).card hlt (S.erase v) hT' htwo' rfl
        refine ⟨w :: code, .step hv hleaf hleast hw hadj huniq hcode, ?_⟩
        simp only [List.length_cons, hlength]
        omega

end

end SimpleGraph
