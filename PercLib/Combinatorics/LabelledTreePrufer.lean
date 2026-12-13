/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Combinatorics.LabelledTreePrufer.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.SetTheory.Cardinal.Finite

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
* `SimpleGraph.IsPruferCodeList.ncard_neighborSet_eq_count_add_one`: a remaining label's
  degree is one plus its occurrence count in the remaining code.
* `SimpleGraph.IsPruferCodeList.exists_least_mem_not_mem`: the next decoder label is the
  least remaining label absent from the remaining code.
* `SimpleGraph.exists_least_mem_not_mem_of_length_eq_card_sub_two`: every valid remaining
  code state has a least label absent from its code.
* `SimpleGraph.exists_least_mem_not_mem_and_tail`: a nonterminal decoder step preserves
  the length and membership invariants after deleting that least absent label.
* `SimpleGraph.IsPruferDecodeGraph.support_subset`: a decoder graph uses only remaining
  labels.
* `SimpleGraph.exists_isPruferDecodeGraph`: every valid code constructs a decoder graph.
* `SimpleGraph.IsPruferDecodeGraph.isTree_induce`: the graph constructed by the decoder
  is a tree on its remaining labels.
* `SimpleGraph.IsPruferCodeList.induce_eq_of_isPruferDecodeGraph`: encoding and decoding
  the same trace give the same graph on the original labels.
* `SimpleGraph.IsPruferDecodeGraph.ncard_neighborSet_eq_count_add_one`: decoder degrees
  are one plus code multiplicities.
* `SimpleGraph.IsPruferDecodeGraph.isPruferCodeList`: the decoder graph encodes back to
  its input code.
* `SimpleGraph.exists_labelledTreeEquivPruferCode`: labelled trees on `Fin j` are in
  bijection with functions `Fin (j - 2) → Fin j`, with the encoder and decoder trace
  specifications exposed on the same equivalence.
* `SimpleGraph.natCard_labelledTree_eq_pow`: Cayley's labelled-tree count is
  `j ^ (j - 2)` for `2 ≤ j`.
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

/-- Every label recorded by a Prüfer-code trace belongs to its current label set. -/
theorem IsPruferCodeList.mem_finset_of_mem {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} {code : List V} (hcode : IsPruferCodeList G S code)
    {x : V} (hx : x ∈ code) : x ∈ S := by
  induction hcode with
  | stop => simp at hx
  | step hv hleaf hleast hw hadj huniq rest ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw
      · exact Finset.mem_of_mem_erase (ih hx)

/-- Removing one label from an induced graph removes exactly its possible contribution
to the degree of any other remaining label. -/
theorem ncard_neighborSet_induce_eq_erase_add_ite {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset V) {v x : V} (hv : v ∈ S) (hx : x ∈ S)
    (hxv : x ≠ v) :
    ((G.induce (↑S : Set V)).neighborSet ⟨x, hx⟩).ncard =
      ((G.induce (↑(S.erase v) : Set V)).neighborSet
        ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩).ncard + if G.Adj x v then 1 else 0 := by
  classical
  let A : Set V := {z | z ∈ S ∧ G.Adj x z}
  let B : Set V := {z | z ∈ S.erase v ∧ G.Adj x z}
  have hcurrent : ((G.induce (↑S : Set V)).neighborSet ⟨x, hx⟩).ncard = A.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext z
    simp [A]
    tauto
  have hnext : ((G.induce (↑(S.erase v) : Set V)).neighborSet
      ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩).ncard = B.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext z
    simp [B]
    tauto
  have hBA : B = A \ {v} := by
    ext z
    simp [A, B]
    tauto
  have hAfin : A.Finite :=
    S.finite_toSet.subset fun _ hz ↦ hz.1
  rw [hcurrent, hnext, hBA]
  by_cases hadj : G.Adj x v
  · rw [ite_eq_left hadj]
    exact (Set.ncard_sdiff_singleton_add_one (s := A) (a := v) ⟨hv, hadj⟩ hAfin).symm
  · rw [ite_eq_right hadj, Nat.add_zero]
    have hvA : v ∉ A := fun hvA ↦ hadj hvA.2
    rw [sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hvA)]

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

/-- In a Prüfer-code trace for a tree, the degree of every remaining label is one plus
the number of its occurrences in the remaining code. -/
theorem IsPruferCodeList.ncard_neighborSet_eq_count_add_one {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} {code : List V}
    (hcode : IsPruferCodeList G S code) (hT : (G.induce (↑S : Set V)).IsTree)
    {x : V} (hx : x ∈ S) :
    ((G.induce (↑S : Set V)).neighborSet ⟨x, hx⟩).ncard = code.count x + 1 := by
  classical
  induction hcode with
  | @stop S hcard =>
      let H := G.induce (↑S : Set V)
      have hS : S.Nontrivial := Finset.one_lt_card_iff_nontrivial.mp (by omega)
      let _ : Nontrivial (↑S : Set V) := hS.coe.coe_sort
      have hpos : 0 < H.degree ⟨x, hx⟩ :=
        hT.connected.preconnected.degree_pos_of_nontrivial ⟨x, hx⟩
      have hlt : H.degree ⟨x, hx⟩ < Fintype.card (↑S : Set V) :=
        H.degree_lt_card_verts ⟨x, hx⟩
      have hcard_type : Fintype.card (↑S : Set V) = 2 := by simpa using hcard
      have hdegree : H.degree ⟨x, hx⟩ = 1 := by omega
      simpa only [ncard_neighborSet, List.count_nil, Nat.zero_add] using hdegree
  | @step S v w code hv hleaf hleast hw hadj huniq rest ih =>
      by_cases hxv : x = v
      · subst x
        have hvcode : v ∉ code := by
          intro hvcode
          exact (Finset.mem_erase.mp (rest.mem_finset_of_mem hvcode)).1 rfl
        rw [hleaf]
        simp [hadj.ne.symm, List.count_eq_zero_of_not_mem hvcode]
      · have hx' : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        have hT' : (G.induce (↑(S.erase v) : Set V)).IsTree :=
          hT.induce_erase_of_induce_neighborSet_ncard_eq_one S hv hleaf
        have ih' := ih hT' hx'
        have hdegree :=
          ncard_neighborSet_induce_eq_erase_add_ite (G := G) S hv hx hxv
        by_cases hxw : x = w
        · subst x
          rw [hdegree, ih']
          simp [hadj.symm]
        · have hnotadj : ¬G.Adj x v := fun hxadj ↦ hxw (huniq x hx hxadj.symm)
          have hwx : w ≠ x := Ne.symm hxw
          rw [hdegree, ih']
          simp [hnotadj, hwx]

/-- A Prüfer-code trace on a tree has a least remaining label absent from its code. In a
nonterminal trace this is exactly the least leaf selected by the next encoder step. -/
theorem IsPruferCodeList.exists_least_mem_not_mem {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} {code : List V}
    (hcode : IsPruferCodeList G S code) (hT : (G.induce (↑S : Set V)).IsTree) :
    ∃ v : V, v ∈ S ∧ v ∉ code ∧ ∀ z : V, z ∈ S → z ∉ code → v ≤ z := by
  classical
  cases hcode with
  | @stop S hcard =>
      have hS : S.Nonempty := Finset.card_pos.mp (by omega)
      let v := S.min' hS
      exact ⟨v, S.min'_mem hS, by simp, fun z hz _ ↦ S.min'_le z hz⟩
  | @step S v w code hv hleaf hleast hw hadj huniq rest =>
      have hvcode : v ∉ code := by
        intro hvcode
        exact (Finset.mem_erase.mp (rest.mem_finset_of_mem hvcode)).1 rfl
      refine ⟨v, hv, by simp [hadj.ne, hvcode], fun z hz hzcode ↦ ?_⟩
      have hfull : IsPruferCodeList G S (w :: code) :=
        .step hv hleaf hleast hw hadj huniq rest
      have hdegree := hfull.ncard_neighborSet_eq_count_add_one hT hz
      apply hleast z hz
      simpa [List.count_eq_zero_of_not_mem hzcode] using hdegree

/-- If a list is two entries shorter than a finite ordered label set, then the set has a
least label absent from the list. This is the label selected by the Prüfer decoder. -/
theorem exists_least_mem_not_mem_of_length_eq_card_sub_two {V : Type*} [LinearOrder V]
    (S : Finset V) (code : List V) (hcard : 2 ≤ S.card)
    (hlength : code.length = S.card - 2) :
    ∃ v : V, v ∈ S ∧ v ∉ code ∧ ∀ z : V, z ∈ S → z ∉ code → v ≤ z := by
  classical
  have hlt : code.toFinset.card < S.card := by
    refine lt_of_le_of_lt code.toFinset_card_le ?_
    omega
  obtain ⟨u, huS, hucode⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := code.toFinset) (t := S) hlt
  let missing := S.filter fun x ↦ x ∉ code
  have hmissing : missing.Nonempty := by
    refine ⟨u, Finset.mem_filter.mpr ⟨huS, ?_⟩⟩
    simpa using hucode
  let v := missing.min' hmissing
  have hv : v ∈ missing := missing.min'_mem hmissing
  refine ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2,
    fun z hzS hzcode ↦ ?_⟩
  exact missing.min'_le z (Finset.mem_filter.mpr ⟨hzS, hzcode⟩)

/-- One nonterminal Prüfer-decoder step. The least remaining label absent from `w :: code`
can be erased, the head `w` survives, and the tail is again two entries shorter than the
remaining label set with all of its entries in that set. -/
theorem exists_least_mem_not_mem_and_tail {V : Type*} [LinearOrder V]
    (S : Finset V) (w : V) (code : List V)
    (hlength : (w :: code).length = S.card - 2)
    (hmem : ∀ x : V, x ∈ w :: code → x ∈ S) :
    ∃ v : V,
      v ∈ S ∧ v ∉ w :: code ∧
      (∀ z : V, z ∈ S → z ∉ w :: code → v ≤ z) ∧
      w ∈ S.erase v ∧
      code.length = (S.erase v).card - 2 ∧
      ∀ x : V, x ∈ code → x ∈ S.erase v := by
  have hcard : 2 ≤ S.card := by
    simp only [List.length_cons] at hlength
    omega
  obtain ⟨v, hvS, hvcode, hleast⟩ :=
    exists_least_mem_not_mem_of_length_eq_card_sub_two S (w :: code) hcard hlength
  have hvw : v ≠ w := by
    intro hvw
    apply hvcode
    simp [hvw]
  have hw : w ∈ S.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvw, hmem w (by simp)⟩
  refine ⟨v, hvS, hvcode, hleast, hw, ?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_erase_of_mem hvS]
    simp only [List.length_cons] at hlength
    omega
  · refine Finset.mem_erase.mpr ⟨?_, hmem x (by simp [hx])⟩
    intro hxv
    apply hvcode
    exact List.mem_cons_of_mem w (hxv ▸ hx)

/-- Every non-isolated vertex of a Prüfer decoder graph belongs to its current label
set. In particular, a recursive decoder graph has no edge incident to the label erased
at an earlier step. -/
theorem IsPruferDecodeGraph.support_subset {V : Type*} [LinearOrder V]
    {S : Finset V} {code : List V} {G : SimpleGraph V}
    (hG : IsPruferDecodeGraph S code G) : G.support ⊆ (↑S : Set V) := by
  induction hG with
  | @stop S u v hne hS =>
      intro x hx
      obtain ⟨y, hxy⟩ := (edge u v).mem_support.mp hx
      rw [edge_adj] at hxy
      rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hS]
  | @step S v w code H hv hvcode hleast hw rest ih =>
      intro x hx
      obtain ⟨y, hxy⟩ := (H ⊔ edge v w).mem_support.mp hx
      rw [sup_adj] at hxy
      rcases hxy with hxy | hxy
      · exact Finset.mem_of_mem_erase (ih hxy.mem_support_left)
      · rw [edge_adj] at hxy
        rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv
        · exact Finset.mem_of_mem_erase hw

/-- Adding the decoder edge at `v` does not change adjacency between labels that survive
the deletion of `v`. -/
theorem sup_edge_adj_iff_of_mem_erase {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {v w x y : V}
    (hx : x ∈ S.erase v) (hy : y ∈ S.erase v) :
    (H ⊔ edge v w).Adj x y ↔ H.Adj x y := by
  rw [sup_adj]
  refine or_iff_left fun hxy ↦ ?_
  rw [edge_adj] at hxy
  rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (Finset.mem_erase.mp hx).1 rfl
  · exact (Finset.mem_erase.mp hy).1 rfl

/-- If `H` only uses labels surviving the deletion of `v`, then after adding the decoder
edge from `v` to `w`, the unique neighbor of `v` among the current labels is `w`. -/
theorem sup_edge_adj_left_iff_of_support_subset_erase {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S : Finset V} {v w z : V}
    (hH : H.support ⊆ (↑(S.erase v) : Set V)) (hw : w ∈ S.erase v) :
    (H ⊔ edge v w).Adj v z ↔ z = w := by
  have hvw : v ≠ w := Ne.symm (Finset.mem_erase.mp hw).1
  rw [sup_adj]
  constructor
  · rintro (hvz | hvz)
    · exact False.elim ((Finset.mem_erase.mp (hH hvz.mem_support_left)).1 rfl)
    · rw [edge_adj] at hvz
      rcases hvz.1 with ⟨_, rfl⟩ | ⟨hvw', _⟩
      · rfl
      · exact False.elim (hvw hvw')
  · rintro rfl
    exact Or.inr (by simp [edge_adj, hvw])

/-- Every well-formed Prüfer code constructs a decoder graph by joining the final two
labels and, recursively, adding the edge from the least absent label to the code head. -/
theorem exists_isPruferDecodeGraph {V : Type*} [LinearOrder V]
    (S : Finset V) (code : List V) (hcard : 2 ≤ S.card)
    (hlength : code.length = S.card - 2)
    (hmem : ∀ x : V, x ∈ code → x ∈ S) :
    ∃ G : SimpleGraph V, IsPruferDecodeGraph S code G := by
  induction code generalizing S with
  | nil =>
      have hcard' : S.card = 2 := by
        simp only [List.length_nil] at hlength
        omega
      obtain ⟨u, v, hne, hS⟩ := Finset.card_eq_two.mp hcard'
      exact ⟨edge u v, .stop hne hS⟩
  | cons w code ih =>
      obtain ⟨v, hvS, hvcode, hleast, hw, hlength', hmem'⟩ :=
        exists_least_mem_not_mem_and_tail S w code hlength hmem
      have hcard' : 2 ≤ (S.erase v).card := by
        rw [Finset.card_erase_of_mem hvS]
        simp only [List.length_cons] at hlength
        omega
      obtain ⟨H, hH⟩ := ih (S.erase v) hcard' hlength' hmem'
      exact ⟨H ⊔ edge v w, .step hvS hvcode hleast hw hH⟩

/-- A graph is acyclic if its restriction to a set containing every incident vertex is
acyclic. -/
theorem isAcyclic_of_induce_of_support_subset {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hG : (G.induce s).IsAcyclic) (hs : G.support ⊆ s) : G.IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle] at hG ⊢
  intro v c hc
  have hsupport : ∀ x ∈ c.support, x ∈ s := fun x hx ↦
    hs (mem_support_of_mem_walk_support c hc.not_nil hx)
  exact hG (c.induce s hsupport) (Walk.isCycle_induce.2 hc)

/-- The graph produced by the Prüfer decoder is a tree when restricted to its current
label set. Each recursive step attaches one new leaf to the smaller decoded tree. -/
theorem IsPruferDecodeGraph.isTree_induce {V : Type*} [LinearOrder V]
    {S : Finset V} {code : List V} {G : SimpleGraph V}
    (hG : IsPruferDecodeGraph S code G) : (G.induce (↑S : Set V)).IsTree := by
  induction hG with
  | @stop S u v hne hS =>
      let uS : (↑S : Set V) := ⟨u, by simp [hS]⟩
      have hconn : ((edge u v).induce (↑S : Set V)).Connected :=
        (connected_iff_exists_forall_reachable
          ((edge u v).induce (↑S : Set V))).2 ⟨uS, fun x ↦ by
          have hx : x.1 = u ∨ x.1 = v := by simpa [hS] using x.property
          rcases hx with hx | hx
          · have : x = uS := Subtype.ext hx
            subst x
            exact Reachable.rfl
          · have hadj : ((edge u v).induce (↑S : Set V)).Adj uS x := by
              change (edge u v).Adj u x
              rw [hx]
              exact (edge_adj (s := u) (t := v) u v).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
            exact hadj.reachable⟩
      have hedge : (edge u v).IsAcyclic := by
        have hbot : ¬(⊥ : SimpleGraph V).Reachable u v := by simp [hne]
        simpa using (isAcyclic_bot.sup_edge_of_not_reachable hbot)
      exact ⟨hconn, hedge.induce _⟩
  | @step S v w code H hv hvcode hleast hw rest ih =>
      have hsupport := rest.support_subset
      have hvw : v ≠ w := Ne.symm (Finset.mem_erase.mp hw).1
      have hvH : v ∉ H.support := fun hvH ↦
        (Finset.mem_erase.mp (hsupport hvH)).1 rfl
      have hHacyc : H.IsAcyclic :=
        isAcyclic_of_induce_of_support_subset ih.isAcyclic hsupport
      have hnreach : ¬H.Reachable v w := fun hreach ↦
        hvH (mem_support_of_reachable hvw hreach)
      have hacyc : (H ⊔ edge v w).IsAcyclic :=
        hHacyc.sup_edge_of_not_reachable hnreach
      let vS : (↑S : Set V) := ⟨v, hv⟩
      let wS : (↑S : Set V) := ⟨w, Finset.mem_of_mem_erase hw⟩
      let wE : (↑(S.erase v) : Set V) := ⟨w, hw⟩
      let f : (↑(S.erase v) : Set V) → (↑S : Set V) := fun x ↦
        ⟨x, Finset.mem_of_mem_erase x.property⟩
      let hom : H.induce (↑(S.erase v) : Set V) →g
          (H ⊔ edge v w).induce (↑S : Set V) :=
        { toFun := f
          map_rel' := by
            intro x y hxy
            exact Or.inl hxy }
      have hvw_adj : ((H ⊔ edge v w).induce (↑S : Set V)).Adj vS wS := by
        change (H ⊔ edge v w).Adj v w
        exact Or.inr ((edge_adj (s := v) (t := w) v w).2 ⟨Or.inl ⟨rfl, rfl⟩, hvw⟩)
      have hconn : ((H ⊔ edge v w).induce (↑S : Set V)).Connected :=
        (connected_iff_exists_forall_reachable
          ((H ⊔ edge v w).induce (↑S : Set V))).2 ⟨vS, fun x ↦ by
          by_cases hxv : x.1 = v
          · have : x = vS := Subtype.ext hxv
            subst x
            exact Reachable.rfl
          · let xE : (↑(S.erase v) : Set V) :=
              ⟨x, Finset.mem_erase.mpr ⟨hxv, x.property⟩⟩
            have hsmall : (H.induce (↑(S.erase v) : Set V)).Reachable wE xE :=
              ih.connected wE xE
            have hmapped := hsmall.map hom
            have htail : ((H ⊔ edge v w).induce (↑S : Set V)).Reachable wS x := by
              simpa [hom, f, wS, wE, xE] using hmapped
            exact hvw_adj.reachable.trans htail⟩
      exact ⟨hconn, hacyc.induce _⟩

/-- If an encoder trace and a decoder construction use the same code on the same labels,
then their induced graphs agree. -/
theorem IsPruferCodeList.induce_eq_of_isPruferDecodeGraph {V : Type*} [LinearOrder V]
    {G H : SimpleGraph V} {S : Finset V} {code : List V}
    (hcode : IsPruferCodeList G S code) (hdecode : IsPruferDecodeGraph S code H)
    (hT : (G.induce (↑S : Set V)).IsTree) :
    G.induce (↑S : Set V) = H.induce (↑S : Set V) := by
  induction hcode generalizing H with
  | @stop S hcard =>
      cases hdecode with
      | @stop _ u v hne hS =>
          let uS : (↑S : Set V) := ⟨u, by simp [hS]⟩
          have hdegree : ((G.induce (↑S : Set V)).neighborSet uS).ncard = 1 := by
            let hstop : IsPruferCodeList G S [] := .stop hcard
            simpa using hstop.ncard_neighborSet_eq_count_add_one hT uS.property
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdegree
          have huz : (G.induce (↑S : Set V)).Adj uS z := by
            change z ∈ (G.induce (↑S : Set V)).neighborSet uS
            simp [hz]
          have hzuv : z.1 = u ∨ z.1 = v := by simpa [hS] using z.property
          have hzv : z.1 = v := hzuv.resolve_left fun hzu ↦ huz.ne (Subtype.ext hzu.symm)
          have huv : G.Adj u v := by
            change G.Adj u z at huz
            simpa [hzv] using huz
          ext x y
          have hx : x.1 = u ∨ x.1 = v := by simpa [hS] using x.property
          have hy : y.1 = u ∨ y.1 = v := by simpa [hS] using y.property
          change G.Adj x y ↔ (edge u v).Adj x y
          rw [edge_adj]
          constructor
          · intro hxy
            refine ⟨?_, hxy.ne⟩
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact False.elim (hxy.ne (hx.trans hy.symm))
            · exact Or.inl ⟨hx, hy⟩
            · exact Or.inr ⟨hx, hy⟩
            · exact False.elim (hxy.ne (hx.trans hy.symm))
          · rintro ⟨hxy | hxy, _⟩
            · simpa [hxy.1, hxy.2] using huv
            · simpa [hxy.1, hxy.2] using huv.symm
  | @step S v w code hv hleaf hleast hw hadj huniq rest ih =>
      cases hdecode with
      | @step _ v' _ _ H hv' hvcode' hleast' hw' decodeRest =>
          have hvrest : v ∉ code := by
            intro hvcode
            exact (Finset.mem_erase.mp (rest.mem_finset_of_mem hvcode)).1 rfl
          have hvcode : v ∉ w :: code := by simp [hadj.ne, hvrest]
          have hfull : IsPruferCodeList G S (w :: code) :=
            .step hv hleaf hleast hw hadj huniq rest
          have hdegree := hfull.ncard_neighborSet_eq_count_add_one hT hv'
          have hleaf' :
              ((G.induce (↑S : Set V)).neighborSet ⟨v', hv'⟩).ncard = 1 := by
            simpa [List.count_eq_zero_of_not_mem hvcode'] using hdegree
          have hvv' : v = v' := le_antisymm (hleast v' hv' hleaf') (hleast' v hv hvcode)
          subst v'
          have hT' : (G.induce (↑(S.erase v) : Set V)).IsTree :=
            hT.induce_erase_of_induce_neighborSet_ncard_eq_one S hv hleaf
          have ihEq := ih decodeRest hT'
          ext x y
          by_cases hxv : x.1 = v
          · by_cases hyv : y.1 = v
            · have hxy : x = y := Subtype.ext (hxv.trans hyv.symm)
              subst y
              simp
            · have hGiff : G.Adj x y ↔ y.1 = w := by
                rw [show x = ⟨v, hv⟩ from Subtype.ext hxv]
                exact ⟨fun h ↦ huniq y y.property h, fun hyw ↦ by simpa [hyw] using hadj⟩
              have hHiff : (H ⊔ edge v w).Adj x y ↔ y.1 = w := by
                rw [show x = ⟨v, hv⟩ from Subtype.ext hxv]
                exact sup_edge_adj_left_iff_of_support_subset_erase
                  decodeRest.support_subset hw'
              exact hGiff.trans hHiff.symm
          · by_cases hyv : y.1 = v
            · have hGiff : G.Adj x y ↔ x.1 = w := by
                rw [show y = ⟨v, hv⟩ from Subtype.ext hyv, adj_comm]
                exact ⟨fun h ↦ huniq x x.property h, fun hxw ↦ by simpa [hxw] using hadj⟩
              have hHiff : (H ⊔ edge v w).Adj x y ↔ x.1 = w := by
                rw [show y = ⟨v, hv⟩ from Subtype.ext hyv, adj_comm]
                exact sup_edge_adj_left_iff_of_support_subset_erase
                  decodeRest.support_subset hw'
              exact hGiff.trans hHiff.symm
            · let xE : (↑(S.erase v) : Set V) :=
                ⟨x, Finset.mem_erase.mpr ⟨hxv, x.property⟩⟩
              let yE : (↑(S.erase v) : Set V) :=
                ⟨y, Finset.mem_erase.mpr ⟨hyv, y.property⟩⟩
              have hsurvive : G.Adj x y ↔ H.Adj x y := by
                change (G.induce (↑(S.erase v) : Set V)).Adj xE yE ↔
                  (H.induce (↑(S.erase v) : Set V)).Adj xE yE
                rw [ihEq]
              exact hsurvive.trans
                (sup_edge_adj_iff_of_mem_erase xE.property yE.property).symm

/-- In a Prüfer-decoder graph, the degree of every remaining label is one plus its
occurrence count in the remaining code. -/
theorem IsPruferDecodeGraph.ncard_neighborSet_eq_count_add_one {V : Type*} [LinearOrder V]
    {S : Finset V} {code : List V} {G : SimpleGraph V}
    (hdecode : IsPruferDecodeGraph S code G) {x : V} (hx : x ∈ S) :
    ((G.induce (↑S : Set V)).neighborSet ⟨x, hx⟩).ncard = code.count x + 1 := by
  classical
  induction hdecode with
  | @stop S u v hne hS =>
      have hcard : S.card = 2 := by simp [hS, hne]
      let hcode : IsPruferCodeList (edge u v) S [] := .stop hcard
      exact hcode.ncard_neighborSet_eq_count_add_one
        (IsPruferDecodeGraph.stop hne hS).isTree_induce hx
  | @step S v w code H hv hvcode hleast hw rest ih =>
      by_cases hxv : x = v
      · subst x
        have hneighbor :
            ((H ⊔ edge v w).induce (↑S : Set V)).neighborSet ⟨v, hv⟩ =
              {⟨w, Finset.mem_of_mem_erase hw⟩} := by
          ext z
          change (H ⊔ edge v w).Adj v z ↔ z = ⟨w, Finset.mem_of_mem_erase hw⟩
          constructor
          · intro hvz
            exact Subtype.ext ((sup_edge_adj_left_iff_of_support_subset_erase
              rest.support_subset hw).1 hvz)
          · intro hzw
            exact (sup_edge_adj_left_iff_of_support_subset_erase
              rest.support_subset hw).2 (congrArg Subtype.val hzw)
        rw [hneighbor, Set.ncard_singleton]
        simp [List.count_eq_zero_of_not_mem hvcode]
      · have hx' : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        have hsmall := ih hx'
        have hdegree := ncard_neighborSet_induce_eq_erase_add_ite
          (G := H ⊔ edge v w) S hv hx hxv
        have herase :
            (((H ⊔ edge v w).induce (↑(S.erase v) : Set V)).neighborSet ⟨x, hx'⟩).ncard =
              ((H.induce (↑(S.erase v) : Set V)).neighborSet ⟨x, hx'⟩).ncard := by
          congr 1
          ext z
          exact sup_edge_adj_iff_of_mem_erase hx' z.property
        rw [herase, hsmall] at hdegree
        by_cases hxw : x = w
        · subst x
          have hadj : (H ⊔ edge v w).Adj w v := by
            exact Or.inr ((edge_adj (s := v) (t := w) w v).2
              ⟨Or.inr ⟨rfl, rfl⟩, (Finset.mem_erase.mp hw).1⟩)
          rw [ite_eq_left hadj] at hdegree
          simpa using hdegree
        · have hnotadj : ¬(H ⊔ edge v w).Adj x v := by
            rw [adj_comm]
            simpa [hxw] using (sup_edge_adj_left_iff_of_support_subset_erase
              rest.support_subset hw (z := x))
          rw [ite_eq_right hnotadj, Nat.add_zero] at hdegree
          simpa [Ne.symm hxw] using hdegree

/-- An encoder trace depends only on the graph induced by its current label set. -/
theorem IsPruferCodeList.congr_of_induce_eq {V : Type*} [LinearOrder V]
    {G H : SimpleGraph V} {S : Finset V} {code : List V}
    (hcode : IsPruferCodeList G S code)
    (hEq : G.induce (↑S : Set V) = H.induce (↑S : Set V)) :
    IsPruferCodeList H S code := by
  induction hcode generalizing H with
  | stop hcard => exact .stop hcard
  | @step S v w code hv hleaf hleast hw hadj huniq rest ih =>
      have hEq' : G.induce (↑(S.erase v) : Set V) =
          H.induce (↑(S.erase v) : Set V) := by
        ext x y
        let xS : (↑S : Set V) := ⟨x, Finset.mem_of_mem_erase x.property⟩
        let yS : (↑S : Set V) := ⟨y, Finset.mem_of_mem_erase y.property⟩
        change (G.induce (↑S : Set V)).Adj xS yS ↔
          (H.induce (↑S : Set V)).Adj xS yS
        rw [hEq]
      have hleafH : ((H.induce (↑S : Set V)).neighborSet ⟨v, hv⟩).ncard = 1 := by
        rw [← hEq]
        exact hleaf
      have hleastH : ∀ z : V, ∀ hz : z ∈ S,
          ((H.induce (↑S : Set V)).neighborSet ⟨z, hz⟩).ncard = 1 → v ≤ z := by
        intro z hz hleafz
        apply hleast z hz
        rw [hEq]
        exact hleafz
      have hadjH : H.Adj v w := by
        have h : (G.induce (↑S : Set V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ := hadj
        rw [hEq] at h
        exact h
      have huniqH : ∀ z : V, z ∈ S → H.Adj v z → z = w := by
        intro z hz hvz
        apply huniq z hz
        have h : (H.induce (↑S : Set V)).Adj ⟨v, hv⟩ ⟨z, hz⟩ := hvz
        rw [← hEq] at h
        exact h
      exact .step hv hleafH hleastH hw hadjH huniqH (ih hEq')

/-- Running the least-leaf encoder on a Prüfer-decoder graph returns the decoder's input
code. -/
theorem IsPruferDecodeGraph.isPruferCodeList {V : Type*} [LinearOrder V]
    {S : Finset V} {code : List V} {G : SimpleGraph V}
    (hdecode : IsPruferDecodeGraph S code G) : IsPruferCodeList G S code := by
  classical
  induction hdecode with
  | @stop S u v hne hS =>
      exact .stop (by simp [hS, hne])
  | @step S v w code H hv hvcode hleast hw rest ih =>
      have hfull : IsPruferDecodeGraph S (w :: code) (H ⊔ edge v w) :=
        .step hv hvcode hleast hw rest
      have hdegree := hfull.ncard_neighborSet_eq_count_add_one hv
      have hleaf :
          (((H ⊔ edge v w).induce (↑S : Set V)).neighborSet ⟨v, hv⟩).ncard = 1 := by
        simpa [List.count_eq_zero_of_not_mem hvcode] using hdegree
      have hleastLeaf : ∀ z : V, ∀ hz : z ∈ S,
          (((H ⊔ edge v w).induce (↑S : Set V)).neighborSet ⟨z, hz⟩).ncard = 1 →
            v ≤ z := by
        intro z hz hleafz
        have hdegreez := hfull.ncard_neighborSet_eq_count_add_one hz
        have hcount : (w :: code).count z = 0 := by omega
        apply hleast z hz
        simpa [List.count_eq_zero] using hcount
      have hunique (z : V) := sup_edge_adj_left_iff_of_support_subset_erase
        rest.support_subset hw (z := z)
      have hadj : (H ⊔ edge v w).Adj v w := (hunique w).2 rfl
      have huniq : ∀ z : V, z ∈ S → (H ⊔ edge v w).Adj v z → z = w :=
        fun z _ hvz ↦ (hunique z).1 hvz
      have hEq : H.induce (↑(S.erase v) : Set V) =
          (H ⊔ edge v w).induce (↑(S.erase v) : Set V) := by
        ext x y
        exact (sup_edge_adj_iff_of_mem_erase x.property y.property).symm
      exact .step hv hleaf hleastLeaf (Finset.mem_of_mem_erase hw) hadj huniq
        (ih.congr_of_induce_eq hEq)

/-- A least-leaf encoder trace always has at least the two terminal labels remaining. -/
theorem IsPruferCodeList.two_le_card {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} {code : List V}
    (hcode : IsPruferCodeList G S code) : 2 ≤ S.card := by
  induction hcode with
  | stop hcard => omega
  | @step S v w code hv hleaf hleast hw hadj huniq rest ih =>
      rw [Finset.card_erase_of_mem hv] at ih
      omega

/-- A least-leaf encoder trace has one entry for every remaining label beyond the final
two. -/
theorem IsPruferCodeList.length_eq_card_sub_two {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} {code : List V}
    (hcode : IsPruferCodeList G S code) : code.length = S.card - 2 := by
  induction hcode with
  | stop hcard => simp [hcard]
  | @step S v w code hv hleaf hleast hw hadj huniq rest ih =>
      rw [List.length_cons, ih, Finset.card_erase_of_mem hv]
      have hcard : 2 ≤ (S.erase v).card := rest.two_le_card
      rw [Finset.card_erase_of_mem hv] at hcard
      omega

/-- The least-leaf encoder trace of a fixed graph on fixed labels is unique. -/
theorem IsPruferCodeList.code_eq {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} {code₁ code₂ : List V}
    (h₁ : IsPruferCodeList G S code₁) (h₂ : IsPruferCodeList G S code₂) :
    code₁ = code₂ := by
  induction h₁ generalizing code₂ with
  | stop hcard =>
      cases h₂ with
      | stop => rfl
      | step hv hleaf hleast hw hadj huniq rest =>
          have htwo := rest.two_le_card
          rw [Finset.card_erase_of_mem hv] at htwo
          exfalso
          omega
  | @step S v w code hv hleaf hleast hw hadj huniq rest ih =>
      cases h₂ with
      | stop hcard =>
          have htwo := rest.two_le_card
          rw [Finset.card_erase_of_mem hv] at htwo
          exfalso
          omega
      | @step _ v' w' code' hv' hleaf' hleast' hw' hadj' huniq' rest' =>
          have hvv' : v = v' := le_antisymm (hleast v' hv' hleaf') (hleast' v hv hleaf)
          subst v'
          have hww' : w = w' := huniq' w hw hadj
          subst w'
          exact congrArg (w :: ·) (ih rest')

/-- A tree on a finite type is a tree after restricting it to the full finite label set,
and conversely. -/
theorem isTree_induce_univ_finset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    (G.induce (↑(Finset.univ : Finset V) : Set V)).IsTree ↔ G.IsTree := by
  let e : (↑(Finset.univ : Finset V) : Set V) ≃ V :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun _ ↦ rfl }
  let iso : G.induce (↑(Finset.univ : Finset V) : Set V) ≃g G :=
    { __ := e
      map_rel_iff' := by rfl }
  exact iso.isTree_iff

/-- A least-leaf encoder list of prescribed length can be represented directly as a
function on the corresponding finite index type. -/
theorem IsTree.exists_isPruferCodeFn {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (S : Finset V) (hT : (G.induce (↑S : Set V)).IsTree)
    (hcard : 2 ≤ S.card) :
    ∃ code : Fin (S.card - 2) → V, IsPruferCodeList G S (List.ofFn code) := by
  obtain ⟨code, hcode, hlength⟩ := hT.exists_isPruferCodeList S hcard
  let f : Fin (S.card - 2) → V := fun i ↦ code.get (Fin.cast hlength.symm i)
  refine ⟨f, ?_⟩
  have hlist : List.ofFn f = code := by
    rw [show List.ofFn f = List.ofFn code.get from
      (List.ofFn_congr hlength code.get).symm, List.ofFn_get]
  rwa [hlist]

/-- For `2 ≤ j`, there is an equivalence between labelled trees on `Fin j` and their
least-leaf Prüfer codes, represented as functions `Fin (j - 2) → Fin j`. Its forward
map is certified by the least-leaf encoder trace, and its inverse by the least-absent
decoder trace. In particular the code type is a singleton of empty functions when
`j = 2`. -/
theorem exists_labelledTreeEquivPruferCode (j : ℕ) (hj : 2 ≤ j) :
    ∃ e : {T : SimpleGraph (Fin j) // T.IsTree} ≃ (Fin (j - 2) → Fin j),
      (∀ T, IsPruferCodeList T.1 Finset.univ (List.ofFn (e T))) ∧
      ∀ code, IsPruferDecodeGraph Finset.univ (List.ofFn code) (e.symm code).1 := by
  classical
  let S : Finset (Fin j) := Finset.univ
  have hcard : 2 ≤ S.card := by simpa [S] using hj
  have hinduce (T : {T : SimpleGraph (Fin j) // T.IsTree}) :
      (T.1.induce (↑S : Set (Fin j))).IsTree := by
    simpa [S] using (isTree_induce_univ_finset_iff (G := T.1)).2 T.2
  let encodeSpec (T : {T : SimpleGraph (Fin j) // T.IsTree}) :=
    (hinduce T).exists_isPruferCodeFn S hcard
  let encode (T : {T : SimpleGraph (Fin j) // T.IsTree}) : Fin (j - 2) → Fin j :=
    fun i ↦ Classical.choose (encodeSpec T) (Fin.cast (by simp [S]) i)
  have hencode (T : {T : SimpleGraph (Fin j) // T.IsTree}) :
      IsPruferCodeList T.1 S (List.ofFn (encode T)) := by
    have h := Classical.choose_spec (encodeSpec T)
    simpa [encode, S] using h
  let decodeSpec (code : Fin (j - 2) → Fin j) :=
    exists_isPruferDecodeGraph S (List.ofFn code) hcard
      (by simp [S]) (by simp [S])
  let decodeGraph (code : Fin (j - 2) → Fin j) : SimpleGraph (Fin j) :=
    Classical.choose (decodeSpec code)
  have hdecode (code : Fin (j - 2) → Fin j) :
      IsPruferDecodeGraph S (List.ofFn code) (decodeGraph code) :=
    Classical.choose_spec (decodeSpec code)
  let decode (code : Fin (j - 2) → Fin j) : {T : SimpleGraph (Fin j) // T.IsTree} :=
    ⟨decodeGraph code, (isTree_induce_univ_finset_iff (G := decodeGraph code)).1
      (by simpa [S] using (hdecode code).isTree_induce)⟩
  let e : {T : SimpleGraph (Fin j) // T.IsTree} ≃ (Fin (j - 2) → Fin j) :=
    { toFun := encode
      invFun := decode
      left_inv := fun T ↦ by
        apply Subtype.ext
        have hEq := (hencode T).induce_eq_of_isPruferDecodeGraph
          (hdecode (encode T)) (hinduce T)
        ext x y
        let xS : (↑S : Set (Fin j)) := ⟨x, Finset.mem_univ x⟩
        let yS : (↑S : Set (Fin j)) := ⟨y, Finset.mem_univ y⟩
        change (decodeGraph (encode T)).Adj x y ↔ T.1.Adj x y
        change ((decodeGraph (encode T)).induce (↑S : Set (Fin j))).Adj xS yS ↔
          (T.1.induce (↑S : Set (Fin j))).Adj xS yS
        rw [hEq]
      right_inv := fun code ↦ by
        apply List.ofFn_injective
        exact (hencode (decode code)).code_eq (hdecode code).isPruferCodeList }
  refine ⟨e, fun T ↦ ?_, fun code ↦ ?_⟩
  · simpa [e, S] using hencode T
  · simpa [e, decode, S] using hdecode code

/-- The Prüfer encoder and decoder give an equivalence between labelled trees and code
functions. See `exists_labelledTreeEquivPruferCode` for the specifications of both maps. -/
theorem nonempty_labelledTreeEquivPruferCode (j : ℕ) (hj : 2 ≤ j) :
    Nonempty ({T : SimpleGraph (Fin j) // T.IsTree} ≃ (Fin (j - 2) → Fin j)) := by
  obtain ⟨e, _, _⟩ := exists_labelledTreeEquivPruferCode j hj
  exact ⟨e⟩

/-- Cayley's formula for labelled trees: for `2 ≤ j`, the type of trees on `Fin j` has
natural cardinality `j ^ (j - 2)`. -/
theorem natCard_labelledTree_eq_pow (j : ℕ) (hj : 2 ≤ j) :
    Nat.card {T : SimpleGraph (Fin j) // T.IsTree} = j ^ (j - 2) := by
  classical
  obtain ⟨e⟩ := nonempty_labelledTreeEquivPruferCode j hj
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_pi_const]
  simp

end

end SimpleGraph
