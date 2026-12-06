/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PercLib.Percolation.Bond.Basic

import PercLib.Probability.Tags.ProductModel

/-!
# Tree component moments in a finite Erdős–Rényi graph

## Main results

* `PercLib.Models.erdosRenyi_fixed_tree_cylinder` computes the probability of one
  prescribed tree on a fixed support with no open boundary edges.
* `PercLib.Models.erdosRenyi_integral_tree_component_count` sums over all supports.
* `PercLib.Models.erdosRenyi_choose_le_choose_mul_closing_pow` bounds the
  averaged disjoint-support correction.
-/

public section

open scoped ENNReal
open PercLib.Percolation.Bond SimpleGraph

namespace PercLib.Models

open Classical in
/-- If all off-diagonal coordinates have probability `p`, opening `F` and
closing a disjoint `H` has the indicated constant-profile cylinder probability.
The diagonal coordinates are unrestricted. -/
private theorem erdosRenyi_open_closed {N : ℕ} (profile : Sym2 (Fin N) → unitInterval)
    (p : unitInterval) (hp : ∀ x y, x ≠ y → profile s(x, y) = p)
    (F H : Finset (Sym2 (Fin N))) (hdisj : Disjoint F H)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (hH : ∀ e ∈ H, ¬ e.IsDiag) :
    (law profile).real
        {ω | (F : Set (Sym2 (Fin N))) ⊆ ω ∧ Disjoint (H : Set (Sym2 (Fin N))) ω} =
      (p : ℝ) ^ F.card * (1 - (p : ℝ)) ^ H.card := by
  have hprofile : ∀ e : Sym2 (Fin N), ¬ e.IsDiag → profile e = p := by
    intro e
    induction e using Sym2.ind with
    | h x y => simpa using hp x y
  rw [MeasureTheory.measureReal_def]
  change (PercLib.Probability.prodBernoulli profile _).toReal = _
  rw [PercLib.Probability.prodBernoulli_open_closed profile F H hdisj]
  have hOpen : (∏ e ∈ F, unitInterval.toENNReal (profile e)) =
      (unitInterval.toENNReal p) ^ F.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ by rw [hprofile e (hF e he)]
  have hClosed : (∏ e ∈ H, unitInterval.toENNReal (unitInterval.symm (profile e))) =
      (unitInterval.toENNReal (unitInterval.symm p)) ^ H.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ by rw [hprofile e (hH e he)]
  simp only [unitInterval.coe_toNNReal_eq_toENNReal, hOpen, hClosed,
    ENNReal.toReal_mul, ENNReal.toReal_pow, unitInterval.toENNReal_toReal]
  rfl

open Classical in
/-- The joint cylinder for two disjoint open sets counts closing requirements in their
intersection once. This is the multiplicative form of the pair correction. -/
theorem erdosRenyi_open_closed_inter_mul {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p)
    (F₁ F₂ H₁ H₂ : Finset (Sym2 (Fin N)))
    (hF : Disjoint F₁ F₂) (hFH : Disjoint (F₁ ∪ F₂) (H₁ ∪ H₂))
    (hOpen : ∀ e ∈ F₁ ∪ F₂, ¬ e.IsDiag) (hClosed : ∀ e ∈ H₁ ∪ H₂, ¬ e.IsDiag) :
    let E (F H : Finset (Sym2 (Fin N))) : Set (Config (Fin N)) :=
      {ω | (F : Set (Sym2 (Fin N))) ⊆ ω ∧ Disjoint (H : Set (Sym2 (Fin N))) ω}
    (law profile).real (E F₁ H₁ ∩ E F₂ H₂) * (1 - (p : ℝ)) ^ (H₁ ∩ H₂).card =
      (law profile).real (E F₁ H₁) * (law profile).real (E F₂ H₂) := by
  classical
  intro E
  have hEvent : E F₁ H₁ ∩ E F₂ H₂ = E (F₁ ∪ F₂) (H₁ ∪ H₂) := by
    ext ω
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_union, Set.union_subset_iff,
      Set.disjoint_union_left]
    tauto
  have hF₁H₁ := hFH.mono Finset.subset_union_left Finset.subset_union_left
  have hF₂H₂ := hFH.mono Finset.subset_union_right Finset.subset_union_right
  have hMeasure (F H : Finset (Sym2 (Fin N))) (hd : Disjoint F H)
      (hf : ∀ e ∈ F, ¬ e.IsDiag) (hh : ∀ e ∈ H, ¬ e.IsDiag) :
      (law profile).real (E F H) = (p : ℝ) ^ F.card * (1 - (p : ℝ)) ^ H.card :=
    erdosRenyi_open_closed profile p hp F H hd hf hh
  rw [hEvent, hMeasure _ _ hFH hOpen hClosed, Finset.card_union_of_disjoint hF,
    mul_assoc, ← pow_add, Finset.card_union_add_card_inter, pow_add, pow_add,
    hMeasure _ _ hF₁H₁ (fun e he ↦ hOpen e (Finset.mem_union_left _ he))
      (fun e he ↦ hClosed e (Finset.mem_union_left _ he)),
    hMeasure _ _ hF₂H₂ (fun e he ↦ hOpen e (Finset.mem_union_right _ he))
      (fun e he ↦ hClosed e (Finset.mem_union_right _ he))]
  ring

open Classical in
/-- On a fixed vertex set `S`, a prescribed tree has `|S|-1` open edges. Every
other internal edge and every edge crossing the boundary must be closed. -/
theorem erdosRenyi_fixed_tree_cylinder {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p)
    (S : Finset (Fin N)) (T : SimpleGraph S) (hT : T.IsTree) :
    let embed : S ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
    let F := (T.map embed).edgeFinset
    let I := ((⊤ : SimpleGraph S).map embed).edgeFinset
    let B := (S ×ˢ Sᶜ).image fun a ↦ s(a.1, a.2)
    (law profile).real
        {ω | (F : Set (Sym2 (Fin N))) ⊆ ω ∧
          Disjoint ((I \ F ∪ B : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))) ω} =
      (p : ℝ) ^ (S.card - 1) *
        (1 - (p : ℝ)) ^ (S.card * (N - S.card) + (S.card.choose 2 - (S.card - 1))) := by
  classical
  intro embed F I B
  have hFI : F ⊆ I := edgeFinset_mono (SimpleGraph.map_monotone embed le_top)
  have hIB : Disjoint I B := by
    rw [Finset.disjoint_left]
    intro e heI heB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp heB
    have ha₂ := (Finset.mem_product.mp ha).2
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at heI
    obtain ⟨u, v, _, _, hv⟩ := heI
    exact (Finset.mem_compl.mp ha₂) (hv ▸ v.property)
  have hBdiag : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp ha
    simpa only [Sym2.mk_isDiag_iff] using
      (fun h : a.1 = a.2 ↦ (Finset.mem_compl.mp h₂) (h ▸ h₁))
  have hFcard : F.card = S.card - 1 := by
    change (T.map embed).edgeFinset.card = _
    rw [card_edgeFinset_map]
    have h := hT.card_edgeFinset
    rw [Fintype.card_coe] at h
    omega
  have hIcard : I.card = S.card.choose 2 := by
    change ((⊤ : SimpleGraph S).map embed).edgeFinset.card = _
    rw [card_edgeFinset_map, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
  have hBcard : B.card = S.card * (N - S.card) := by
    change ((S ×ˢ Sᶜ).image fun a ↦ s(a.1, a.2)).card = _
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_compl, Fintype.card_fin]
    intro a ha b hb hab
    rcases Sym2.eq_iff.mp hab with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₁ h₂
    · exact ((Finset.mem_compl.mp (Finset.mem_product.mp hb).2)
        (h₁ ▸ (Finset.mem_product.mp ha).1)).elim
  rw [erdosRenyi_open_closed profile p hp F (I \ F ∪ B), hFcard,
    Finset.card_union_of_disjoint (hIB.mono_left Finset.sdiff_subset),
    Finset.card_sdiff_of_subset hFI, hIcard, hFcard, hBcard, add_comm]
  · rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_sdiff, hIB.mono_left hFI⟩
  · exact fun e he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset he
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact SimpleGraph.not_isDiag_of_mem_edgeFinset (Finset.mem_sdiff.mp he).1
    · exact hBdiag e he

open Classical in
/-- The same fixed-tree probability written using the induced open graph and
absence of open edges to the complement. -/
theorem erdosRenyi_fixed_tree_component {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p)
    (S : Finset (Fin N)) (T : SimpleGraph S) (hT : T.IsTree) :
    let embed : S ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
    (law profile).real {ω | (openGraph ω).comap embed = T ∧
      ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y} =
      (p : ℝ) ^ (S.card - 1) *
        (1 - (p : ℝ)) ^ (S.card * (N - S.card) + (S.card.choose 2 - (S.card - 1))) := by
  classical
  intro embed
  let F := (T.map embed).edgeFinset
  let I := ((⊤ : SimpleGraph S).map embed).edgeFinset
  let B := (S ×ˢ Sᶜ).image fun a ↦ s(a.1, a.2)
  have hinner (x y : S) : s(embed x, embed y) ∈ F ↔ T.Adj x y := by
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj_apply]
  have hcomplete (x y : S) : s(embed x, embed y) ∈ I ↔ x ≠ y := by
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj_apply, SimpleGraph.top_adj]
  have hB (x y : Fin N) (hx : x ∈ S) (hy : y ∉ S) : s(x, y) ∈ B :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, rfl⟩
  have hevent : {ω : Config (Fin N) | (openGraph ω).comap embed = T ∧
      ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y} =
      {ω | (F : Set (Sym2 (Fin N))) ⊆ ω ∧
        Disjoint ((I \ F ∪ B : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))) ω} := by
    ext ω
    constructor
    · rintro ⟨hgraph, hboundary⟩
      refine ⟨?_, Set.disjoint_left.mpr ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          have hedge : (T.map embed).Adj x y := mem_edgeFinset.mp he
          obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj embed T x y).mp hedge
          have hopen : ((openGraph ω).comap embed).Adj u v := by rw [hgraph]; exact huv
          exact (openGraph_adj_iff ω _ _).mp hopen |>.1
      · intro e he hopen
        rcases Finset.mem_union.mp he with hI | hboundaryEdge
        · induction e using Sym2.ind with
          | h x y =>
            obtain ⟨heI, heF⟩ := Finset.mem_sdiff.mp hI
            have hedge : ((⊤ : SimpleGraph S).map embed).Adj x y := mem_edgeFinset.mp heI
            obtain ⟨u, v, huv, rfl, rfl⟩ :=
              (SimpleGraph.map_adj embed ⊤ x y).mp hedge
            have hopen' : ((openGraph ω).comap embed).Adj u v :=
              (openGraph_adj_iff ω _ _).mpr ⟨hopen, embed.injective.ne huv.ne⟩
            rw [hgraph] at hopen'
            exact heF ((hinner u v).mpr hopen')
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hboundaryEdge
          obtain ⟨hx, hy⟩ := Finset.mem_product.mp ha
          have hy' := Finset.mem_compl.mp hy
          exact hboundary _ hx _ hy' ((openGraph_adj_iff ω _ _).mpr
            ⟨hopen, fun h ↦ hy' (h ▸ hx)⟩)
    · rintro ⟨hopen, hclosed⟩
      refine ⟨?_, ?_⟩
      · ext x y
        constructor
        · intro hadj
          by_contra hnot
          exact Set.disjoint_left.mp hclosed
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨(hcomplete x y).mpr hadj.ne, fun he ↦ hnot ((hinner x y).mp he)⟩))
            ((openGraph_adj_iff ω _ _).mp hadj).1
        · intro hadj
          exact (openGraph_adj_iff ω _ _).mpr
            ⟨hopen ((hinner x y).mpr hadj), embed.injective.ne hadj.ne⟩
      · intro x hx y hy hadj
        exact Set.disjoint_left.mp hclosed (Finset.mem_union_right _ (hB x y hx hy))
          ((openGraph_adj_iff ω _ _).mp hadj).1
  rw [hevent]
  exact erdosRenyi_fixed_tree_cylinder profile p hp S T hT

/-- If the graph on a support is connected, the support is the cluster of any of its
vertices exactly when there are no open edges to its complement. -/
theorem erdosRenyi_cluster_eq_support_iff {N : ℕ} (ω : Config (Fin N))
    (S : Finset (Fin N)) (o : S)
    (hConnected : ((openGraph ω).comap
      (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ Fin N)).Connected) :
    cluster ω (o : Fin N) = (S : Set (Fin N)) ↔
      ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y := by
  constructor
  · intro h x hx y hy hadj
    have hx' : x ∈ cluster ω (o : Fin N) := h.symm ▸ hx
    have hy' : y ∈ cluster ω (o : Fin N) := (show (openGraph ω).Reachable o x from hx').trans
      hadj.reachable
    exact hy (show y ∈ (S : Set (Fin N)) from h ▸ hy')
  · intro h
    ext x
    constructor
    · intro hx
      change (openGraph ω).Reachable o x at hx
      rw [SimpleGraph.reachable_eq_reflTransGen] at hx
      induction hx with
      | refl => exact o.property
      | @tail a b _ hab ih =>
        by_contra hb
        exact h a ih b hb hab
    · intro hx
      let embed : (openGraph ω).comap
          (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ Fin N) →g openGraph ω :=
        ⟨Subtype.val, fun {_ _} h ↦ h⟩
      exact (hConnected o ⟨x, hx⟩).map embed

open Classical in
/-- For two disjoint supports, a closing requirement is shared precisely on the
edges between the supports. -/
theorem erdosRenyi_card_shared_tree_closures {N : ℕ} (S U : Finset (Fin N))
    (hSU : Disjoint S U) (T : SimpleGraph S) (R : SimpleGraph U) :
    let embed (V : Finset (Fin N)) : V ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
    let H (V : Finset (Fin N)) (G : SimpleGraph V) :=
      ((⊤ : SimpleGraph V).map (embed V)).edgeFinset \ (G.map (embed V)).edgeFinset ∪
        (V ×ˢ Vᶜ).image (fun a ↦ s(a.1, a.2))
    (H S T ∩ H U R).card = S.card * U.card := by
  classical
  intro embed H
  have hInternal (V : Finset (Fin N)) (x y : Fin N) :
      s(x, y) ∈ ((⊤ : SimpleGraph V).map (embed V)).edgeFinset →
        x ∈ V ∧ y ∈ V := by
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj]
    rintro ⟨a, b, _, rfl, rfl⟩
    exact ⟨a.property, b.property⟩
  have hImage (V W : Finset (Fin N)) (x y : Fin N) :
      s(x, y) ∈ (V ×ˢ W).image (fun a ↦ s(a.1, a.2)) ↔
        (x ∈ V ∧ y ∈ W) ∨ (y ∈ V ∧ x ∈ W) := by
    constructor
    · intro he
      obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp he
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
    · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
      · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, Sym2.eq_swap⟩
  have hShared : H S T ∩ H U R = (S ×ˢ U).image fun a ↦ s(a.1, a.2) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      have hx : x ∈ S → x ∈ U → False := fun hS hU ↦ Finset.disjoint_left.mp hSU hS hU
      have hy : y ∈ S → y ∈ U → False := fun hS hU ↦ Finset.disjoint_left.mp hSU hS hU
      have hiS := hInternal S x y
      have hiU := hInternal U x y
      simp only [H, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, hImage,
        Finset.mem_compl]
      tauto
  rw [hShared, Finset.card_image_of_injOn, Finset.card_product]
  intro a ha b hb hab
  rcases Sym2.eq_iff.mp hab with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact Prod.ext h₁ h₂
  · exact (Finset.disjoint_left.mp hSU (Finset.mem_product.mp ha).1
      (h₁.symm ▸ (Finset.mem_product.mp hb).2)).elim

open Classical in
/-- Sum over all labelled trees on the fixed support, without using Cayley's formula. -/
theorem erdosRenyi_tree_component_support_probability {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (S : Finset (Fin N)) :
    let embed : S ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
    (law profile).real {ω | ((openGraph ω).comap embed).IsTree ∧
      ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y} =
      (Nat.card {T : SimpleGraph (Fin S.card) // T.IsTree} : ℝ) *
        ((p : ℝ) ^ (S.card - 1) *
          (1 - (p : ℝ)) ^ (S.card * (N - S.card) + (S.card.choose 2 - (S.card - 1)))) := by
  classical
  intro embed
  let Trees := {T : SimpleGraph S // T.IsTree}
  let : Fintype Trees := Fintype.ofFinite Trees
  let events (T : Trees) : Set (Config (Fin N)) :=
    {ω | (openGraph ω).comap embed = T.val ∧ ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y}
  have hUnion : (⋃ T, events T) = {ω | ((openGraph ω).comap embed).IsTree ∧
      ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y} := by
    ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨T, hω⟩ ↦ ⟨hω.1.symm ▸ T.property, hω.2⟩,
      fun hω ↦ ⟨⟨_, hω.1⟩, rfl, hω.2⟩⟩
  have hDisjoint : Pairwise (fun T U : Trees ↦ Disjoint (events T) (events U)) := fun T U hTU ↦
    Set.disjoint_left.mpr fun _ hT hU ↦ hTU (Subtype.ext (hT.1.symm.trans hU.1))
  rw [← hUnion, MeasureTheory.measureReal_iUnion_fintype hDisjoint
    (fun T ↦ (Set.toFinite (events T)).measurableSet)]
  have hTerm (T : Trees) : (law profile).real (events T) =
      (p : ℝ) ^ (S.card - 1) *
        (1 - (p : ℝ)) ^ (S.card * (N - S.card) + (S.card.choose 2 - (S.card - 1))) :=
    erdosRenyi_fixed_tree_component profile p hp S T.val T.property
  simp_rw [hTerm]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  congr 1
  rw [← Nat.card_eq_fintype_card]
  let relabel : S ≃ Fin S.card := (Fintype.equivFin S).trans
    (finCongr (Fintype.card_coe S))
  exact congrArg (fun n : ℕ ↦ (n : ℝ))
    (Nat.card_congr (relabel.simpleGraph.subtypeEquiv fun T ↦
      (SimpleGraph.Iso.comap relabel.symm T).symm.isTree_iff))

open Classical in
/-- The expected number of size-`j` tree components, counting vertex supports
once and leaving the labelled-tree count explicit. -/
theorem erdosRenyi_integral_tree_component_count {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (j : ℕ) :
    let supportEvent (S : Finset (Fin N)) : Set (Config (Fin N)) :=
      {ω | ((openGraph ω).comap (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ Fin N)).IsTree ∧
        ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y}
    (∫ ω, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
      (supportEvent S).indicator (1 : Config (Fin N) → ℝ) ω ∂law profile) =
      (N.choose j : ℝ) * (Nat.card {T : SimpleGraph (Fin j) // T.IsTree} : ℝ) *
        (p : ℝ) ^ (j - 1) *
        (1 - (p : ℝ)) ^ (j * (N - j) + (j.choose 2 - (j - 1))) := by
  classical
  intro supportEvent
  have hMeas (S : Finset (Fin N)) : MeasurableSet (supportEvent S) :=
    (Set.toFinite (supportEvent S)).measurableSet
  have hTerm (S : Finset (Fin N)) (hS : S.card = j) :
      (law profile).real (supportEvent S) =
        (Nat.card {T : SimpleGraph (Fin j) // T.IsTree} : ℝ) *
          ((p : ℝ) ^ (j - 1) *
            (1 - (p : ℝ)) ^ (j * (N - j) + (j.choose 2 - (j - 1)))) := by
    rw [← hS]
    exact erdosRenyi_tree_component_support_probability profile p hp S
  calc
    _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        ∫ ω, (supportEvent S).indicator (1 : Config (Fin N) → ℝ) ω ∂law profile :=
      MeasureTheory.integral_finsetSum _ (f := fun S ↦ (supportEvent S).indicator 1)
        (fun S _ ↦ (MeasureTheory.integrable_const (1 : ℝ)).indicator (hMeas S))
    _ = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, (law profile).real (supportEvent S) :=
      Finset.sum_congr rfl fun S _ ↦ MeasureTheory.integral_indicator_one (hMeas S)
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        (Nat.card {T : SimpleGraph (Fin j) // T.IsTree} : ℝ) *
          ((p : ℝ) ^ (j - 1) *
            (1 - (p : ℝ)) ^ (j * (N - j) + (j.choose 2 - (j - 1)))) :=
      Finset.sum_congr rfl fun S hS ↦ hTerm S (Finset.mem_powersetCard.mp hS).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
                    Finset.card_univ, Fintype.card_fin]; ring

/-- There is exactly one labelled tree on one vertex. -/
theorem erdosRenyi_card_labelledTrees_one :
    Nat.card {T : SimpleGraph (Fin 1) // T.IsTree} = 1 := by
  have : Subsingleton (SimpleGraph (Fin 1)) :=
    SimpleGraph.subsingleton_iff.mpr inferInstance
  have : Nonempty {T : SimpleGraph (Fin 1) // T.IsTree} :=
    ⟨⟨⊥, SimpleGraph.connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩,
      SimpleGraph.isAcyclic_bot⟩⟩
  exact Nat.card_unique

/-- The loss from requiring disjoint supports absorbs the correction for
edges between the supports at or below the variance threshold. -/
theorem erdosRenyi_choose_le_choose_mul_closing_pow {N j k : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hthreshold : p ≤ 1 / ((N : ℝ) + 1)) :
    ((N - j).choose k : ℝ) ≤ (N.choose k : ℝ) * (1 - p) ^ (j * k) := by
  have hNp : (N : ℝ) * p ≤ 1 := by
    have hd : 0 < (N : ℝ) + 1 := by positivity
    have h := (le_div_iff₀ hd).mp hthreshold
    linarith
  have hp1 : p ≤ 1 :=
    hthreshold.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity))
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hBernoulli : 1 - (j : ℝ) * p ≤ (1 - p) ^ j := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      (one_add_mul_le_pow (a := -p) (by linarith) j)
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k + 1 ≤ N - j
    · have hj : j ≤ N := by omega
      have hk' : k ≤ N := by omega
      have hfactor : ((N - j - k : ℕ) : ℝ) ≤ ((N - k : ℕ) : ℝ) * (1 - p) ^ j := by
        have hn : 0 ≤ ((N - k : ℕ) : ℝ) := by positivity
        have hlo := mul_le_mul_of_nonneg_left hBernoulli hn
        have hmul : ((N - k : ℕ) : ℝ) * p ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N k) hp).trans hNp
        have hscaled := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ j by positivity)
        rw [Nat.cast_sub hk'] at hlo hscaled
        rw [Nat.cast_sub (by omega : k ≤ N - j), Nat.cast_sub hj, Nat.cast_sub hk']
        nlinarith
      have hleft := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.choose_succ_right_eq (N - j) k)
      have hright := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.choose_succ_right_eq N k)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hleft hright
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
      rw [hleft, Nat.mul_succ, pow_add]
      calc
        (↑((N - j).choose k) : ℝ) * ↑(N - j - k) ≤
            (N.choose k : ℝ) * (1 - p) ^ (j * k) * ↑(N - j - k) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ (N.choose k : ℝ) * (1 - p) ^ (j * k) * (↑(N - k) * (1 - p) ^ j) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = ((N.choose k : ℝ) * ↑(N - k)) * ((1 - p) ^ (j * k) * (1 - p) ^ j) := by ring
        _ = _ := by rw [← hright]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : N - j < k + 1), Nat.cast_zero]
      positivity

end PercLib.Models
