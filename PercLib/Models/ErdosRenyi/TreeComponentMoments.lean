/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Moments.Variance
public import PercLib.Percolation.Bond.Basic

import PercLib.Probability.Tags.ProductModel

/-!
# Tree component moments in a finite Erdős–Rényi graph

## Main results

* `PercLib.Models.erdosRenyi_fixed_tree_cylinder` computes the probability of one
  prescribed tree on a fixed support with no open boundary edges.
* `PercLib.Models.erdosRenyi_integral_tree_component_count` sums over all supports.
* `PercLib.Models.erdosRenyi_integral_ordered_distinct_tree_component_count`
  computes the ordered distinct-component expectation, including its disjoint-support correction.
* `PercLib.Models.erdosRenyi_variance_tree_component_count_le_mean` bounds the
  variance of sums of tree-component counts at the stated threshold.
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
private theorem erdosRenyi_fixed_tree_component_event_eq {N : ℕ}
    (S : Finset (Fin N)) (T : SimpleGraph S) :
    let embed : S ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
    let F := (T.map embed).edgeFinset
    let I := ((⊤ : SimpleGraph S).map embed).edgeFinset
    let B := (S ×ˢ Sᶜ).image fun a ↦ s(a.1, a.2)
    {ω : Config (Fin N) | (openGraph ω).comap embed = T ∧
      ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y} =
      {ω | (F : Set (Sym2 (Fin N))) ⊆ ω ∧
        Disjoint ((I \ F ∪ B : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N))) ω} := by
  classical
  intro embed F I B
  have hinner (x y : S) : s(embed x, embed y) ∈ F ↔ T.Adj x y := by
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj_apply]
  have hcomplete (x y : S) : s(embed x, embed y) ∈ I ↔ x ≠ y := by
    rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj_apply, SimpleGraph.top_adj]
  have hB (x y : Fin N) (hx : x ∈ S) (hy : y ∉ S) : s(x, y) ∈ B :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, Finset.mem_compl.mpr hy⟩, rfl⟩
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
  rw [erdosRenyi_fixed_tree_component_event_eq S T]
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
private theorem erdosRenyi_internal_edge_mem {N : ℕ} (V : Finset (Fin N))
    (G : SimpleGraph V) (x y : Fin N) :
    s(x, y) ∈ (G.map (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N)).edgeFinset →
      x ∈ V ∧ y ∈ V := by
  rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj]
  rintro ⟨a, b, _, rfl, rfl⟩
  exact ⟨a.property, b.property⟩

open Classical in
private theorem erdosRenyi_boundary_edge_mem {N : ℕ} (V W : Finset (Fin N)) (x y : Fin N) :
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
  have hShared : H S T ∩ H U R = (S ×ˢ U).image fun a ↦ s(a.1, a.2) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      have hx : x ∈ S → x ∈ U → False := fun hS hU ↦ Finset.disjoint_left.mp hSU hS hU
      have hy : y ∈ S → y ∈ U → False := fun hS hU ↦ Finset.disjoint_left.mp hSU hS hU
      have hiS := hInternal S x y
      have hiU := hInternal U x y
      simp only [H, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
        erdosRenyi_boundary_edge_mem, Finset.mem_compl]
      tauto
  rw [hShared, Finset.card_image_of_injOn, Finset.card_product]
  intro a ha b hb hab
  rcases Sym2.eq_iff.mp hab with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact Prod.ext h₁ h₂
  · exact (Finset.disjoint_left.mp hSU (Finset.mem_product.mp ha).1
      (h₁.symm ▸ (Finset.mem_product.mp hb).2)).elim

open Classical in
private theorem erdosRenyi_closing_edge_not_diag {N : ℕ} (S : Finset (Fin N)) (T : SimpleGraph S)
    (e : Sym2 (Fin N)) :
    let embed : S ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
    let I := ((⊤ : SimpleGraph S).map embed).edgeFinset
    let F := (T.map embed).edgeFinset
    let B := (S ×ˢ Sᶜ).image (fun a ↦ s(a.1, a.2))
    e ∈ I \ F ∪ B → ¬ e.IsDiag := by
  classical
  intro embed I F B he
  rcases Finset.mem_union.mp he with hI | hb
  · have heI : e ∈ I := (Finset.mem_sdiff.mp hI).1
    exact SimpleGraph.not_isDiag_of_mem_edgeFinset
      (G := (⊤ : SimpleGraph S).map embed) heI
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp ha
    rw [Sym2.mk_isDiag_iff]
    exact fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hx)

open Classical in
private noncomputable def erdosRenyiRequiredOpen {N : ℕ} (V : Finset (Fin N)) (G : SimpleGraph V) :
    Finset (Sym2 (Fin N)) :=
  (G.map (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N)).edgeFinset

open Classical in
private noncomputable def erdosRenyiRequiredClosed {N : ℕ}
    (V : Finset (Fin N)) (G : SimpleGraph V) : Finset (Sym2 (Fin N)) :=
  ((⊤ : SimpleGraph V).map (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N)).edgeFinset \
    erdosRenyiRequiredOpen V G ∪
    (V ×ˢ Vᶜ).image (fun a ↦ s(a.1, a.2))

open Classical in
private theorem erdosRenyi_disjoint_tree_cylinders {N : ℕ} (S U : Finset (Fin N))
    (T : SimpleGraph S) (R : SimpleGraph U) (hSU : Disjoint S U) :
    let F := @erdosRenyiRequiredOpen N
    let H := @erdosRenyiRequiredClosed N
    Disjoint (F S T) (F U R) ∧ Disjoint (F S T ∪ F U R) (H S T ∪ H U R) := by
  classical
  intro F H
  have hH (V : Finset (Fin N)) (G : SimpleGraph V) (x y : Fin N)
      (he : s(x, y) ∈ H V G) : x ∈ V ∨ y ∈ V := by
    rcases Finset.mem_union.mp he with he | he
    · have hadj : ((⊤ : SimpleGraph V).map
          (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N)).Adj x y :=
        mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
      obtain ⟨a, _, _, rfl, _⟩ := SimpleGraph.map_adj _ _ _ _ |>.mp hadj
      exact Or.inl a.property
    · rcases (erdosRenyi_boundary_edge_mem V Vᶜ x y).mp he with he | he
      · exact Or.inl he.1
      · exact Or.inr he.1
  have hCross (V W : Finset (Fin N)) (G : SimpleGraph V) (K : SimpleGraph W)
      (hVW : Disjoint V W) : Disjoint (F V G) (H W K) := by
    rw [Finset.disjoint_left]
    intro e hf hh
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hx, hy⟩ := erdosRenyi_internal_edge_mem V G x y hf
      rcases hH W K x y hh with h | h
      · exact Finset.disjoint_left.mp hVW hx h
      · exact Finset.disjoint_left.mp hVW hy h
  have hOwn (V : Finset (Fin N)) (G : SimpleGraph V) : Disjoint (F V G) (H V G) := by
    let I := ((⊤ : SimpleGraph V).map
      (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N)).edgeFinset
    change Disjoint (F V G) (I \ F V G ∪ (V ×ˢ Vᶜ).image (fun a ↦ s(a.1, a.2)))
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_sdiff, Finset.disjoint_left.mpr ?_⟩
    intro e hf hb
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hx, hy⟩ := erdosRenyi_internal_edge_mem V G x y hf
      rcases (erdosRenyi_boundary_edge_mem V Vᶜ x y).mp hb with hb | hb
      · exact (Finset.mem_compl.mp hb.2) hy
      · exact (Finset.mem_compl.mp hb.2) hx
  have hFF : Disjoint (F S T) (F U R) := by
    rw [Finset.disjoint_left]
    intro e hf hg
    induction e using Sym2.ind with
    | h x y =>
      exact Finset.disjoint_left.mp hSU (erdosRenyi_internal_edge_mem S T x y hf).1
        (erdosRenyi_internal_edge_mem U R x y hg).1
  have hFH : Disjoint (F S T ∪ F U R) (H S T ∪ H U R) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hOwn S T, hCross S U T R hSU⟩,
        Finset.disjoint_union_right.mpr ⟨hCross U S R T hSU.symm, hOwn U R⟩⟩
  exact ⟨hFF, hFH⟩

open Classical in
/-- Two prescribed induced tree components on disjoint supports share the
requirement that all edges between the supports are closed. -/
theorem erdosRenyi_fixed_tree_component_pair_mul {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p)
    (S U : Finset (Fin N)) (hSU : Disjoint S U) (T : SimpleGraph S) (R : SimpleGraph U) :
    let E (V : Finset (Fin N)) (G : SimpleGraph V) : Set (Config (Fin N)) :=
      {ω | (openGraph ω).comap (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N) = G ∧
        ∀ x ∈ V, ∀ y ∉ V, ¬ (openGraph ω).Adj x y}
    (law profile).real (E S T ∩ E U R) * (1 - (p : ℝ)) ^ (S.card * U.card) =
      (law profile).real (E S T) * (law profile).real (E U R) := by
  classical
  intro E
  let F := @erdosRenyiRequiredOpen N
  let H := @erdosRenyiRequiredClosed N
  have hDisj := erdosRenyi_disjoint_tree_cylinders S U T R hSU
  have hOpen (e : Sym2 (Fin N)) (he : e ∈ F S T ∪ F U R) : ¬ e.IsDiag := by
    rcases Finset.mem_union.mp he with he | he
    · exact SimpleGraph.not_isDiag_of_mem_edgeFinset
        (G := T.map (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ Fin N)) he
    · exact SimpleGraph.not_isDiag_of_mem_edgeFinset
        (G := R.map (⟨Subtype.val, Subtype.val_injective⟩ : U ↪ Fin N)) he
  have hClosed (e : Sym2 (Fin N)) (he : e ∈ H S T ∪ H U R) : ¬ e.IsDiag :=
    (Finset.mem_union.mp he).elim (erdosRenyi_closing_edge_not_diag S T e)
      (erdosRenyi_closing_edge_not_diag U R e)
  let cylinder (V : Finset (Fin N)) (G : SimpleGraph V) : Set (Config (Fin N)) :=
    {ω | (F V G : Set (Sym2 (Fin N))) ⊆ ω ∧ Disjoint (H V G : Set (Sym2 (Fin N))) ω}
  have hEvent (V : Finset (Fin N)) (G : SimpleGraph V) : E V G = cylinder V G :=
    erdosRenyi_fixed_tree_component_event_eq V G
  have hPair : (law profile).real (cylinder S T ∩ cylinder U R) *
      (1 - (p : ℝ)) ^ (H S T ∩ H U R).card =
      (law profile).real (cylinder S T) * (law profile).real (cylinder U R) :=
    erdosRenyi_open_closed_inter_mul profile p hp (F S T) (F U R) (H S T) (H U R)
      hDisj.1 hDisj.2 hOpen hClosed
  have hCard : (H S T ∩ H U R).card = S.card * U.card :=
    erdosRenyi_card_shared_tree_closures S U hSU T R
  rw [hEvent S T, hEvent U R, ← hCard]
  exact hPair

/-- The event that the given support is exactly one component and its induced
open graph is a tree. -/
def erdosRenyiTreeComponentEvent {N : ℕ} (S : Finset (Fin N)) : Set (Config (Fin N)) :=
  {ω | ((openGraph ω).comap (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ Fin N)).IsTree ∧
    ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y}

private theorem erdosRenyi_prescribed_tree_events {N : ℕ} (S : Finset (Fin N)) :
    let E (T : {G : SimpleGraph S // G.IsTree}) : Set (Config (Fin N)) :=
      {ω | (openGraph ω).comap (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ Fin N) = T.val ∧
        ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y}
    (⋃ T, E T) = erdosRenyiTreeComponentEvent S ∧
      Pairwise (fun T R ↦ Disjoint (E T) (E R)) := by
  intro E
  constructor
  · ext ω
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨T, hω⟩ ↦ ⟨hω.1.symm ▸ T.property, hω.2⟩,
      fun hω ↦ ⟨⟨_, hω.1⟩, rfl, hω.2⟩⟩
  · intro T R hTR
    exact Set.disjoint_left.mpr fun _ hT hR ↦ hTR (Subtype.ext (hT.1.symm.trans hR.1))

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
  obtain ⟨hUnion, hDisjoint⟩ : (⋃ T, events T) = erdosRenyiTreeComponentEvent S ∧
      Pairwise (fun T U : Trees ↦ Disjoint (events T) (events U)) :=
    erdosRenyi_prescribed_tree_events S
  change (law profile).real (erdosRenyiTreeComponentEvent S) = _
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

/-- After summing over all internal tree graphs, disjoint supports have the
same closing-edge correction as the two prescribed graphs. -/
theorem erdosRenyi_tree_component_support_pair_mul {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p)
    (S U : Finset (Fin N)) (hSU : Disjoint S U) :
    (law profile).real (erdosRenyiTreeComponentEvent S ∩ erdosRenyiTreeComponentEvent U) *
        (1 - (p : ℝ)) ^ (S.card * U.card) =
      (law profile).real (erdosRenyiTreeComponentEvent S) *
        (law profile).real (erdosRenyiTreeComponentEvent U) := by
  classical
  let Trees (V : Finset (Fin N)) := {T : SimpleGraph V // T.IsTree}
  let E {V : Finset (Fin N)} (T : Trees V) : Set (Config (Fin N)) :=
    {ω | (openGraph ω).comap (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N) = T.val ∧
      ∀ x ∈ V, ∀ y ∉ V, ¬ (openGraph ω).Adj x y}
  let : Fintype (Trees S) := Fintype.ofFinite (Trees S)
  let : Fintype (Trees U) := Fintype.ofFinite (Trees U)
  let μ := law profile
  let qFactor : ℝ := (1 - (p : ℝ)) ^ (S.card * U.card)
  obtain ⟨hS, hds⟩ : (⋃ T : Trees S, E T) = erdosRenyiTreeComponentEvent S ∧
      Pairwise (fun T R : Trees S ↦ Disjoint (E T) (E R)) :=
    erdosRenyi_prescribed_tree_events S
  obtain ⟨hU, hdu⟩ : (⋃ T : Trees U, E T) = erdosRenyiTreeComponentEvent U ∧
      Pairwise (fun T R : Trees U ↦ Disjoint (E T) (E R)) :=
    erdosRenyi_prescribed_tree_events U
  have hSum {α : Type} [Fintype α] (A : α → Set (Config (Fin N)))
      (hd : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
      μ.real (⋃ i, A i) = ∑ i, μ.real (A i) :=
    MeasureTheory.measureReal_iUnion_fintype hd (fun i ↦ (Set.toFinite (A i)).measurableSet)
  have hTerm (T : Trees S) (R : Trees U) :
      μ.real (E T ∩ E R) * qFactor = μ.real (E T) * μ.real (E R) :=
    erdosRenyi_fixed_tree_component_pair_mul profile p hp S U hSU T.val R.val
  change μ.real (_ ∩ _) * qFactor = μ.real _ * μ.real _
  rw [← hS, ← hU, Set.iUnion_inter_iUnion]
  rw [hSum _ (fun T R hTR ↦ (hds hTR).mono
    (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
    (Set.iUnion_subset fun _ ↦ Set.inter_subset_left))]
  have hInner (T : Trees S) :
      μ.real (⋃ R : Trees U, E T ∩ E R) = ∑ R : Trees U, μ.real (E T ∩ E R) :=
    hSum _ (fun R R' hne ↦ (hdu hne).mono Set.inter_subset_right Set.inter_subset_right)
  simp_rw [hInner, Finset.sum_mul, hTerm]
  rw [hSum _ hds, hSum _ hdu, Finset.sum_mul_sum]

/-- The number of size-`j` tree components, counted by their vertex supports
and viewed as a real-valued random variable. -/
noncomputable def erdosRenyiTreeComponentCount {N : ℕ} (j : ℕ) (ω : Config (Fin N)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
    (erdosRenyiTreeComponentEvent S).indicator 1 ω

private noncomputable def erdosRenyiDistinctTreeComponentPairs {N : ℕ} (j k : ℕ)
    (ω : Config (Fin N)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∑ U ∈ Sᶜ.powersetCard k,
    (erdosRenyiTreeComponentEvent S ∩ erdosRenyiTreeComponentEvent U).indicator 1 ω

private theorem erdosRenyi_supports_disjoint_of_ne {N : ℕ} {ω : Config (Fin N)}
    {S U : Finset (Fin N)} (hS : ω ∈ erdosRenyiTreeComponentEvent S)
    (hU : ω ∈ erdosRenyiTreeComponentEvent U) (hne : S ≠ U) : Disjoint S U := by
  rw [Finset.disjoint_left]
  intro x hxS hxU
  have hs := (erdosRenyi_cluster_eq_support_iff ω S ⟨x, hxS⟩ hS.1.1).mpr hS.2
  have hu := (erdosRenyi_cluster_eq_support_iff ω U ⟨x, hxU⟩ hU.1.1).mpr hU.2
  exact hne (Finset.coe_injective (hs.symm.trans hu))

private theorem erdosRenyi_distinct_tree_component_pairs_eq {N : ℕ}
    {j : ℕ} (hj : 0 < j) (k : ℕ) (ω : Config (Fin N)) :
    erdosRenyiDistinctTreeComponentPairs j k ω =
      erdosRenyiTreeComponentCount j ω * erdosRenyiTreeComponentCount k ω -
        (if j = k then erdosRenyiTreeComponentCount j ω else 0) := by
  classical
  let K := (Finset.univ : Finset (Fin N)).powersetCard k
  let e (S : Finset (Fin N)) :=
    (erdosRenyiTreeComponentEvent S).indicator (1 : Config (Fin N) → ℝ) ω
  let f (S U : Finset (Fin N)) :=
    (erdosRenyiTreeComponentEvent S ∩ erdosRenyiTreeComponentEvent U).indicator
      (1 : Config (Fin N) → ℝ) ω
  have hprod (S U : Finset (Fin N)) : e S * e U = f S U := by
    by_cases hS : ω ∈ erdosRenyiTreeComponentEvent S <;>
      by_cases hU : ω ∈ erdosRenyiTreeComponentEvent U <;>
      simp [e, f, Set.indicator_apply, hS, hU]
  have hrow (S : Finset (Fin N)) (hS : S.card = j) :
      ∑ U ∈ K, f S U =
        (∑ U ∈ Sᶜ.powersetCard k, f S U) + (if j = k then e S else 0) := by
    have hfilter : K.filter (Disjoint S) = Sᶜ.powersetCard k := by
      ext U
      simp only [K, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_compl_iff_disjoint_left]
      exact and_comm
    rw [← Finset.sum_filter_add_sum_filter_not K (Disjoint S) (f S), hfilter]
    congr 1
    have hterm (U : Finset (Fin N)) (hU : U ∈ K.filter (fun U ↦ ¬ Disjoint S U)) :
        f S U = if U = S then e U else 0 := by
      split_ifs with he
      · subst U
        simp [f, e]
      · apply Set.indicator_of_notMem
        intro h
        exact (Finset.mem_filter.mp hU).2 (erdosRenyi_supports_disjoint_of_ne h.1 h.2 (Ne.symm he))
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hnonempty : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ hj)
    simp [K, Finset.mem_powersetCard, hS, hnonempty.ne_empty]
  simp only [erdosRenyiDistinctTreeComponentPairs, erdosRenyiTreeComponentCount]
  change (∑ S ∈ _, ∑ U ∈ Sᶜ.powersetCard k, f S U) =
    (∑ S ∈ _, e S) * (∑ U ∈ K, e U) - (if j = k then (∑ S ∈ _, e S) else 0)
  rw [Finset.sum_mul_sum]
  simp_rw [hprod]
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∑ U ∈ K, f S U =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        ((∑ U ∈ Sᶜ.powersetCard k, f S U) + (if j = k then e S else 0)) :=
    Finset.sum_congr rfl fun S hS ↦ hrow S (Finset.mem_powersetCard.mp hS).2
  rw [hsum, Finset.sum_add_distrib]
  split_ifs <;> simp

/-- The mean count with the labelled-tree enumeration kept explicit. -/
theorem erdosRenyi_tree_component_mean {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (j : ℕ) :
    (∫ ω, erdosRenyiTreeComponentCount j ω ∂law profile) =
      (N.choose j : ℝ) * (Nat.card {T : SimpleGraph (Fin j) // T.IsTree} : ℝ) *
        (p : ℝ) ^ (j - 1) *
        (1 - (p : ℝ)) ^ (j * (N - j) + (j.choose 2 - (j - 1))) :=
  erdosRenyi_integral_tree_component_count profile p hp j

/-- The mean number of ordered pairs of distinct tree components of sizes
`j` and `k`. Disjoint supports are impossible when `j + k > N`. -/
theorem erdosRenyi_integral_ordered_distinct_tree_component_count {N j k : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (hp1 : (p : ℝ) < 1)
    (hj : 0 < j) (hk : k ≤ N) :
    let a (i : ℕ) := ∫ ω, erdosRenyiTreeComponentCount i ω ∂law profile
    (∫ ω, erdosRenyiTreeComponentCount j ω * erdosRenyiTreeComponentCount k ω -
      (if j = k then erdosRenyiTreeComponentCount j ω else 0) ∂law profile) =
      if j + k ≤ N then
        a j * a k * ((N - j).choose k / (N.choose k : ℝ)) * (1 / (1 - (p : ℝ)) ^ (j * k))
      else 0 := by
  classical
  intro a
  simp_rw [← erdosRenyi_distinct_tree_component_pairs_eq hj k]
  let μ := law profile
  let E := @erdosRenyiTreeComponentEvent N
  let b (i : ℕ) : ℝ := (Nat.card {T : SimpleGraph (Fin i) // T.IsTree} : ℝ) *
    ((p : ℝ) ^ (i - 1) * (1 - (p : ℝ)) ^ (i * (N - i) + (i.choose 2 - (i - 1))))
  let q : ℝ := 1 - (p : ℝ)
  have hq : q ^ (j * k) ≠ 0 := pow_ne_zero _ (sub_pos.mpr hp1).ne'
  have hChoose : (N.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have ha (i : ℕ) : a i = (N.choose i : ℝ) * b i := by
    dsimp only [a, b]
    rw [erdosRenyi_tree_component_mean profile p hp i]
    ring
  have hSupport (S : Finset (Fin N)) {i : ℕ} (hi : S.card = i) : μ.real (E S) = b i := by
    subst i
    exact erdosRenyi_tree_component_support_probability profile p hp S
  have hTerm (S U : Finset (Fin N)) (hs : S.card = j) (hu : U.card = k)
      (hd : Disjoint S U) :
      (∫ ω, (E S ∩ E U).indicator (1 : Config (Fin N) → ℝ) ω ∂μ) =
        b j * b k / q ^ (j * k) := by
    rw [MeasureTheory.integral_indicator_one ((Set.toFinite (E S ∩ E U)).measurableSet)]
    apply (eq_div_iff hq).mpr
    rw [← hSupport S hs, ← hSupport U hu]
    simpa only [hs, hu, q] using erdosRenyi_tree_component_support_pair_mul profile p hp S U hd
  have hIntegralRow (S : Finset (Fin N)) (hs : S.card = j) :
      (∫ ω, ∑ U ∈ Sᶜ.powersetCard k, (E S ∩ E U).indicator (1 : Config (Fin N) → ℝ) ω ∂μ) =
        ((N - j).choose k : ℝ) * (b j * b k / q ^ (j * k)) := by
    rw [MeasureTheory.integral_finsetSum _ (f := fun U ↦ (E S ∩ E U).indicator 1)
      (fun _ _ ↦ MeasureTheory.Integrable.of_finite)]
    have hrow : ∑ U ∈ Sᶜ.powersetCard k,
        (∫ ω, (E S ∩ E U).indicator (1 : Config (Fin N) → ℝ) ω ∂μ) =
        ∑ _U ∈ Sᶜ.powersetCard k, b j * b k / q ^ (j * k) := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
      exact hTerm S U hs hcard (Finset.subset_compl_iff_disjoint_left.mp hsub)
    rw [hrow, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_compl,
      Fintype.card_fin, hs]
  have hIntegral :
      (∫ ω, erdosRenyiDistinctTreeComponentPairs j k ω ∂μ) =
        (N.choose j : ℝ) * ((N - j).choose k : ℝ) * (b j * b k / q ^ (j * k)) := by
    change (∫ ω, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∑ U ∈ Sᶜ.powersetCard k,
        (E S ∩ E U).indicator (1 : Config (Fin N) → ℝ) ω ∂μ) = _
    rw [MeasureTheory.integral_finsetSum _ (f := fun S ω ↦
      ∑ U ∈ Sᶜ.powersetCard k, (E S ∩ E U).indicator 1 ω)
      (fun _ _ ↦ MeasureTheory.Integrable.of_finite)]
    have hrows :=
      Finset.sum_congr (rfl : (Finset.univ : Finset (Fin N)).powersetCard j = _)
        (fun S hS ↦ hIntegralRow S (Finset.mem_powersetCard.mp hS).2)
    rw [hrows, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [hIntegral]
  split_ifs with h
  · rw [ha, ha]
    change _ = _ * _ * (1 / q ^ (j * k))
    field_simp
  · by_cases hjN : j ≤ N
    · rw [Nat.choose_eq_zero_of_lt (by omega : N - j < k)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < j)]
      simp

/-- At the subcritical threshold, the averaged distinct-pair contribution is
bounded by the product of the single-count means. -/
private theorem erdosRenyi_integral_distinct_pairs_le {N j k : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p)
    (hthreshold : (p : ℝ) ≤ 1 / ((N : ℝ) + 1)) (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hj : 0 < j) (hk : k ≤ N) :
    (∫ ω, erdosRenyiDistinctTreeComponentPairs j k ω ∂law profile) ≤
      (∫ ω, erdosRenyiTreeComponentCount j ω ∂law profile) *
        (∫ ω, erdosRenyiTreeComponentCount k ω ∂law profile) := by
  classical
  let a (i : ℕ) := ∫ ω, erdosRenyiTreeComponentCount i ω ∂law profile
  have ha (i : ℕ) : 0 ≤ a i := by
    apply MeasureTheory.integral_nonneg
    intro ω
    exact Finset.sum_nonneg fun S _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [show (∫ ω, erdosRenyiDistinctTreeComponentPairs j k ω ∂law profile) =
      ∫ ω, erdosRenyiTreeComponentCount j ω * erdosRenyiTreeComponentCount k ω -
        (if j = k then erdosRenyiTreeComponentCount j ω else 0) ∂law profile from
    MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall
      (erdosRenyi_distinct_tree_component_pairs_eq hj k)]
  rw [erdosRenyi_integral_ordered_distinct_tree_component_count profile p hp hp1 hj hk]
  change (if j + k ≤ N then a j * a k * _ * _ else 0) ≤ a j * a k
  split_ifs
  · have hchoose : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hq : 0 < (1 - (p : ℝ)) ^ (j * k) := pow_pos (sub_pos.mpr hp1) _
    have hcorrection :
        ((N - j).choose k : ℝ) / (N.choose k : ℝ) ≤ (1 - (p : ℝ)) ^ (j * k) :=
      (div_le_iff₀ hchoose).mpr (by
        rw [mul_comm]
        exact erdosRenyi_choose_le_choose_mul_closing_pow hp0 hthreshold)
    rw [mul_assoc, ← div_eq_mul_one_div]
    exact mul_le_of_le_one_right (mul_nonneg (ha j) (ha k)) ((div_le_one hq).mpr hcorrection)
  · exact mul_nonneg (ha j) (ha k)

/-- For any family of positive sizes in a finite Erdős–Rényi graph at
`0 < p ≤ 1/(N+1)`, the count of tree components of those sizes has variance
at most its mean. -/
theorem erdosRenyi_variance_tree_component_count_le_mean {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (hp0 : 0 < (p : ℝ))
    (hthreshold : (p : ℝ) ≤ 1 / ((N : ℝ) + 1))
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ N) :
    let X (ω : Config (Fin N)) := ∑ j ∈ J, erdosRenyiTreeComponentCount j ω
    ProbabilityTheory.variance X (law profile) ≤ ∫ ω, X ω ∂law profile := by
  classical
  intro X
  let μ := law profile
  let a (j : ℕ) := ∫ ω, erdosRenyiTreeComponentCount j ω ∂μ
  let Y (ω : Config (Fin N)) := ∑ j ∈ J, ∑ k ∈ J, erdosRenyiDistinctTreeComponentPairs j k ω
  have hpoint (ω : Config (Fin N)) : X ω ^ 2 = X ω + Y ω := by
    have hrow (j : ℕ) (hj : j ∈ J) :
        (∑ k ∈ J, erdosRenyiDistinctTreeComponentPairs j k ω) =
          (∑ k ∈ J, erdosRenyiTreeComponentCount j ω * erdosRenyiTreeComponentCount k ω) -
            erdosRenyiTreeComponentCount j ω := by
      simp_rw [erdosRenyi_distinct_tree_component_pairs_eq (hJ j hj).1]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left hj]
    change (∑ j ∈ J, erdosRenyiTreeComponentCount j ω) ^ 2 =
      (∑ j ∈ J, erdosRenyiTreeComponentCount j ω) +
        ∑ j ∈ J, ∑ k ∈ J, erdosRenyiDistinctTreeComponentPairs j k ω
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_congr rfl hrow, Finset.sum_sub_distrib]
    ring
  have hX : MeasureTheory.MemLp X 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq MeasureTheory.Integrable.of_finite.1).mpr
      MeasureTheory.Integrable.of_finite
  have hMean : (∫ ω, X ω ∂μ) = ∑ j ∈ J, a j :=
    MeasureTheory.integral_finsetSum J (f := fun j ↦ erdosRenyiTreeComponentCount j)
      (fun _ _ ↦ MeasureTheory.Integrable.of_finite)
  have hY : (∫ ω, Y ω ∂μ) ≤ (∫ ω, X ω ∂μ) ^ 2 := by
    change (∫ ω, ∑ j ∈ J, ∑ k ∈ J, erdosRenyiDistinctTreeComponentPairs j k ω ∂μ) ≤ _
    rw [MeasureTheory.integral_finsetSum J (f := fun j ω ↦
      ∑ k ∈ J, erdosRenyiDistinctTreeComponentPairs j k ω)
      (fun _ _ ↦ MeasureTheory.Integrable.of_finite), hMean, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [MeasureTheory.integral_finsetSum J (f := fun k ↦ erdosRenyiDistinctTreeComponentPairs j k)
      (fun _ _ ↦ MeasureTheory.Integrable.of_finite)]
    have hN : 0 < N := (hJ j hj).1.trans (hJ j hj).2
    have hp1 : (p : ℝ) < 1 := hthreshold.trans_lt
      ((div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_of_le hN))
    exact Finset.sum_le_sum fun k hk ↦
      erdosRenyi_integral_distinct_pairs_le profile p hp hthreshold hp0.le hp1
        (hJ j hj).1 (hJ k hk).2
  have hSecond : (∫ ω, (X ω) ^ 2 ∂μ) = (∫ ω, X ω ∂μ) + (∫ ω, Y ω ∂μ) := by
    simp_rw [hpoint]
    exact MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite
  rw [ProbabilityTheory.variance_eq_sub hX]
  change (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 ≤ ∫ ω, X ω ∂μ
  rw [hSecond]
  linarith

end PercLib.Models
