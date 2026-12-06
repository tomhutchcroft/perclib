/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-05. No upstream proof is copied.
Mathematical reference: W. Werner, Lectures on two-dimensional critical percolation,
arXiv:0710.0856, first exercise sheet; H. Kesten, V. Sidoravicius, Y. Zhang, Almost all words
are seen in critical site percolation on the triangular lattice, Electron. J. Probab. 3 (1998),
for the five-arm exponent.
-/
module

public import PercLib.Models.Planar.Arms.MultiArmBasics

/-!
# Open paths and dual paths between outer faces of a box

Let `R = Icc lo hi` be a box of `ℤ²` of positive width and height. Faces are dual vertices, the
face `f` standing for the unit square with lower-left corner `f`; the faces inside `R` form the
box `Icc lo (hi - 1)`. A **dual path in the box** is a walk of faces along dual edges open in
`dualConfig η` that cross edges of `R` (both ends in `R`), as in `QuadDuality.lean`; two faces are
**dual-joined in the box** when such a path joins them inside `Icc (lo - 1) hi`.

A face `f` outside `R` with a neighbour `f'` inside `R` sits at the boundary edge between them,
whose midpoint in the doubled lattice is `f' + f + (1, 1)`; its perimeter position on the doubled
box `Icc (2 lo) (2 hi)` is odd, while a boundary point `u` of `R` has the even position
`2 · perimeterPos lo hi u`. These are the positions used for the landing points of arms
(`landingPos`).

* **Same side.** Let an open path inside `R` join boundary points `u` and `v`. Two outer faces that
  are dual-joined in the box have their boundary edges on the same side of `u` and `v`: the
  midpoint of one lies strictly between `u` and `v` counterclockwise exactly when the midpoint of
  the other does. In the doubled lattice the open path becomes a walk through doubled vertices and
  midpoints of open edges, and a piece of the dual path between two consecutive visits of outer
  faces becomes a walk through doubled faces and midpoints of closed edges inside the doubled box.
  Such walks are disjoint, so the interlacing lemma (primal–primal form, in the doubled box) keeps
  the side from one outer face to the next. Working in the doubled lattice avoids the degenerate
  case of the mixed interlacing lemma, where the open path ends at both corners of the boundary
  edge of an outer face.
* **Dual arms.** Every face of a dual arm is dual-joined in the box to its first face, and two
  dual arms whose first faces are dual-joined in the box land on the same side of every open path
  of the box between boundary points.
* **Faces around a vertex.** If no edge of `η` touches a vertex `x` in the interior of `R`, the
  four faces at `x` are dual-joined in the box (by the duals of the four edges at `x`).

## Main results

* `exists_mem_support_of_sbtw`: the interlacing lemma (primal–primal) in cyclic form.
* `sbtw_perimeterPos_iff_of_mem_localConn`: an open path and a dual path between outer faces,
  same side.
* `IsDualArm.mem_localConn`: every face of a dual arm is dual-joined in the box to its first face.
* `sbtw_landingPos_iff_of_mem_localConn`, `sbtw_landingPos_iff_of_isOpenArm`: two dual arms with
  dual-joined first faces land on the same side of an open path, for instance of the path made of
  two open arms from one point.
* `dualConfig_inter_mem_localConn_of_forall_notMem`: the four faces at an interior vertex
  untouched by `η` are dual-joined in the box.
-/

@[expose] public section

open Set PercLib.Percolation.Bond PercLib.Models.Site

namespace PercLib.Models.Planar

/-! ### Interlacing in cyclic form -/

/-- **Interlacing lemma, cyclic form.** Two walks in a box of `ℤ²` with their ends on the boundary
share a vertex when their ends alternate around the boundary: counterclockwise, the start `u` of
the second walk lies strictly between the start `a` and the end `b` of the first, and its end `w`
strictly between `b` and `a`. -/
theorem exists_mem_support_of_sbtw {lo hi a b u w : LatticeSite 2} (p : (zdGraph 2).Walk a b)
    (q : (zdGraph 2).Walk u w) (hp : ∀ v ∈ p.support, v ∈ Icc lo hi)
    (hq : ∀ v ∈ q.support, v ∈ Icc lo hi) (ha : a ∈ boxBoundary lo hi)
    (hb : b ∈ boxBoundary lo hi) (hu : u ∈ boxBoundary lo hi) (hw : w ∈ boxBoundary lo hi)
    (hu' : sbtw (perimeterPos lo hi a) (perimeterPos lo hi u) (perimeterPos lo hi b))
    (hw' : sbtw (perimeterPos lo hi a) (perimeterPos lo hi b) (perimeterPos lo hi w)) :
    ∃ v ∈ p.support, v ∈ q.support := by
  rw [Int.sbtw_iff] at hu' hw'
  rcases lt_or_gt_of_ne (show perimeterPos lo hi a ≠ perimeterPos lo hi b by omega) with
    hab | hab
  · exact exists_mem_support_of_interlaced p q hp hq ha hb hu hw
      (Or.inl ⟨by omega, by omega, by omega⟩)
  · have hq' : ∀ v ∈ q.reverse.support, v ∈ Icc lo hi := fun v hv => hq v (by
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv)
    obtain ⟨v, hv, hv'⟩ := exists_mem_support_of_interlaced p q.reverse hp hq' ha hb hw hu
      (Or.inr ⟨by omega, by omega, by omega⟩)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv'
    exact ⟨v, hv, hv'⟩

/-! ### Points of the doubled lattice -/

/-- Doubling maps boundary points of a box to boundary points of the doubled box. -/
theorem two_nsmul_mem_boxBoundary {lo hi u : LatticeSite 2} (hu : u ∈ boxBoundary lo hi) :
    2 • u ∈ boxBoundary (2 • lo) (2 • hi) := by
  rw [mem_boxBoundary_two_iff] at hu
  rw [mem_boxBoundary_two_nsmul_iff]
  simp only [two_nsmul, Pi.add_apply]
  omega

/-- **A point outside a box has at most one neighbour in it.** -/
theorem eq_of_adj_of_adj_of_notMem_Icc {lo hi f g g' : LatticeSite 2} (hf : f ∉ Icc lo hi)
    (hg : g ∈ Icc lo hi) (hg' : g' ∈ Icc lo hi) (h : (zdGraph 2).Adj g f)
    (h' : (zdGraph 2).Adj g' f) : g = g' := by
  rw [mem_Icc_two_iff] at hf hg hg'
  rw [zdGraph_two_adj_iff] at h h'
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> omega

/-- **Doubled vertices and doubled faces never meet.** A point of the doubled lattice that is a
doubled vertex or the midpoint of an edge of `η` differs from a point that is a doubled face
(`2w + (1, 1)`) or the midpoint of an edge not in `η`: doubled vertices are even–even, doubled
faces odd–odd, midpoints of edges even–odd or odd–even, and equal midpoints come from one
edge. -/
theorem ne_of_two_nsmul_or_mem_of_two_nsmul_add_one_or_notMem {η : Config (LatticeSite 2)}
    {z z' : LatticeSite 2}
    (hz : (∃ w, z = 2 • w) ∨ ∃ u v, (zdGraph 2).Adj u v ∧ s(u, v) ∈ η ∧ z = u + v)
    (hz' : (∃ w, z' = 2 • w + 1) ∨ ∃ u v, (zdGraph 2).Adj u v ∧ s(u, v) ∉ η ∧ z' = u + v) :
    z ≠ z' := by
  rintro rfl
  rcases hz with ⟨w, rfl⟩ | ⟨u, v, huv, hη, rfl⟩ <;>
    rcases hz' with ⟨w', hw'⟩ | ⟨u', v', huv', hη', he⟩
  · have e0 := congrFun hw' 0
    simp only [Pi.add_apply, Pi.one_apply, two_nsmul] at e0
    omega
  · have e0 := congrFun he 0
    have e1 := congrFun he 1
    rw [zdGraph_two_adj_iff] at huv'
    simp only [Pi.add_apply, two_nsmul] at e0 e1
    omega
  · have e0 := congrFun hw' 0
    have e1 := congrFun hw' 1
    rw [zdGraph_two_adj_iff] at huv
    simp only [Pi.add_apply, Pi.one_apply, two_nsmul] at e0 e1
    omega
  · rcases eq_and_eq_or_of_add_eq huv huv' he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hη' hη
    · exact hη' (by rw [Sym2.eq_swap]; exact hη)

/-- **The doubled open walk.** A walk `P` of `ℤ²` in the box `Icc lo hi` along edges of `η` gives
a walk of the doubled lattice from `2u` to `2v` in the doubled box `Icc (2 lo) (2 hi)` through
doubled vertices and midpoints of edges of `η`. -/
theorem exists_walk_two_nsmul {lo hi u v : LatticeSite 2} {η : Config (LatticeSite 2)}
    (P : (zdGraph 2).Walk u v) (hPη : ∀ e ∈ P.edges, e ∈ η)
    (hP : ∀ w ∈ P.support, w ∈ Icc lo hi) :
    ∃ Q : (zdGraph 2).Walk (2 • u) (2 • v), ∀ z ∈ Q.support, z ∈ Icc (2 • lo) (2 • hi) ∧
      ((∃ w, z = 2 • w) ∨ ∃ a b, (zdGraph 2).Adj a b ∧ s(a, b) ∈ η ∧ z = a + b) := by
  obtain ⟨Q, hQ⟩ := exists_walk_double 0 P
  refine ⟨Q.copy (add_zero _) (add_zero _), fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_copy, hQ] at hz
  rcases hz with ⟨w, hw, rfl⟩ | ⟨δ, hδ, rfl⟩
  · have hwR := hP w hw
    rw [mem_Icc_two_iff] at hwR
    refine ⟨?_, Or.inl ⟨w, add_zero _⟩⟩
    rw [mem_Icc_two_nsmul_iff]
    simp only [Pi.add_apply, two_nsmul, Pi.zero_apply]
    omega
  · have h₁ := hP _ (P.dart_fst_mem_support_of_mem_darts hδ)
    have h₂ := hP _ (P.dart_snd_mem_support_of_mem_darts hδ)
    have hδe : s(δ.fst, δ.snd) ∈ P.edges := List.mem_map_of_mem hδ
    rw [mem_Icc_two_iff] at h₁ h₂
    refine ⟨?_, Or.inr ⟨δ.fst, δ.snd, δ.adj, hPη _ hδe, add_zero _⟩⟩
    rw [mem_Icc_two_nsmul_iff]
    simp only [Pi.add_apply, Pi.zero_apply]
    omega

/-! ### Dual edges of the box -/

section Box

variable {lo hi : LatticeSite 2} {η : Config (LatticeSite 2)}

/-- **The edge crossed by a dual edge of the box.** If the faces `h` and `h'` are joined by a dual
edge open in `dualConfig η` that crosses an edge of the box, that edge has both ends in the box,
is not in `η`, and its midpoint in the doubled lattice (the sum of its ends) is the midpoint
`h + h' + (1, 1)` of the dual edge. -/
theorem exists_adj_add_eq_of_mem {h h' : LatticeSite 2}
    (hD : s(h, h') ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi}) :
    ∃ u v, (zdGraph 2).Adj u v ∧ u ∈ Icc lo hi ∧ v ∈ Icc lo hi ∧ s(u, v) ∉ η ∧
      h + h' + 1 = u + v := by
  obtain ⟨hd, e, ⟨he, heR⟩, hee⟩ := hD
  rw [← hee, dualEdge_mem_dualConfig_iff he] at hd
  obtain ⟨x, y, rfl | rfl⟩ := (mem_edgeSet_zdGraph_two_iff e).1 he
  · refine ⟨![x, y], ![x + 1, y], he, heR _ (Sym2.mem_mk_left _ _),
      heR _ (Sym2.mem_mk_right _ _), hd, ?_⟩
    rw [dualEdge_horizontal, Sym2.eq_iff] at hee
    rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
        simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        omega
  · refine ⟨![x, y], ![x, y + 1], he, heR _ (Sym2.mem_mk_left _ _),
      heR _ (Sym2.mem_mk_right _ _), hd, ?_⟩
    rw [dualEdge_vertical, Sym2.eq_iff] at hee
    rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
        simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        omega

/-- **The neighbour of an outer face across the box.** In a box of positive width and height, a
face joined to a face outside the box by a dual edge of the box lies inside the box. -/
theorem mem_Icc_of_mem_dualConfig_inter (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    {f f' : LatticeSite 2}
    (hD : s(f', f) ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi})
    (hf : f ∉ Icc lo (hi - 1)) : f' ∈ Icc lo (hi - 1) := by
  obtain ⟨hd, e, ⟨he, heR⟩, hee⟩ := hD
  have hne : f' ≠ f := ((SimpleGraph.mem_edgeSet _).1 (dualConfig_subset_edgeSet η hd)).ne
  by_contra hf'
  refine hne (eq_of_mem_dualEdge_of_notMem_Icc h₀ h₁ he heR hf' hf ?_ ?_)
  · rw [hee]
    exact Sym2.mem_mk_left _ _
  · rw [hee]
    exact Sym2.mem_mk_right _ _

/-- **The midpoint of the boundary edge of an outer face.** If `f'` is a face inside the box and
`f` a neighbouring face outside it, the midpoint `f' + f + (1, 1)` of the boundary edge between
them lies on the boundary of the doubled box. -/
theorem add_add_one_mem_boxBoundary {f f' : LatticeSite 2} (hf' : f' ∈ Icc lo (hi - 1))
    (hf : f ∉ Icc lo (hi - 1)) (h : (zdGraph 2).Adj f' f) :
    f' + f + 1 ∈ boxBoundary (2 • lo) (2 • hi) := by
  rw [mem_Icc_two_iff] at hf hf'
  rw [zdGraph_two_adj_iff] at h
  rw [mem_boxBoundary_two_nsmul_iff]
  simp only [Pi.sub_apply, Pi.one_apply] at hf hf'
  simp only [Pi.add_apply, Pi.one_apply]
  omega

/-- **Odd and even positions.** The midpoint of the boundary edge of an outer face and a doubled
boundary point have different positions on the doubled box. -/
theorem perimeterPos_add_add_one_ne {f f' u : LatticeSite 2} (hf' : f' ∈ Icc lo (hi - 1))
    (hf : f ∉ Icc lo (hi - 1)) (h : (zdGraph 2).Adj f' f) (hu : u ∈ boxBoundary lo hi) :
    perimeterPos (2 • lo) (2 • hi) (f' + f + 1) ≠ 2 * perimeterPos lo hi u := by
  rw [← perimeterPos_two_smul]
  intro he
  have hfu := perimeterPos_injOn _ _ (add_add_one_mem_boxBoundary hf' hf h)
    (two_nsmul_mem_boxBoundary hu) he
  have e0 := congrFun hfu 0
  have e1 := congrFun hfu 1
  rw [zdGraph_two_adj_iff] at h
  simp only [Pi.add_apply, Pi.one_apply, two_nsmul] at e0 e1
  omega

/-- **A doubled piece of a dual path.** Let `f` be a face outside the box, `f'` the face inside the
box across its boundary edge, joined to it by a dual edge of the box, and `Γ` a walk of faces from
`f'` along dual edges of the box, inside the box up to its last face `c`. In the doubled lattice
there is a walk from the midpoint `f' + f + (1, 1)` of the boundary edge of `f` to the midpoint
of the last dual edge of `Γ`, inside the doubled box, through doubled faces and midpoints of edges
not in `η`. -/
theorem exists_walk_add_add_one {f f' c : LatticeSite 2}
    (hff' : s(f', f) ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi})
    (hadj : (zdGraph 2).Adj f' f) (Γ : (zdGraph 2).Walk f' c)
    (hΓD : ∀ e ∈ Γ.edges, e ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi})
    (hΓ : ¬Γ.Nil) (hΓT : ∀ w ∈ Γ.support.dropLast, w ∈ Icc lo (hi - 1)) :
    ∃ Q : (zdGraph 2).Walk (f' + f + 1) (Γ.penultimate + c + 1), ∀ z ∈ Q.support,
      z ∈ Icc (2 • lo) (2 • hi) ∧
        ((∃ w, z = 2 • w + 1) ∨ ∃ a b, (zdGraph 2).Adj a b ∧ s(a, b) ∉ η ∧ z = a + b) := by
  -- midpoints of dual edges of the box
  have hmid : ∀ {h h' : LatticeSite 2}, s(h, h') ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} →
      h + h' + 1 ∈ Icc (2 • lo) (2 • hi) ∧ ((∃ w, h + h' + 1 = 2 • w + 1) ∨
        ∃ a b, (zdGraph 2).Adj a b ∧ s(a, b) ∉ η ∧ h + h' + 1 = a + b) := by
    intro h h' hh
    obtain ⟨a, b, hab, ha, hb, hη, he⟩ := exists_adj_add_eq_of_mem hh
    refine ⟨?_, Or.inr ⟨a, b, hab, hη, he⟩⟩
    rw [he, mem_Icc_two_nsmul_iff]
    rw [mem_Icc_two_iff] at ha hb
    simp only [Pi.add_apply]
    omega
  obtain ⟨Q, hQ⟩ := exists_walk_double_dropLast 1 Γ hΓ
  have hstep : (zdGraph 2).Adj (f' + f + 1) (2 • f' + 1) := by
    rw [zdGraph_two_adj_iff] at hadj ⊢
    simp only [Pi.add_apply, Pi.one_apply, two_nsmul]
    omega
  refine ⟨.cons hstep Q, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact hmid hff'
  rw [hQ] at hz
  rcases hz with ⟨w, hw, rfl⟩ | ⟨δ, hδ, rfl⟩
  · have hwT := hΓT w hw
    rw [mem_Icc_two_iff] at hwT
    simp only [Pi.sub_apply, Pi.one_apply] at hwT
    refine ⟨?_, Or.inl ⟨w, rfl⟩⟩
    rw [mem_Icc_two_nsmul_iff]
    simp only [Pi.add_apply, Pi.one_apply, two_nsmul]
    omega
  · exact hmid (hΓD _ (List.mem_map_of_mem hδ))

/-! ### An open path and a dual path between outer faces -/

/-- **Same side, one direction.** In a box of positive width and height, let `P` be a walk inside
the box along edges of `η` between boundary points `u` and `v`. Let `f` and `g` be faces outside
the box with neighbours `f'` and `g'` inside it, and suppose `f` and `g` are dual-joined in the
box. If the midpoint of the boundary edge of `f` lies strictly between `u` and `v`
counterclockwise (positions on the doubled box), so does the midpoint of the boundary edge of
`g`. -/
theorem sbtw_perimeterPos_of_mem_localConn (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    {u v : LatticeSite 2}
    (P : (zdGraph 2).Walk u v) (hPη : ∀ e ∈ P.edges, e ∈ η)
    (hP : ∀ w ∈ P.support, w ∈ Icc lo hi) (hu : u ∈ boxBoundary lo hi)
    (hv : v ∈ boxBoundary lo hi) {f f' g g' : LatticeSite 2} (hf : f ∉ Icc lo (hi - 1))
    (hf' : f' ∈ Icc lo (hi - 1)) (hff' : (zdGraph 2).Adj f' f) (hg : g ∉ Icc lo (hi - 1))
    (hg' : g' ∈ Icc lo (hi - 1)) (hgg' : (zdGraph 2).Adj g' g)
    (hfg : dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) f g)
    (h : sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (f' + f + 1))
      (2 * perimeterPos lo hi v)) :
    sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (g' + g + 1))
      (2 * perimeterPos lo hi v) := by
  obtain ⟨P₂, hP₂⟩ := exists_walk_two_nsmul P hPη hP
  -- one piece of the dual path, from an outer face to the next one
  have step : ∀ {f f' c : LatticeSite 2} (Γ : (zdGraph 2).Walk f' c), f ∉ Icc lo (hi - 1) →
      f' ∈ Icc lo (hi - 1) → (zdGraph 2).Adj f' f → s(f', f) ∈ dualConfig η ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} →
      (∀ e ∈ Γ.edges, e ∈ dualConfig η ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi}) → ¬Γ.Nil →
      (∀ w ∈ Γ.support.dropLast, w ∈ Icc lo (hi - 1)) → c ∉ Icc lo (hi - 1) →
      sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (f' + f + 1))
        (2 * perimeterPos lo hi v) →
      sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (Γ.penultimate + c + 1))
        (2 * perimeterPos lo hi v) := by
    intro f f' c Γ hf hf' hff' hD hΓD hΓ hΓT hc hM
    have hc' : Γ.penultimate ∈ Icc lo (hi - 1) :=
      hΓT _ (SimpleGraph.Walk.penultimate_mem_dropLast_support hΓ)
    have hcc' := Γ.adj_penultimate hΓ
    obtain ⟨Q, hQ⟩ := exists_walk_add_add_one hD hff' Γ hΓD hΓ hΓT
    by_contra hne
    have n₁ := perimeterPos_add_add_one_ne hc' hc hcc' hu
    have n₂ := perimeterPos_add_add_one_ne hc' hc hcc' hv
    have hw' : sbtw (perimeterPos (2 • lo) (2 • hi) (2 • u))
        (perimeterPos (2 • lo) (2 • hi) (2 • v))
        (perimeterPos (2 • lo) (2 • hi) (Γ.penultimate + c + 1)) := by
      rw [perimeterPos_two_smul, perimeterPos_two_smul]
      rw [Int.sbtw_iff] at hM hne ⊢
      omega
    obtain ⟨z, hz, hz'⟩ := exists_mem_support_of_sbtw P₂ Q (fun z hz => (hP₂ z hz).1)
      (fun z hz => (hQ z hz).1) (two_nsmul_mem_boxBoundary hu) (two_nsmul_mem_boxBoundary hv)
      (add_add_one_mem_boxBoundary hf' hf hff') (add_add_one_mem_boxBoundary hc' hc hcc')
      (by rwa [perimeterPos_two_smul, perimeterPos_two_smul]) hw'
    exact ne_of_two_nsmul_or_mem_of_two_nsmul_add_one_or_notMem (hP₂ z hz).2 (hQ z hz').2 rfl
  -- induction on the length of the dual path
  have key : ∀ n : ℕ, ∀ {f f' : LatticeSite 2} (Γ : (zdGraph 2).Walk f g), Γ.length ≤ n →
      (∀ e ∈ Γ.edges, e ∈ dualConfig η ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi}) →
      f ∉ Icc lo (hi - 1) → f' ∈ Icc lo (hi - 1) → (zdGraph 2).Adj f' f →
      sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (f' + f + 1))
        (2 * perimeterPos lo hi v) →
      sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (g' + g + 1))
        (2 * perimeterPos lo hi v) := by
    intro n
    induction n with
    | zero =>
      intro f f' Γ hl hΓD hf hf' hff' hM
      cases Γ with
      | nil => rwa [eq_of_adj_of_adj_of_notMem_Icc hg hg' hf' hgg' hff']
      | cons => simp at hl
    | succ n ih =>
      intro f f' Γ hl hΓD hf hf' hff' hM
      cases Γ with
      | nil => rwa [eq_of_adj_of_adj_of_notMem_Icc hg hg' hf' hgg' hff']
      | @cons _ s _ hfs Γ' =>
        have hD : s(s, f) ∈ dualConfig η ∩
            dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} := by
          rw [Sym2.eq_swap]
          exact hΓD _ (by simp)
        have hs : s ∈ Icc lo (hi - 1) := mem_Icc_of_mem_dualConfig_inter h₀ h₁ hD hf
        obtain rfl := eq_of_adj_of_adj_of_notMem_Icc hf hs hf' hfs.symm hff'
        obtain ⟨c, Γ₁, Γ₂, rfl, hc, hΓ₁⟩ :=
          SimpleGraph.Walk.exists_append_eq_of_notMem (T := Icc lo (hi - 1)) Γ' hg
        have hn : ¬Γ₁.Nil := fun hn => hc (hn.eq ▸ hs)
        have hΓD' : ∀ e ∈ Γ₁.edges ++ Γ₂.edges, e ∈ dualConfig η ∩
            dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} := fun e he =>
          hΓD e (by
            rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append]
            exact List.mem_cons_of_mem _ he)
        have hlen := SimpleGraph.Walk.not_nil_iff_lt_length.1 hn
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append] at hl
        refine ih Γ₂ (by omega) (fun e he => hΓD' e (List.mem_append_right _ he)) hc
          (hΓ₁ _ (SimpleGraph.Walk.penultimate_mem_dropLast_support hn))
          (Γ₁.adj_penultimate hn) ?_
        exact step Γ₁ hf hs hfs.symm hD (fun e he => hΓD' e (List.mem_append_left _ he)) hn
          hΓ₁ hc hM
  obtain ⟨Γ, -⟩ := mem_localConn_iff_exists_walk.1 hfg
  have hΓD : ∀ e ∈ Γ.edges, e ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} := fun e he => by
    have he' := Γ.edges_subset_edgeSet he
    rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet] at he'
    exact he'.1
  refine key _ (Γ.transfer (zdGraph 2) fun e he => dualConfig_subset_edgeSet η (hΓD e he).1)
    le_rfl (fun e he => ?_) hf hf' hff' h
  rw [SimpleGraph.Walk.edges_transfer] at he
  exact hΓD e he

/-- **Same side.** In a box of positive width and height, let `P` be a walk inside the box along
edges of `η` between boundary points `u` and `v`, and let `f` and `g` be faces outside the box,
dual-joined in the box, with neighbours `f'` and `g'` inside it. Then the midpoints of the boundary
edges of `f` and `g` lie on the same side of `u` and `v`: one lies strictly between `u` and `v`
counterclockwise (positions on the doubled box) exactly when the other does. -/
theorem sbtw_perimeterPos_iff_of_mem_localConn (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    {u v : LatticeSite 2}
    (P : (zdGraph 2).Walk u v) (hPη : ∀ e ∈ P.edges, e ∈ η)
    (hP : ∀ w ∈ P.support, w ∈ Icc lo hi) (hu : u ∈ boxBoundary lo hi)
    (hv : v ∈ boxBoundary lo hi) {f f' g g' : LatticeSite 2} (hf : f ∉ Icc lo (hi - 1))
    (hf' : f' ∈ Icc lo (hi - 1)) (hff' : (zdGraph 2).Adj f' f) (hg : g ∉ Icc lo (hi - 1))
    (hg' : g' ∈ Icc lo (hi - 1)) (hgg' : (zdGraph 2).Adj g' g)
    (hfg : dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) f g) :
    sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (f' + f + 1))
        (2 * perimeterPos lo hi v) ↔
      sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (g' + g + 1))
        (2 * perimeterPos lo hi v) :=
  ⟨sbtw_perimeterPos_of_mem_localConn h₀ h₁ P hPη hP hu hv hf hf' hff' hg hg' hgg' hfg,
    sbtw_perimeterPos_of_mem_localConn h₀ h₁ P hPη hP hu hv hg hg' hgg' hf hf' hff'
      (by rwa [localConn_comm])⟩

/-! ### Faces around a vertex -/

/-- **Faces around a vertex.** If no edge of `η` touches a vertex `x` in the interior of the box,
the four faces at `x` (the faces of `Icc (x - 1) x`) are dual-joined in the box, by the duals of
the four edges at `x`. -/
theorem dualConfig_inter_mem_localConn_of_forall_notMem {x : LatticeSite 2}
    (hx : x ∈ Icc (lo + 1) (hi - 1)) (hη : ∀ e ∈ η, x ∉ e) {f g : LatticeSite 2}
    (hf : f ∈ Icc (x - 1) x) (hg : g ∈ Icc (x - 1) x) :
    dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) f g := by
  have hx' := hx
  rw [mem_Icc_two_iff] at hx'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at hx'
  have hxR : x ∈ Icc lo hi := by
    rw [mem_Icc_two_iff]
    omega
  -- a face at `x` is a face of the edge from `x` along its horizontal side
  have side : ∀ h ∈ Icc (x - 1) x, ∃ w, s(x, w) ∈ (zdGraph 2).edgeSet ∧ w ∈ Icc lo hi ∧
      h ∈ dualEdge s(x, w) := by
    intro h hh
    rw [mem_Icc_two_iff] at hh
    simp only [Pi.sub_apply, Pi.one_apply] at hh
    have hadj : (zdGraph 2).Adj x ![2 * h 0 + 1 - x 0, x 1] := by
      rw [zdGraph_two_adj_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
      omega
    refine ⟨![2 * h 0 + 1 - x 0, x 1], hadj, mem_Icc_of_adj_of_mem_Icc_sub_one hadj hx,
      mem_dualEdge_of_adj_of_mem_Icc hadj ?_ ?_⟩
    · rw [mem_Icc_two_iff]
      simp only [Pi.add_apply, Pi.one_apply]
      omega
    · rw [mem_Icc_two_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.one_apply]
      omega
  obtain ⟨v₁, he₁, hv₁, hf₁⟩ := side f hf
  obtain ⟨v₂, he₂, hv₂, hg₂⟩ := side g hg
  exact mem_localConn_of_forall_notMem_of_mem_dualEdge (by omega) (by omega) hxR
    (fun e he => hη e he.1) he₁ hv₁ hf₁ he₂ hv₂ hg₂

end Box

/-! ### Arms -/

section Arms

variable {lo hi : LatticeSite 2} {z : LatticeSite 2} {r : ℕ} {a b : LatticeSite 2}
  {γ : (zdGraph 2).Walk a b}

/-- A dual arm of `ω` is a dual arm of every configuration `η ⊆ ω`: closing edges opens dual
edges. -/
theorem IsDualArm.of_subset {ω η : Config (LatticeSite 2)} (h : IsDualArm ω z r lo hi γ)
    (hη : η ⊆ ω) : IsDualArm η z r lo hi γ :=
  ⟨h.isCrossing, fun e he => dualConfig_anti hη (h.mem_of_mem_edges e he)⟩

/-- An open arm of `ω` avoiding the point `x` is an open arm of `ω` with the edges at `x`
closed. -/
theorem IsOpenArm.sdiff_setOf_mem {ω : Config (LatticeSite 2)} (h : IsOpenArm ω z r lo hi γ)
    {x : LatticeSite 2} (hx : x ∉ γ.support) : IsOpenArm (ω \ {e | x ∈ e}) z r lo hi γ :=
  ⟨h.isCrossing, fun e he =>
    ⟨h.mem_of_mem_edges e he, fun hxe => hx (mem_support_of_mem_edge γ he hxe)⟩⟩

/-- **Dual arms are dual paths in the box.** Every face of a dual arm with at least one step is
dual-joined in the box to its first face. -/
theorem IsDualArm.mem_localConn {ω : Config (LatticeSite 2)} (h : IsDualArm ω z r lo hi γ)
    (hγ : ¬γ.Nil) {f : LatticeSite 2} (hf : f ∈ γ.support) :
    dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) a f := by
  refine mem_localConn_iff_exists_walk.2
    ⟨(γ.takeUntil f hf).transfer _ fun e he => ?_, fun w hw => ?_⟩
  · have he' := γ.edges_takeUntil_subset_edges hf he
    obtain ⟨e', he'E, -, hee', he'R, -⟩ := h.exists_mem_edgeSet_of_mem_edges he'
    rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨h.mem_of_mem_edges e he', e', ⟨he'E, he'R⟩, hee'⟩,
      SimpleGraph.not_isDiag_of_mem_edgeSet _ (γ.edges_subset_edgeSet he')⟩
  · rw [SimpleGraph.Walk.support_transfer] at hw
    exact h.mem_Icc hγ (γ.support_takeUntil_subset_support hf hw)

/-- **The landing positions of a dual arm and of an open arm differ**: the first is odd, the
second even. -/
theorem landingPos_false_ne_landingPos_true {ω ω' : Config (LatticeSite 2)} {z' : LatticeSite 2}
    {r' : ℕ} {a' b' : LatticeSite 2} {γ' : (zdGraph 2).Walk a' b'}
    (h : IsDualArm ω z r lo hi γ) (hγ : ¬γ.Nil) (h' : IsOpenArm ω' z' r' lo hi γ')
    (hγ' : ¬γ'.Nil) : landingPos lo hi false γ ≠ landingPos lo hi true γ' := by
  rw [landingPos_false, landingPos_true]
  exact perimeterPos_add_add_one_ne (h.isCrossing.penultimate_mem hγ) h.isCrossing.end_notMem
    (γ.adj_penultimate hγ) (h'.end_mem_boxBoundary hγ')

/-- **Two open arms from a point with different landing points** force the point into the
interior of the box: an open arm from a point outside the interior has no step. -/
theorem IsOpenArm.mem_Icc_of_landingPos_ne {η : Config (LatticeSite 2)} {a' b' : LatticeSite 2}
    {γ' : (zdGraph 2).Walk a' b'} (h : IsOpenArm η z 0 lo hi γ) (h' : IsOpenArm η z 0 lo hi γ')
    (hne : landingPos lo hi true γ ≠ landingPos lo hi true γ') : z ∈ Icc (lo + 1) (hi - 1) := by
  by_contra hz
  have key : ∀ {c d : LatticeSite 2} {δ : (zdGraph 2).Walk c d}, IsOpenArm η z 0 lo hi δ →
      d = z := by
    intro c d δ hδ
    have hc : c = z := by simpa using hδ.isCrossing.start_mem
    exact (hδ.isCrossing.eq_end_of_notMem δ.start_mem_support (hc ▸ hz)).symm.trans hc
  exact hne (by rw [landingPos_true, landingPos_true, key h, key h'])

/-- **Two dual arms with dual-joined first faces land on the same side of an open path.** In a
box of positive width and height, let `P` be a walk inside the box along edges of `η` between
boundary points `u` and `v`, and let `δ₁`, `δ₂` be dual arms of `η` (from any boxes) with at least
one step whose first faces are dual-joined in the box. Then the landing position of `δ₁` lies
strictly between `u` and `v` counterclockwise exactly when the landing position of `δ₂` does. -/
theorem sbtw_landingPos_iff_of_mem_localConn {η : Config (LatticeSite 2)} (h₀ : lo 0 < hi 0)
    (h₁ : lo 1 < hi 1) {u v : LatticeSite 2} (P : (zdGraph 2).Walk u v)
    (hPη : ∀ e ∈ P.edges, e ∈ η) (hP : ∀ w ∈ P.support, w ∈ Icc lo hi)
    (hu : u ∈ boxBoundary lo hi) (hv : v ∈ boxBoundary lo hi) {z₁ z₂ : LatticeSite 2}
    {r₁ r₂ : ℕ} {a₁ b₁ a₂ b₂ : LatticeSite 2} {δ₁ : (zdGraph 2).Walk a₁ b₁}
    {δ₂ : (zdGraph 2).Walk a₂ b₂} (hδ₁ : IsDualArm η z₁ r₁ lo hi δ₁) (hn₁ : ¬δ₁.Nil)
    (hδ₂ : IsDualArm η z₂ r₂ lo hi δ₂) (hn₂ : ¬δ₂.Nil)
    (h : dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) a₁ a₂) :
    sbtw (2 * perimeterPos lo hi u) (landingPos lo hi false δ₁) (2 * perimeterPos lo hi v) ↔
      sbtw (2 * perimeterPos lo hi u) (landingPos lo hi false δ₂)
        (2 * perimeterPos lo hi v) := by
  have hb : dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) b₁ b₂ := by
    have h₁' := hδ₁.mem_localConn hn₁ δ₁.end_mem_support
    rw [localConn_comm] at h₁'
    exact localConn_trans h₁' (localConn_trans h (hδ₂.mem_localConn hn₂ δ₂.end_mem_support))
  rw [landingPos_false, landingPos_false]
  exact sbtw_perimeterPos_iff_of_mem_localConn h₀ h₁ P hPη hP hu hv hδ₁.isCrossing.end_notMem
    (hδ₁.isCrossing.penultimate_mem hn₁) (δ₁.adj_penultimate hn₁) hδ₂.isCrossing.end_notMem
    (hδ₂.isCrossing.penultimate_mem hn₂) (δ₂.adj_penultimate hn₂) hb

/-- **Two dual arms with dual-joined first faces land on the same side of two open arms from one
point.** Let `γ₁`, `γ₂` be open arms of `η` from a point `z` of the interior of the box, and `δ₁`,
`δ₂` dual arms of `η` (from any boxes) with at least one step whose first faces are dual-joined
in the box. Then the landing position of `δ₁` lies strictly between those of `γ₁` and `γ₂`
counterclockwise exactly when the landing position of `δ₂` does. -/
theorem sbtw_landingPos_iff_of_isOpenArm {η : Config (LatticeSite 2)}
    (hz : z ∈ Icc (lo + 1) (hi - 1)) {a' b' : LatticeSite 2} {γ' : (zdGraph 2).Walk a' b'}
    (hγ : IsOpenArm η z 0 lo hi γ) (hγ' : IsOpenArm η z 0 lo hi γ') {z₁ z₂ : LatticeSite 2}
    {r₁ r₂ : ℕ} {a₁ b₁ a₂ b₂ : LatticeSite 2} {δ₁ : (zdGraph 2).Walk a₁ b₁}
    {δ₂ : (zdGraph 2).Walk a₂ b₂} (hδ₁ : IsDualArm η z₁ r₁ lo hi δ₁) (hn₁ : ¬δ₁.Nil)
    (hδ₂ : IsDualArm η z₂ r₂ lo hi δ₂) (hn₂ : ¬δ₂.Nil)
    (h : dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) a₁ a₂) :
    sbtw (landingPos lo hi true γ) (landingPos lo hi false δ₁) (landingPos lo hi true γ') ↔
      sbtw (landingPos lo hi true γ) (landingPos lo hi false δ₂) (landingPos lo hi true γ') := by
  have hz' := hz
  rw [mem_Icc_two_iff] at hz'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at hz'
  have hB : Icc (z - ((0 : ℕ) : LatticeSite 2)) (z + ((0 : ℕ) : LatticeSite 2)) ⊆
      Icc (lo + 1) (hi - 1) := by
    simpa using hz
  have ha : a = z := by simpa using hγ.isCrossing.start_mem
  have ha' : a' = z := by simpa using hγ'.isCrossing.start_mem
  have hn := hγ.not_nil hB
  have hn' := hγ'.not_nil hB
  -- the open path through `z`
  let P := γ.reverse.append (γ'.copy (ha'.trans ha.symm) rfl)
  have hPη : ∀ e ∈ P.edges, e ∈ η := by
    intro e he
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      SimpleGraph.Walk.edges_copy, List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hγ.mem_of_mem_edges e he
    · exact hγ'.mem_of_mem_edges e he
  have hP : ∀ w ∈ P.support, w ∈ Icc lo hi := by
    intro w hw
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      SimpleGraph.Walk.support_copy, List.mem_reverse] at hw
    rcases hw with hw | hw
    · exact hγ.mem_Icc hn hw
    · exact hγ'.mem_Icc hn' hw
  rw [landingPos_true, landingPos_true]
  exact sbtw_landingPos_iff_of_mem_localConn (by omega) (by omega) P hPη hP
    (hγ.end_mem_boxBoundary hn) (hγ'.end_mem_boxBoundary hn') hδ₁ hn₁ hδ₂ hn₂ h

end Arms

end PercLib.Models.Planar
