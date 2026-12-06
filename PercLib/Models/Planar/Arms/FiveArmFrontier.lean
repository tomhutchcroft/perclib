/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-05. No upstream proof is copied.
Mathematical reference: H. Kesten, V. Sidoravicius, Y. Zhang, Almost all words are seen in
critical site percolation on the triangular lattice, Electron. J. Probab. 3 (1998); P. Nolin,
Near-critical percolation in two dimensions, Electron. J. Probab. 13 (2008), paper no. 55,
Theorem 24 (the five-arm exponent).
-/
module

public import PercLib.Models.Planar.Arms.FiveArmTopology
public import PercLib.Models.Planar.Arms.SeparationProtection

/-!
# The frontier of an explored dual cluster and the open arm beyond it

Tools for the deterministic half of the lower bound on the five-arm probability, in a box
`R = Icc lo hi` of `ℤ²` of positive width and height. The explored object is the dual cluster `C`
of the wired left column of the dual box `[lo₀ - 1, hi₀] × [lo₁, hi₁ - 1]`, as in
`Separation.lean`, for a configuration `ζ`. Faces are dual vertices, the face `f` standing for the
unit square with lower-left corner `f`. A *dual path of `η` in the box* is a walk of faces of
`Icc (lo - 1) hi` along dual edges open in `dualConfig η` that cross edges of `R`, as in quad
duality. A *frontier* is a path `τ` of `R` from its bottom side to its top side, along edges open
in `ζ`, such as the path through edges separating `C` from the other faces of the dual box given
by `exists_crossing_choice_clean`.

* **Separation.** Every face of `C` is joined to the left column by a dual path of `ζ` through
  faces of `C`, and a frontier separates the left column from the right column. Hence an edge
  between a face of `C` and a face joined to the right column by a dual path crossing no edge of
  the frontier is an edge of the frontier.
* **Seed walks.** A seed walk is a walk of faces ending at a face `(hi₀, y)` of the right column,
  through faces inside the box and outside `C`, along edges closed in `ζ`. If, once the edges with a
  face in `C` are closed, the dual configuration crosses a horizontal strip of the dual box from
  left to right, a face at some vertex of the frontier starts a seed walk: follow the crossing back
  from the right column to its last face in `C`; the edge crossed there is on the frontier.
* **The open arm beyond the frontier.** Split the frontier as `τ₁ ++ τ₂` at a vertex `x` such that
  a face at `x` starts a seed walk to `(hi₀, y)` and no face at a later vertex does. Open the edges
  of `τ₁` and the right-side edge above `(hi₀, y + 1)`, close the edges at the vertices of `τ₂`
  after `x`, the edges closed in `ζ` and the edges with a face in `C`, and apply quad duality with
  the arcs `A` (from the lower left corner to `(hi₀, y)`), `C = {(hi₀, y + 1)}`, `B` (up to the top
  end `tₙ` of the frontier, excluded) and `D` (from `tₙ` on). A dual path from the dual arc of `C`
  starts at the seed, since the other face there has only the opened edge in the box. If it meets
  a face at a vertex of `τ₂` after `x`, its part up to the first such face never enters `C` (by
  separation) and reversed is a seed walk, against the choice of `x`; otherwise it crosses no edge
  of the frontier and joins the two sides of `τ`, against mixed interlacing. So an open path joins
  `A` to `B`. Its last part from `τ₁ ∪ A ∪ D` to `B ∪ C` starts at `x`: from another vertex of `τ₁`
  or a point of `A`, the seed walk and the ring of faces around `τ₂` would join the seed to the face
  above the top edge right of `tₙ`, on the other side of an open path avoiding `τ₂`; from a point of
  `D` it would have to cross the frontier.
* **Five arms in order.** Five arms of colours open, dual, open, open, dual, suitably disjoint,
  with landing positions in cyclic order, form the five-arm event.

## Main results

* `exists_dualConfig_inter_mem_localConn_left`, `dualConfig_inter_notMem_localConn_left_right`,
  `mem_edges_of_mem_cluster_of_localConn`: separation by the frontier.
* `exists_walk_of_mem_crossing`: a seed walk from the frontier.
* `not_exists_dualConfig_inter_mem_localConn_of_forall_walk`, `false_of_walk_of_walk`,
  `exists_walk_of_forall_walk`: the open arm beyond the frontier.
* `sbtw_landingPos_iff_of_walk_of_walk`: a dual arm and an outer face joined through the ring of
  faces around a walk land on the same side of an open path avoiding the walk.
* `exists_isDualArm_of_mem_cluster`, `exists_isDualArm_of_walk_of_mem_Icc`: dual arms from a point.
* `mem_multiArmEventTo_five_of_isArm`: five arms in cyclic order give the five-arm event.
* `mem_Icc_of_isPath_of_mem_support`: the faces of a dual path of the box other than its ends are
  inside the box.
-/

@[expose] public section

open Set PercLib.Percolation.Bond PercLib.Models.Site

namespace PercLib.Models.Planar

section Generic

variable {lo hi : LatticeSite 2}

/-- Membership of an explicit point in a box of `ℤ²`, coordinate by coordinate. -/
theorem vec_mem_Icc_iff {a b : ℤ} : (![a, b] : LatticeSite 2) ∈ Icc lo hi ↔
    lo 0 ≤ a ∧ a ≤ hi 0 ∧ lo 1 ≤ b ∧ b ≤ hi 1 := by
  rw [mem_Icc_two_iff]
  rfl

/-- Membership of a point in an explicit box of `ℤ²`, coordinate by coordinate. -/
theorem mem_Icc_vec_iff {v : LatticeSite 2} {a b c d : ℤ} :
    v ∈ Icc (![a, b] : LatticeSite 2) ![c, d] ↔ a ≤ v 0 ∧ v 0 ≤ c ∧ b ≤ v 1 ∧ v 1 ≤ d := by
  rw [mem_Icc_two_iff]
  rfl

/-- Membership of an explicit point in the boundary of a box of `ℤ²`. -/
theorem vec_mem_boxBoundary_iff {a b : ℤ} : (![a, b] : LatticeSite 2) ∈ boxBoundary lo hi ↔
    (lo 0 ≤ a ∧ a ≤ hi 0 ∧ lo 1 ≤ b ∧ b ≤ hi 1) ∧
      (a = lo 0 ∨ a = hi 0 ∨ b = lo 1 ∨ b = hi 1) := by
  rw [mem_boxBoundary_two_iff]
  rfl

/-- **Interior faces of a dual path of the box are inside.** In a box of positive width and
height, every face of a path of faces along dual edges of the box, other than its two ends, lies
inside the box: a face outside the box has at most one neighbour across an edge of the box. -/
theorem mem_Icc_of_isPath_of_mem_support (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    {η : Config (LatticeSite 2)} : ∀ {f g : LatticeSite 2} (p : (zdGraph 2).Walk f g),
      p.IsPath → (∀ e ∈ p.edges, e ∈ dualConfig η ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi}) →
      ∀ h ∈ p.support, h ≠ f → h ≠ g → h ∈ Icc lo (hi - 1) := by
  intro f g p
  induction p with
  | nil =>
    intro _ _ h hh hf _
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hh
    exact absurd hh hf
  | @cons f f₁ g hadj p ih =>
    intro hpath hedges h hh hf hg
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hh
    rcases hh with rfl | hh
    · exact absurd rfl hf
    have hp := hpath.of_cons
    have hfp : f ∉ p.support := ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hpath).2
    have hedges' : ∀ e ∈ p.edges, e ∈ dualConfig η ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} :=
      fun e he => hedges e (by simp [he])
    by_cases hh₁ : h = f₁
    · subst hh₁
      by_contra hout
      have hpn : ¬p.Nil := fun hn => hg hn.eq
      have e₁ : s(f, h) ∈ dualConfig η ∩
          dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} :=
        hedges _ (by simp)
      have e₂ : s(p.snd, h) ∈ dualConfig η ∩
          dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} := by
        rw [Sym2.eq_swap]
        exact hedges' _ (SimpleGraph.Walk.mk_start_snd_mem_edges hpn)
      have hfI := mem_Icc_of_mem_dualConfig_inter h₀ h₁ e₁ hout
      have hsI := mem_Icc_of_mem_dualConfig_inter h₀ h₁ e₂ hout
      have := eq_of_adj_of_adj_of_notMem_Icc hout hfI hsI hadj (p.adj_snd hpn).symm
      exact hfp (this ▸ p.snd_mem_support_of_mem_edges
        (SimpleGraph.Walk.mk_start_snd_mem_edges hpn))
    · exact ih hp hedges' h hh hh₁ hg

/-- A face inside the box is a face of an edge of the box at each of its corners. -/
theorem exists_mem_dualEdge_of_mem_Icc_sub_one {h x : LatticeSite 2} (hh : h ∈ Icc lo (hi - 1))
    (hx : x ∈ Icc h (h + 1)) :
    ∃ x', s(x, x') ∈ (zdGraph 2).edgeSet ∧ x' ∈ Icc lo hi ∧ h ∈ dualEdge s(x, x') := by
  have hx' := hx
  rw [mem_Icc_two_iff] at hx'
  simp only [Pi.add_apply, Pi.one_apply] at hx'
  have hadj : (zdGraph 2).Adj x ![2 * h 0 + 1 - x 0, x 1] := by
    rw [zdGraph_two_adj_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
    omega
  have hmem : (![2 * h 0 + 1 - x 0, x 1] : LatticeSite 2) ∈ Icc h (h + 1) := by
    rw [mem_Icc_two_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.one_apply]
    omega
  exact ⟨_, hadj, mem_Icc_of_mem_Icc_sub_one hh hmem, mem_dualEdge_of_adj_of_mem_Icc hadj hx hmem⟩

/-- **The corners of an outer face.** A face outside the box that is a face of an edge of the
box has no corner in the box other than the two ends of that edge. -/
theorem mem_of_mem_dualEdge_of_notMem_Icc {e : Sym2 (LatticeSite 2)}
    (he : e ∈ (zdGraph 2).edgeSet) (heR : ∀ v ∈ e, v ∈ Icc lo hi) {g v : LatticeSite 2}
    (hg : g ∈ dualEdge e) (hgo : g ∉ Icc lo (hi - 1)) (hv : v ∈ Icc lo hi)
    (hvg : v ∈ Icc g (g + 1)) : v ∈ e := by
  rw [mem_Icc_two_iff] at hv hvg hgo
  simp only [Pi.add_apply, Pi.one_apply, Pi.sub_apply] at hvg hgo
  obtain ⟨x, y, rfl | rfl⟩ := (mem_edgeSet_zdGraph_two_iff e).1 he
  · have h₁ := heR ![x, y] (Sym2.mem_mk_left _ _)
    have h₂ := heR ![x + 1, y] (Sym2.mem_mk_right _ _)
    rw [mem_Icc_two_iff] at h₁ h₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
    rw [dualEdge_horizontal, Sym2.mem_iff, eq_vec_two_iff, eq_vec_two_iff] at hg
    rw [Sym2.mem_iff, eq_vec_two_iff, eq_vec_two_iff]
    omega
  · have h₁ := heR ![x, y] (Sym2.mem_mk_left _ _)
    have h₂ := heR ![x, y + 1] (Sym2.mem_mk_right _ _)
    rw [mem_Icc_two_iff] at h₁ h₂
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
    rw [dualEdge_vertical, Sym2.mem_iff, eq_vec_two_iff, eq_vec_two_iff] at hg
    rw [Sym2.mem_iff, eq_vec_two_iff, eq_vec_two_iff]
    omega

/-- A walk of faces along dual edges of the box, open in `dualConfig η`, inside a set `S` gives a
dual connection inside `S`. -/
theorem dualConfig_inter_image_mem_localConn_of_forall_mem_edges {η : Config (LatticeSite 2)}
    {S : Set (LatticeSite 2)} {a b : LatticeSite 2} (p : (zdGraph 2).Walk a b)
    (hp : ∀ v ∈ p.support, v ∈ S) (hpe : ∀ e ∈ p.edges, e ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi}) :
    dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn S a b := by
  have h := mem_localConn_of_walk p hp hpe
  rwa [inter_eq_left.2 (inter_subset_left.trans (dualConfig_subset_edgeSet η))] at h

/-- A dual connection along dual edges of the box is a walk of faces along such dual edges. -/
theorem exists_walk_of_dualConfig_inter_image_mem_localConn {η : Config (LatticeSite 2)}
    {S : Set (LatticeSite 2)} {a b : LatticeSite 2}
    (h : dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn S a b) :
    ∃ p : (zdGraph 2).Walk a b, (∀ v ∈ p.support, v ∈ S) ∧ ∀ e ∈ p.edges, e ∈ dualConfig η ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} := by
  refine exists_walk_of_mem_localConn ?_
  rwa [inter_eq_left.2 (inter_subset_left.trans (dualConfig_subset_edgeSet η))]

/-- **Same side, through a ring.** In a box of positive width and height, let `P` be a walk inside
the box along edges of `η` between boundary points `u` and `v`, and `σ` a walk in the box no
vertex of which is touched by an edge of `η`. Let `δ` be a dual arm of `η` with at least one step
whose first face is a face of an edge of the box at a vertex of `σ`, and `F` a face outside the
box, with neighbour `F'` inside it, that is a face of an edge of the box at a vertex of `σ`. Then
`δ` lands strictly between `u` and `v` counterclockwise exactly when the boundary edge between
`F'` and `F` does: the ring of faces around `σ` joins the first face of `δ` to `F`. The theorem
has more than ten hypotheses because it describes an open walk, a ring and a dual arm, for which
the library has no bundled notion. -/
theorem sbtw_landingPos_iff_of_walk_of_walk (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    {η : Config (LatticeSite 2)} {u v : LatticeSite 2} (P : (zdGraph 2).Walk u v)
    (hPη : ∀ e ∈ P.edges, e ∈ η) (hP : ∀ w ∈ P.support, w ∈ Icc lo hi)
    (hu : u ∈ boxBoundary lo hi) (hv : v ∈ boxBoundary lo hi) {a b : LatticeSite 2}
    (σ : (zdGraph 2).Walk a b) (hσ : ∀ w ∈ σ.support, w ∈ Icc lo hi)
    (hση : ∀ w ∈ σ.support, ∀ e ∈ η ∩ (zdGraph 2).edgeSet, w ∉ e) {z : LatticeSite 2} {r : ℕ}
    {c d : LatticeSite 2} {δ : (zdGraph 2).Walk c d} (hδ : IsDualArm η z r lo hi δ)
    (hδn : ¬δ.Nil) {w₁ w₁' w₂ w₂' F F' : LatticeSite 2} (hw₁ : w₁ ∈ σ.support)
    (he₁ : s(w₁, w₁') ∈ (zdGraph 2).edgeSet) (hw₁' : w₁' ∈ Icc lo hi)
    (hc : c ∈ dualEdge s(w₁, w₁')) (hw₂ : w₂ ∈ σ.support)
    (he₂ : s(w₂, w₂') ∈ (zdGraph 2).edgeSet) (hw₂' : w₂' ∈ Icc lo hi)
    (hF : F ∈ dualEdge s(w₂, w₂')) (hFo : F ∉ Icc lo (hi - 1)) (hF' : F' ∈ Icc lo (hi - 1))
    (hFF' : (zdGraph 2).Adj F' F) :
    sbtw (2 * perimeterPos lo hi u) (landingPos lo hi false δ) (2 * perimeterPos lo hi v) ↔
      sbtw (2 * perimeterPos lo hi u) (perimeterPos (2 • lo) (2 • hi) (F' + F + 1))
        (2 * perimeterPos lo hi v) := by
  have hring := mem_localConn_of_walk_of_mem_dualEdge h₀ h₁ σ hσ hση hw₁ hw₂ he₁ hw₁' hc he₂
    hw₂' hF
  have hdc := hδ.mem_localConn hδn δ.end_mem_support
  rw [localConn_comm] at hdc
  rw [landingPos_false]
  exact sbtw_perimeterPos_iff_of_mem_localConn h₀ h₁ P hPη hP hu hv hδ.isCrossing.end_notMem
    (hδ.isCrossing.penultimate_mem hδn) (δ.adj_penultimate hδn) hFo hF' hFF'
    (localConn_trans hdc hring)

/-- An edge of a walk has an end in the support of the walk after its first vertex. -/
theorem exists_mem_tail_support_of_mem_edges {a b : LatticeSite 2} (p : (zdGraph 2).Walk a b)
    {e : Sym2 (LatticeSite 2)} (he : e ∈ p.edges) : ∃ v ∈ e, v ∈ p.support.tail := by
  obtain ⟨x, y, rfl, hxy, hx, hy⟩ := exists_ne_of_mem_edges p he
  rcases (SimpleGraph.Walk.mem_support_iff p).1 hx with rfl | hx'
  · rcases (SimpleGraph.Walk.mem_support_iff p).1 hy with rfl | hy'
    · exact absurd rfl hxy
    · exact ⟨y, Sym2.mem_mk_right _ _, hy'⟩
  · exact ⟨x, Sym2.mem_mk_left _ _, hx'⟩

/-- The end of a path is not in its support without its last entry. -/
theorem end_notMem_dropLast_support_of_isPath {a b : LatticeSite 2} {p : (zdGraph 2).Walk a b}
    (hp : p.IsPath) : b ∉ p.support.dropLast := by
  intro hb
  have h := hp.support_nodup
  rw [← p.dropLast_support_concat] at h
  exact (List.nodup_append.1 h).2.2 b hb b (List.mem_singleton_self b) rfl

/-- The position on the doubled box of a point of its right side above the lower right corner. -/
theorem perimeterPos_two_nsmul_of_right {p : LatticeSite 2} (h0 : p 0 = 2 * hi 0)
    (h1 : 2 * lo 1 < p 1) :
    perimeterPos (2 • lo) (2 • hi) p = 2 * (hi 0 - lo 0) + (p 1 - 2 * lo 1) := by
  unfold perimeterPos
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs <;> omega

/-- The position on the doubled box of a point of its top side left of the upper right corner. -/
theorem perimeterPos_two_nsmul_of_top {p : LatticeSite 2} (h1 : p 1 = 2 * hi 1)
    (h0 : p 0 < 2 * hi 0) (hlt : lo 1 < hi 1) :
    perimeterPos (2 • lo) (2 • hi) p =
      2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1) + (2 * hi 0 - p 0) := by
  unfold perimeterPos
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs <;> omega

/-- The position on the doubled box of a point of its left side strictly between its corners. -/
theorem perimeterPos_two_nsmul_of_left {p : LatticeSite 2} (h0 : p 0 = 2 * lo 0)
    (h1 : 2 * lo 1 < p 1) (h1' : p 1 < 2 * hi 1) (hlt : lo 0 < hi 0) :
    perimeterPos (2 • lo) (2 • hi) p =
      4 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1) + (2 * hi 1 - p 1) := by
  unfold perimeterPos
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs <;> omega

/-- The position on the doubled box of a point of its bottom side. -/
theorem perimeterPos_two_nsmul_of_bottom {p : LatticeSite 2} (h1 : p 1 = 2 * lo 1) :
    perimeterPos (2 • lo) (2 • hi) p = p 0 - 2 * lo 0 := by
  unfold perimeterPos
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs <;> omega

/-- The position of a point of the right side of a box, the lower right corner included. -/
theorem perimeterPos_vec_hi (y : ℤ) :
    perimeterPos lo hi ![hi 0, y] = hi 0 - lo 0 + (y - lo 1) := by
  by_cases hyl : y = lo 1
  · rw [perimeterPos_of_bottom (by simpa using hyl)]
    simp only [Matrix.cons_val_zero]
    omega
  · rw [perimeterPos_of_right (by simp) (by simpa using hyl)]
    rfl

/-- The two parts of a path meet only at their common vertex. -/
theorem notMem_tail_support_of_isPath_append {a b c v : LatticeSite 2}
    {p : (zdGraph 2).Walk a b} {q : (zdGraph 2).Walk b c} (hpq : (p.append q).IsPath)
    (hv : v ∈ p.support) : v ∉ q.support.tail := by
  intro hv'
  have h := hpq.support_nodup
  rw [SimpleGraph.Walk.support_append] at h
  exact (List.nodup_append.1 h).2.2 v hv v hv' rfl

/-- In a path, the part before a vertex `w` other than the end avoids the end. -/
theorem end_notMem_support_takeUntil_of_isPath {a b w : LatticeSite 2}
    {p : (zdGraph 2).Walk a b} (hp : p.IsPath) (hw : w ∈ p.support) (hwb : w ≠ b) :
    b ∉ (p.takeUntil w hw).support := by
  have h : (( p.takeUntil w hw).append (p.dropUntil w hw)).IsPath := by
    rwa [p.take_spec hw]
  exact fun hb => notMem_tail_support_of_isPath_append h hb
    (SimpleGraph.Walk.end_mem_tail_support_of_ne hwb _)

/-- The start of a path is not in its support after the first vertex. -/
theorem start_notMem_tail_support_of_isPath {a b : LatticeSite 2} {p : (zdGraph 2).Walk a b}
    (hp : p.IsPath) : a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons h q =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons]
    exact ((SimpleGraph.Walk.cons_isPath_iff _ _).1 hp).2

/-- Every vertex of a walk with at least one step lies on an edge of the walk. -/
theorem exists_mem_edges_of_mem_support {a b w : LatticeSite 2} {p : (zdGraph 2).Walk a b}
    (hp : ¬p.Nil) (hw : w ∈ p.support) : ∃ e ∈ p.edges, w ∈ e := by
  by_cases hwa : w = a
  · refine ⟨_, SimpleGraph.Walk.mk_start_snd_mem_edges hp, ?_⟩
    rw [hwa]
    exact Sym2.mem_mk_left _ _
  · have hn : ¬(p.takeUntil w hw).Nil := fun hn => hwa hn.eq.symm
    exact ⟨_, p.edges_takeUntil_subset_edges hw (SimpleGraph.Walk.mk_penultimate_end_mem_edges hn),
      Sym2.mem_mk_right _ _⟩

/-- **Five arms in counterclockwise order.** Five arms from `B_r(z)` to the boundary of the box,
coloured open, dual, open, open, dual, with the open arms pairwise disjoint after their first
vertex and the two dual arms disjoint, whose landing positions are in cyclic order, give the
five-arm event with these colours. The theorem has more than ten hypotheses because it takes the
five arms one by one. -/
theorem mem_multiArmEventTo_five_of_isArm {ω : Config (LatticeSite 2)} {z : LatticeSite 2}
    {r : ℕ} {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : LatticeSite 2} {γ₀ : (zdGraph 2).Walk a₀ b₀}
    {γ₁ : (zdGraph 2).Walk a₁ b₁} {γ₂ : (zdGraph 2).Walk a₂ b₂} {γ₃ : (zdGraph 2).Walk a₃ b₃}
    {γ₄ : (zdGraph 2).Walk a₄ b₄} (h₀ : IsOpenArm ω z r lo hi γ₀) (h₁ : IsDualArm ω z r lo hi γ₁)
    (h₂ : IsOpenArm ω z r lo hi γ₂) (h₃ : IsOpenArm ω z r lo hi γ₃)
    (h₄ : IsDualArm ω z r lo hi γ₄)
    (d₀₂ : ∀ v ∈ γ₀.support.tail, v ∉ γ₂.support) (d₂₀ : ∀ v ∈ γ₂.support.tail, v ∉ γ₀.support)
    (d₀₃ : ∀ v ∈ γ₀.support.tail, v ∉ γ₃.support) (d₃₀ : ∀ v ∈ γ₃.support.tail, v ∉ γ₀.support)
    (d₂₃ : ∀ v ∈ γ₂.support.tail, v ∉ γ₃.support) (d₃₂ : ∀ v ∈ γ₃.support.tail, v ∉ γ₂.support)
    (d₁₄ : ∀ v ∈ γ₁.support, v ∉ γ₄.support)
    (ho : let L₀ := landingPos lo hi true γ₀; let L₁ := landingPos lo hi false γ₁
      let L₂ := landingPos lo hi true γ₂; let L₃ := landingPos lo hi true γ₃
      let L₄ := landingPos lo hi false γ₄
      (L₀ < L₁ ∧ L₁ < L₂ ∧ L₂ < L₃ ∧ L₃ < L₄) ∨ (L₁ < L₂ ∧ L₂ < L₃ ∧ L₃ < L₄ ∧ L₄ < L₀) ∨
        (L₂ < L₃ ∧ L₃ < L₄ ∧ L₄ < L₀ ∧ L₀ < L₁) ∨ (L₃ < L₄ ∧ L₄ < L₀ ∧ L₀ < L₁ ∧ L₁ < L₂) ∨
        (L₄ < L₀ ∧ L₀ < L₁ ∧ L₁ < L₂ ∧ L₂ < L₃)) :
    ω ∈ multiArmEventTo ![true, false, true, true, false] z r lo hi (fun _ => univ)
      (fun _ => univ) := by
  let A : Fin 5 → LatticeSite 2 := ![a₀, a₁, a₂, a₃, a₄]
  let B : Fin 5 → LatticeSite 2 := ![b₀, b₁, b₂, b₃, b₄]
  let F : ∀ t, (zdGraph 2).Walk (A t) (B t) :=
    @Fin.cases 4 (fun t => (zdGraph 2).Walk (A t) (B t)) γ₀
      (@Fin.cases 3 (fun t => (zdGraph 2).Walk (A t.succ) (B t.succ)) γ₁
        (@Fin.cases 2 (fun t => (zdGraph 2).Walk (A t.succ.succ) (B t.succ.succ)) γ₂
          (@Fin.cases 1 (fun t => (zdGraph 2).Walk (A t.succ.succ.succ) (B t.succ.succ.succ)) γ₃
            (@Fin.cases 0 (fun t => (zdGraph 2).Walk (A t.succ.succ.succ.succ)
              (B t.succ.succ.succ.succ)) γ₄ fun t => t.elim0))))
  refine ⟨A, B, F, fun t => ?_, ⟨fun t u htu ht hu v hv hv' => ?_,
    fun t u htu ht hu v hv hv' => ?_⟩, fun _ => ⟨mem_univ _, mem_univ _⟩, fun t u w htu huw => ?_⟩
  · fin_cases t
    exacts [h₀, h₁, h₂, h₃, h₄]
  · fin_cases t <;> fin_cases u <;> simp at ht hu htu
    exacts [d₀₂ v hv hv', d₀₃ v hv hv', d₂₀ v hv hv', d₂₃ v hv hv', d₃₀ v hv hv', d₃₂ v hv hv']
  · fin_cases t <;> fin_cases u <;> simp at ht hu htu
    exacts [d₁₄ v hv hv', d₁₄ v hv' hv]
  · have key : ∀ x₀ x₁ x₂ x₃ x₄ : ℤ, ((x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄) ∨
        (x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₀) ∨ (x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₀ ∧ x₀ < x₁) ∨
        (x₃ < x₄ ∧ x₄ < x₀ ∧ x₀ < x₁ ∧ x₁ < x₂) ∨ (x₄ < x₀ ∧ x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃)) →
        sbtw x₀ x₁ x₂ ∧ sbtw x₀ x₁ x₃ ∧ sbtw x₀ x₁ x₄ ∧ sbtw x₀ x₂ x₃ ∧ sbtw x₀ x₂ x₄ ∧
          sbtw x₀ x₃ x₄ ∧ sbtw x₁ x₂ x₃ ∧ sbtw x₁ x₂ x₄ ∧ sbtw x₁ x₃ x₄ ∧ sbtw x₂ x₃ x₄ := by
      intro x₀ x₁ x₂ x₃ x₄ h
      simp only [Int.sbtw_iff]
      omega
    obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀⟩ := key _ _ _ _ _ ho
    fin_cases t <;> fin_cases u <;> fin_cases w <;> simp at htu huw
    exacts [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, s₁₀]

/-- **Restarting a walk of faces at a point.** A walk of faces from a face at `x` to a face `σ`
outside the box and not at `x`, through faces inside the box before its end, along edges open in
`dualConfig ζ`, started at its last face at `x` is a dual arm of `ζ` from `x`, whose first face is
inside the box. -/
theorem exists_isDualArm_of_walk_of_mem_Icc {ζ : Config (LatticeSite 2)} {x h σ : LatticeSite 2}
    (γ : (zdGraph 2).Walk h σ) (hh : h ∈ Icc (x - 1) x)
    (hγ : ∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1))
    (hγζ : ∀ e ∈ γ.edges, e ∈ dualConfig ζ) (hσ : σ ∉ Icc lo (hi - 1))
    (hσx : σ ∉ Icc (x - 1) x) :
    ∃ c, ∃ s : (zdGraph 2).Walk c σ, IsDualArm ζ x 0 lo hi s ∧ ¬s.Nil ∧ c ∈ Icc lo (hi - 1) ∧
      c ∈ Icc (x - 1) x ∧ ∀ f ∈ s.support, f ∈ γ.support := by
  obtain ⟨c, hc, q, s, hqs, hs⟩ := SimpleGraph.Walk.exists_append_eq_of_exists_mem
    (S := Icc (x - 1) x) γ ⟨h, γ.start_mem_support, hh⟩
  have hcσ : c ≠ σ := fun h => hσx (h ▸ hc)
  have hsγ : ∀ f ∈ s.support, f ∈ γ.support := fun f hf => by
    rw [← hqs]
    exact (SimpleGraph.Walk.mem_support_append_iff q s).2 (Or.inr hf)
  have hcI : c ∈ Icc lo (hi - 1) :=
    hγ c (SimpleGraph.Walk.mem_dropLast_support_of_ne (hsγ c s.start_mem_support) hcσ)
  have hsd : ∀ w ∈ s.support.dropLast, w ∈ γ.support.dropLast := fun w hw => by
    rw [← hqs, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil s)]
    exact List.mem_append_right _ hw
  refine ⟨c, s, ⟨⟨by simpa using hc, fun w hw => by simpa using hs w hw, hσ,
    fun w hw => hγ w (hsd w hw)⟩, fun e he => hγζ e ?_⟩, fun hn => hcσ hn.eq, hcI, hc, hsγ⟩
  rw [← hqs, SimpleGraph.Walk.edges_append]
  exact List.mem_append_right _ he

end Generic

/-! ### The explored cluster and a frontier -/

section Explored

variable {lo hi : LatticeSite 2} {ζ ζ' : Config (LatticeSite 2)}

/-- **The explored faces reach the left side, by a walk.** If the explored cluster avoids the right
column of the dual box, each of its faces starts a walk of faces of the cluster ending at a face of
the left column, through faces inside the box before its end, along dual edges of edges of the box
closed in `ζ`. -/
theorem exists_walk_left_of_mem_cluster (h₁ : lo 1 < hi 1) (hle : lo 0 ≤ hi 0)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 ≠ hi 0) {f : LatticeSite 2}
    (hf : f ∈ cluster ζ' ![lo 0 - 1, lo 1]) :
    ∃ c, ∃ q : (zdGraph 2).Walk f c, c 0 = lo 0 - 1 ∧ lo 1 ≤ c 1 ∧ c 1 ≤ hi 1 - 1 ∧
      (∀ g ∈ q.support, g ∈ cluster ζ' ![lo 0 - 1, lo 1]) ∧
      (∀ g ∈ q.support.dropLast, g ∈ Icc lo (hi - 1)) ∧
      ∀ e ∈ q.edges, e ∈ dualConfig ζ ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} := by
  have hL : ζ' ⊆ (zdGraph 2).edgeSet := fun s hs => (forall_mem_Icc_of_mem_wired h₁ hle hζ' hs).1
  obtain ⟨p, hpD, hpζ⟩ := exists_walk_of_mem_exploredCluster hf hL
  have hT := exploredCluster_subset h₁ hle hζ'
  obtain ⟨c, q, s, hqs, hc, hq⟩ := SimpleGraph.Walk.exists_append_eq_of_notMem
    (T := Icc lo (hi - 1)) p.reverse (by
      rw [vec_mem_Icc_iff]
      simp only [Pi.sub_apply, Pi.one_apply]
      omega)
  have hqp : ∀ w ∈ q.support, w ∈ p.support := fun w hw => by
    have : w ∈ (q.append s).support := (SimpleGraph.Walk.mem_support_append_iff q s).2 (Or.inl hw)
    rwa [hqs, SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
  have hqe : ∀ e ∈ q.edges, e ∈ p.edges := fun e he => by
    have : e ∈ (q.append s).edges := by
      rw [SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    rwa [hqs, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
  have hcD := hpD c (hqp c q.end_mem_support)
  have hcT := hT hcD
  have hcr := hr c hcD
  rw [mem_Icc_two_iff] at hcT hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.one_apply] at hcT hc
  refine ⟨c, q, by omega, by omega, by omega, fun w hw => hpD w (hqp w hw), hq, fun e he => ?_⟩
  obtain ⟨a, b, rfl, hab, ha, hb⟩ := exists_ne_of_mem_edges q he
  have hin : a ∈ Icc lo (hi - 1) ∨ b ∈ Icc lo (hi - 1) := by
    by_cases hac : a = c
    · exact Or.inr (hq b (SimpleGraph.Walk.mem_dropLast_support_of_ne hb
        fun h => hab (hac.trans h.symm)))
    · exact Or.inl (hq a (SimpleGraph.Walk.mem_dropLast_support_of_ne ha hac))
  have hζe := hpζ _ (hqe _ he)
  rw [hζ'] at hζe
  rcases hζe with ⟨hd, -⟩ | ⟨t, -, -, ht⟩
  · obtain ⟨e', he', -, hee'⟩ := (mem_dualConfig_iff' ζ _).1 hd
    refine ⟨hd, e', ⟨he', fun v hv => ?_⟩, hee'⟩
    have hva := mem_Icc_of_mem_dualEdge he' hv (by rw [hee']; exact Sym2.mem_mk_left _ _)
    have hvb := mem_Icc_of_mem_dualEdge he' hv (by rw [hee']; exact Sym2.mem_mk_right _ _)
    rcases hin with hin | hin
    exacts [mem_Icc_of_mem_Icc_sub_one hin hva, mem_Icc_of_mem_Icc_sub_one hin hvb]
  · exfalso
    rcases Sym2.eq_iff.1 ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rcases hin with hin | hin <;>
      · rw [vec_mem_Icc_iff] at hin
        simp only [Pi.sub_apply, Pi.one_apply] at hin
        omega

/-- **The explored faces reach the left side.** If the explored cluster avoids the right column
of the dual box, each of its faces is joined to a face of the left column by dual edges of edges
of the box closed in `ζ`, inside the faces touching the box. -/
theorem exists_dualConfig_inter_mem_localConn_left (h₁ : lo 1 < hi 1) (hle : lo 0 ≤ hi 0)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 ≠ hi 0) {f : LatticeSite 2}
    (hf : f ∈ cluster ζ' ![lo 0 - 1, lo 1]) :
    ∃ y, lo 1 ≤ y ∧ y ≤ hi 1 - 1 ∧ dualConfig ζ ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
        localConn (Icc (lo - 1) hi) f ![lo 0 - 1, y] := by
  obtain ⟨c, q, hc0, hc1, hc1', hqC, -, hqe⟩ := exists_walk_left_of_mem_cluster h₁ hle hζ' hr hf
  have hT := exploredCluster_subset h₁ hle hζ'
  refine ⟨c 1, hc1, hc1', ?_⟩
  rw [← eq_vec_two_iff.2 ⟨hc0, rfl⟩]
  refine dualConfig_inter_image_mem_localConn_of_forall_mem_edges q (fun w hw => ?_) hqe
  have := mem_Icc_two_iff.1 (hT (hqC w hw))
  rw [mem_Icc_two_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.one_apply] at this ⊢
  omega

/-- **Separation by a bottom-top walk.** In a box of positive width and height, if the edges of a
walk from the bottom side to the top side are in `η`, no dual path of `η` along dual edges of the
box joins a face of the left column to a face of the right column. -/
theorem dualConfig_inter_notMem_localConn_left_right (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    {η : Config (LatticeSite 2)} {t₀ tₙ : LatticeSite 2} (τ : (zdGraph 2).Walk t₀ tₙ)
    (hτη : ∀ e ∈ τ.edges, e ∈ η) (hτ : ∀ v ∈ τ.support, v ∈ Icc lo hi) (ht₀ : t₀ 1 = lo 1)
    (htₙ : tₙ 1 = hi 1) {y y' : ℤ} (hy : lo 1 ≤ y ∧ y ≤ hi 1 - 1)
    (hy' : lo 1 ≤ y' ∧ y' ≤ hi 1 - 1) :
    dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∉
      localConn (Icc (lo - 1) hi) ![lo 0 - 1, y] ![hi 0, y'] := by
  intro h
  have ht₀R := mem_Icc_two_iff.1 (hτ t₀ τ.start_mem_support)
  have htₙR := mem_Icc_two_iff.1 (hτ tₙ τ.end_mem_support)
  have hb₀ : t₀ ∈ boxBoundary lo hi :=
    ⟨hτ t₀ τ.start_mem_support, 1, Or.inl ht₀⟩
  have hbₙ : tₙ ∈ boxBoundary lo hi :=
    ⟨hτ tₙ τ.end_mem_support, 1, Or.inr htₙ⟩
  have key := sbtw_perimeterPos_iff_of_mem_localConn h₀ h₁ τ hτη hτ hb₀ hbₙ
    (f := ![lo 0 - 1, y]) (f' := ![lo 0, y]) (g := ![hi 0, y']) (g' := ![hi 0 - 1, y'])
    (by rw [mem_Icc_two_iff]; simp only [Matrix.cons_val_zero, Pi.sub_apply, Pi.one_apply]; omega)
    (by rw [mem_Icc_two_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.one_apply]
        omega)
    (by rw [zdGraph_two_adj_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]; omega)
    (by rw [mem_Icc_two_iff]; simp only [Matrix.cons_val_zero, Pi.sub_apply, Pi.one_apply]; omega)
    (by rw [mem_Icc_two_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.one_apply]
        omega)
    (by rw [zdGraph_two_adj_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]; omega) h
  rw [Int.sbtw_iff, Int.sbtw_iff] at key
  simp only [perimeterPos, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, nsmul_eq_mul, Nat.cast_ofNat] at key
  split_ifs at key <;> omega

/-- **An edge between the explored cluster and a face reached from the right lies on the
frontier.** Let `τ` be a walk of the box from its bottom side to its top side along edges open in
`ζ`, and let the explored cluster avoid the right column. If a face `f` of the explored cluster
and a face `g` outside it are the faces of an edge `e` of the box, and `g` is joined to a face of
the right column by dual edges of edges of the box not on `τ`, then `e` is an edge of `τ`. The
theorem has more than ten hypotheses because it spells out the wired configuration, the frontier
and the dual path, for which the library has no definitions. -/
theorem mem_edges_of_mem_cluster_of_localConn (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 ≠ hi 0) {t₀ tₙ : LatticeSite 2}
    (τ : (zdGraph 2).Walk t₀ tₙ) (hτ : ∀ v ∈ τ.support, v ∈ Icc lo hi) (ht₀ : t₀ 1 = lo 1)
    (htₙ : tₙ 1 = hi 1) (hτζ : ∀ e ∈ τ.edges, e ∈ ζ) {e : Sym2 (LatticeSite 2)}
    (he : e ∈ (zdGraph 2).edgeSet) (heR : ∀ v ∈ e, v ∈ Icc lo hi) {f g : LatticeSite 2}
    (hfe : f ∈ dualEdge e) (hge : g ∈ dualEdge e) (hf : f ∈ cluster ζ' ![lo 0 - 1, lo 1])
    (hg : g ∉ cluster ζ' ![lo 0 - 1, lo 1]) {y' : ℤ} (hy' : lo 1 ≤ y' ∧ y' ≤ hi 1 - 1)
    (hpath : dualConfig {e | e ∈ τ.edges} ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) g ![hi 0, y']) : e ∈ τ.edges := by
  by_contra heτ
  obtain ⟨y, hy₁, hy₂, hL⟩ := exists_dualConfig_inter_mem_localConn_left h₁ h₀.le hζ' hr hf
  have hL' : dualConfig {e | e ∈ τ.edges} ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
        localConn (Icc (lo - 1) hi) f ![lo 0 - 1, y] :=
    localConn_mono (inter_subset_inter_left _ (dualConfig_anti fun e he => hτζ e he)) hL
  have hfg : f ≠ g := fun h => hg (h ▸ hf)
  have hfge : dualEdge e = s(f, g) := (Sym2.mem_and_mem_iff hfg).1 ⟨hfe, hge⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
    induction e using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have hgT := mem_Icc_sub_one_of_mem_Icc (heR x hx) (mem_Icc_of_mem_dualEdge he hx hge)
  have hfT := mem_Icc_sub_one_of_mem_Icc (heR x hx) (mem_Icc_of_mem_dualEdge he hx hfe)
  have hstep : dualConfig {e | e ∈ τ.edges} ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
        localConn (Icc (lo - 1) hi) f g := by
    refine mem_localConn_of_mem_localConn_of_mem (localConn_self hfT ▸ mem_univ _) hgT
      ⟨?_, e, ⟨he, heR⟩, hfge⟩
    rw [← hfge, dualEdge_mem_dualConfig_iff he]
    exact heτ
  rw [localConn_comm] at hL'
  exact dualConfig_inter_notMem_localConn_left_right h₀ h₁ τ (fun e he => he) hτ ht₀ htₙ
    ⟨hy₁, hy₂⟩ hy' (localConn_trans hL' (localConn_trans hstep hpath))

/-- **No dual path from the seed to the arc left of the top of the frontier.** Let `τ₁ ++ τ₂` be a
walk of the box from its bottom side to its top end `tₙ`, along edges open in `ζ`, with all
vertices left of the right side, and `x ≠ tₙ` the vertex where `τ₂` starts. Suppose that no face
at a vertex of `τ₂` after `x` starts a walk to the seed `(hi₀, y)` through faces inside the box,
outside the explored cluster, crossing edges closed in `ζ`. Let `ζs` contain the edges of `τ₁`
and the right-side edge from `(hi₀, y + 1)` up, and close only edges at vertices of `τ₂` after
`x`, edges closed in `ζ` and edges with a face in the explored cluster. Then no dual path of `ζs`
in the box joins a face outside the box at `(hi₀, y + 1)` to a face outside the box at a boundary
point from `tₙ` counterclockwise to the bottom-left corner. The theorem has more than ten
hypotheses because it spells out the explored cluster, the frontier and `ζs`. -/
theorem not_exists_dualConfig_inter_mem_localConn_of_forall_walk (h₀ : lo 0 < hi 0)
    (h₁ : lo 1 < hi 1)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 ≠ hi 0) {t₀ x tₙ : LatticeSite 2}
    (τ₁ : (zdGraph 2).Walk t₀ x) (τ₂ : (zdGraph 2).Walk x tₙ)
    (hτ : ∀ v ∈ (τ₁.append τ₂).support, v ∈ Icc lo hi ∧ v 0 < hi 0) (ht₀ : t₀ 1 = lo 1)
    (htₙ : tₙ 1 = hi 1) (hτζ : ∀ e ∈ (τ₁.append τ₂).edges, e ∈ ζ) (hxn : x ≠ tₙ) {y : ℤ}
    (hy : lo 1 ≤ y) (hy' : y + 2 ≤ hi 1)
    (hmax : ∀ v ∈ τ₂.support.tail, ∀ h ∈ Icc (v - 1) v, ∀ γ : (zdGraph 2).Walk h ![hi 0, y],
      (∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1)) → (∀ e ∈ γ.edges, e ∈ dualConfig ζ) →
      (∀ f ∈ γ.support, f ∉ cluster ζ' ![lo 0 - 1, lo 1]) → False)
    {ζs : Config (LatticeSite 2)} (hτ₁ : ∀ e ∈ τ₁.edges, e ∈ ζs)
    (hforced : s(![hi 0, y + 1], ![hi 0, y + 2]) ∈ ζs)
    (hζs : ∀ e ∈ (zdGraph 2).edgeSet, e ∉ ζs → (∀ v ∈ e, v ∉ τ₂.support.tail) →
      e ∉ ζ ∨ ∃ f ∈ dualEdge e, f ∈ cluster ζ' ![lo 0 - 1, lo 1]) :
    ¬ ∃ f g, (f ∉ Icc lo (hi - 1) ∧ ∃ z ∈ boxBoundary lo hi, z ∈ Icc f (f + 1) ∧
        perimeterPos lo hi z = hi 0 - lo 0 + (y + 1 - lo 1)) ∧
      (g ∉ Icc lo (hi - 1) ∧ ∃ z ∈ boxBoundary lo hi, z ∈ Icc g (g + 1) ∧
        perimeterPos lo hi tₙ ≤ perimeterPos lo hi z) ∧
      dualConfig ζs ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
        localConn (Icc (lo - 1) hi) f g := by
  rintro ⟨f, g, ⟨hf, z₁, hz₁, hz₁f, hz₁c⟩, ⟨hg, z₂, hz₂, hz₂g, hz₂d⟩, hfg⟩
  set C := cluster ζ' ![lo 0 - 1, lo 1] with hC
  set τ := τ₁.append τ₂ with hτapp
  have htₙS : tₙ ∈ τ.support := τ.end_mem_support
  have ht₀S : t₀ ∈ τ.support := τ.start_mem_support
  have htₙR := hτ tₙ htₙS
  have ht₀R := hτ t₀ ht₀S
  have htₙR' := mem_Icc_two_iff.1 htₙR.1
  have ht₀R' := mem_Icc_two_iff.1 ht₀R.1
  have ht₀B : t₀ ∈ boxBoundary lo hi := ⟨ht₀R.1, 1, Or.inl ht₀⟩
  have htₙB : tₙ ∈ boxBoundary lo hi := ⟨htₙR.1, 1, Or.inr htₙ⟩
  have hd : perimeterPos lo hi tₙ = hi 0 - lo 0 + (hi 1 - lo 1) + (hi 0 - tₙ 0) :=
    perimeterPos_of_top htₙ (by omega) (by omega)
  have hτ₂t : ∀ v ∈ τ₂.support.tail, v ∈ τ.support := fun v hv => by
    rw [hτapp, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (List.mem_of_mem_tail hv)
  -- the corner `z₁` is `(hi 0, y + 1)`, and `f` is `(hi 0, y)` or `(hi 0, y + 1)`
  have hz₁' := hz₁
  rw [mem_boxBoundary_two_iff] at hz₁'
  have hz₁xy : z₁ 0 = hi 0 ∧ z₁ 1 = y + 1 := by
    unfold perimeterPos at hz₁c
    split_ifs at hz₁c <;> omega
  have hf' := hf
  rw [mem_Icc_two_iff] at hz₁f hf'
  simp only [Pi.add_apply, Pi.one_apply, Pi.sub_apply] at hz₁f hf'
  have hf0 : f 0 = hi 0 := by omega
  obtain ⟨Q₀, hQ₀S, hQ₀E⟩ := exists_walk_of_dualConfig_inter_image_mem_localConn hfg
  have hQp : Q₀.bypass.IsPath := Q₀.bypass_isPath
  have hQS : ∀ w ∈ Q₀.bypass.support, w ∈ Icc (lo - 1) hi :=
    fun w hw => hQ₀S w (Q₀.support_bypass_subset_support hw)
  have hQE : ∀ E ∈ Q₀.bypass.edges, E ∈ dualConfig ζs ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} :=
    fun E hE => hQ₀E E (Q₀.edges_bypass_subset_edges hE)
  set Q := Q₀.bypass with hQ
  rcases (show f 1 = y ∨ f 1 = y + 1 by omega) with hf1 | hf1
  swap
  · -- the face `(hi 0, y + 1)`: its only edge of the box is forced open
    by_cases hQn : Q.Nil
    · have hfg' : f = g := hQn.eq
      subst hfg'
      rw [mem_boxBoundary_two_iff] at hz₂
      rw [mem_Icc_two_iff] at hz₂g
      simp only [Pi.add_apply, Pi.one_apply] at hz₂g
      have : perimeterPos lo hi z₂ = hi 0 - lo 0 + (z₂ 1 - lo 1) :=
        perimeterPos_of_right (by omega) (by omega)
      omega
    · obtain ⟨hd', e, ⟨he, heR⟩, hee⟩ := hQE _ (SimpleGraph.Walk.mk_start_snd_mem_edges hQn)
      have hfe : f ∈ dualEdge e := by
        rw [hee]
        exact Sym2.mem_mk_left _ _
      have hFe : s(![hi 0, y + 1], ![hi 0, y + 2]) ∈ (zdGraph 2).edgeSet := by
        rw [SimpleGraph.mem_edgeSet, zdGraph_two_adj_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
        omega
      have heF : e = s(![hi 0, y + 1], ![hi 0, y + 2]) := by
        refine eq_of_mem_dualEdge_of_mem_dualEdge he hFe heR (fun v hv => ?_) hf hfe ?_
        · rw [Sym2.mem_iff] at hv
          rw [mem_Icc_two_iff]
          rcases hv with rfl | rfl <;>
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
        · rw [dualEdge_mk, Sym2.mem_iff, eq_vec_two_iff, eq_vec_two_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          omega
      rw [← hee, dualEdge_mem_dualConfig_iff he, heF] at hd'
      exact hd' hforced
  have hfσ : f = ![hi 0, y] := eq_vec_two_iff.2 ⟨hf0, hf1⟩
  subst hfσ
  have hσC : (![hi 0, y] : LatticeSite 2) ∉ C := fun h => hr _ h (by simp)
  set H : Set (LatticeSite 2) := {k | ∃ v ∈ τ₂.support.tail, v ∈ Icc k (k + 1)} with hH
  have hσH : (![hi 0, y] : LatticeSite 2) ∉ H := by
    rintro ⟨v, hv, hvσ⟩
    have := (hτ v (hτ₂t v hv)).2
    rw [mem_Icc_two_iff] at hvσ
    simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.one_apply] at hvσ
    omega
  -- a step of `Q` from a face outside `H` crosses an edge off `τ`, closed or explored
  have hcross : ∀ E ∈ Q.edges, (∃ k ∈ E, k ∉ H) → ∃ e, e ∈ (zdGraph 2).edgeSet ∧
      (∀ v ∈ e, v ∈ Icc lo hi) ∧ dualEdge e = E ∧ e ∉ τ.edges ∧
        (e ∉ ζ ∨ ∃ f ∈ dualEdge e, f ∈ C) := by
    rintro E hE ⟨k, hkE, hkH⟩
    obtain ⟨hd', e, ⟨he, heR⟩, hee⟩ := hQE E hE
    have heζs : e ∉ ζs := by rwa [← hee, dualEdge_mem_dualConfig_iff he] at hd'
    have hnt : ∀ v ∈ e, v ∉ τ₂.support.tail := fun v hv hvt =>
      hkH ⟨v, hvt, mem_Icc_of_mem_dualEdge he hv (by rw [hee]; exact hkE)⟩
    refine ⟨e, he, heR, hee, fun heτ => ?_, hζs e he heζs hnt⟩
    rw [hτapp, SimpleGraph.Walk.edges_append, List.mem_append] at heτ
    rcases heτ with h | h
    · exact heζs (hτ₁ e h)
    · obtain ⟨v, hv, hvt⟩ := exists_mem_tail_support_of_mem_edges τ₂ h
      exact hnt v hv hvt
  by_cases hQH : ∃ k ∈ Q.support, k ∈ H
  · -- the last visit of `Q` reversed to `H`: a walk from a face at `τ₂` to the seed
    obtain ⟨c, hcH, q, s, hqs, hs⟩ := SimpleGraph.Walk.exists_append_eq_of_exists_mem Q.reverse
      (by
        obtain ⟨k, hk, hkH⟩ := hQH
        exact ⟨k, by rw [SimpleGraph.Walk.support_reverse]; exact List.mem_reverse.2 hk, hkH⟩)
    have hsQ : ∀ w ∈ s.support, w ∈ Q.support := fun w hw => by
      have : w ∈ (q.append s).support := (SimpleGraph.Walk.mem_support_append_iff q s).2 (Or.inr hw)
      rwa [hqs, SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    have hsE : ∀ E ∈ s.edges, E ∈ Q.edges := fun E hE => by
      have : E ∈ (q.append s).edges := by
        rw [SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ hE
      rwa [hqs, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
    have hsp : s.IsPath := by
      have := hQp.reverse
      rw [← hqs] at this
      exact this.of_append_right
    have hcσ : c ≠ ![hi 0, y] := fun h => hσH (h ▸ hcH)
    have hsn : ¬s.Nil := fun hn => hcσ hn.eq
    have hsc : ∀ E ∈ s.edges, ∃ e, e ∈ (zdGraph 2).edgeSet ∧ (∀ v ∈ e, v ∈ Icc lo hi) ∧
        dualEdge e = E ∧ e ∉ τ.edges ∧ (e ∉ ζ ∨ ∃ f ∈ dualEdge e, f ∈ C) := fun E hE => by
      obtain ⟨k, hk, hkt⟩ := exists_mem_tail_support_of_mem_edges s hE
      exact hcross E (hsE E hE) ⟨k, hk, hs k hkt⟩
    -- no face of `s` is explored
    have hsC : ∀ w ∈ s.support, w ∉ C := by
      intro w hw hwC
      obtain ⟨δ, hδ, hδ₁, hδ₂⟩ := (s.dropUntil w hw).reverse.exists_boundary_dart {k | k ∉ C}
        hσC (by simpa using hwC)
      have hδs : δ.edge ∈ s.edges := by
        have h₁ : δ.edge ∈ (s.dropUntil w hw).reverse.edges := List.mem_map_of_mem hδ
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h₁
        exact s.edges_dropUntil_subset_edges hw h₁
      obtain ⟨e, he, heR, hee, heτ, -⟩ := hsc _ hδs
      have hδf := (s.dropUntil w hw).reverse.dart_fst_mem_support_of_mem_darts hδ
      refine heτ (mem_edges_of_mem_cluster_of_localConn h₀ h₁ hζ' hr τ (fun v hv => (hτ v hv).1)
        ht₀ htₙ hτζ he heR (f := δ.snd) (g := δ.fst) (by rw [hee]; exact Sym2.mem_mk_right _ _)
        (by rw [hee]; exact Sym2.mem_mk_left _ _) (by simpa using hδ₂) hδ₁ ⟨hy, by omega⟩ ?_)
      refine dualConfig_inter_image_mem_localConn_of_forall_mem_edges
        ((s.dropUntil w hw).reverse.takeUntil δ.fst hδf).reverse (fun v hv => ?_) fun E hE => ?_
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
        have h₁ := ((s.dropUntil w hw).reverse).support_takeUntil_subset_support hδf hv
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h₁
        exact hQS v (hsQ v (s.support_dropUntil_subset_support hw h₁))
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hE
        have h₁ := ((s.dropUntil w hw).reverse).edges_takeUntil_subset_edges hδf hE
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h₁
        obtain ⟨e', he', he'R, hee', he'τ, -⟩ := hsc E (s.edges_dropUntil_subset_edges hw h₁)
        exact ⟨by rw [← hee', dualEdge_mem_dualConfig_iff he']; exact he'τ, e', ⟨he', he'R⟩, hee'⟩
    -- the first face `c` of `s` is inside the box
    obtain ⟨v, hvt, hvc⟩ := hcH
    have hcI : c ∈ Icc lo (hi - 1) := by
      by_contra hcI
      obtain ⟨-, e, ⟨he, heR⟩, hee⟩ := hQE _ (hsE _ (SimpleGraph.Walk.mk_start_snd_mem_edges hsn))
      have hve : v ∈ e := mem_of_mem_dualEdge_of_notMem_Icc he heR
        (by rw [hee]; exact Sym2.mem_mk_left _ _) hcI (hτ v (hτ₂t v hvt)).1 hvc
      exact hs _ (s.snd_mem_tail_support hsn)
        ⟨v, hvt, mem_Icc_of_mem_dualEdge he hve (by rw [hee]; exact Sym2.mem_mk_right _ _)⟩
    refine hmax v hvt c ?_ s (fun w hw => ?_) (fun E hE => ?_) hsC
    · rw [mem_Icc_two_iff] at hvc ⊢
      simp only [Pi.add_apply, Pi.one_apply, Pi.sub_apply] at hvc ⊢
      omega
    · by_cases hwc : w = c
      · rw [hwc]
        exact hcI
      · have hwσ : w ≠ ![hi 0, y] := fun h => end_notMem_dropLast_support_of_isPath hsp (h ▸ hw)
        exact mem_Icc_of_isPath_of_mem_support h₀ h₁ s hsp (fun E hE => hQE E (hsE E hE)) w
          (List.dropLast_subset _ hw) hwc hwσ
    · obtain ⟨e, he, -, hee, -, hor⟩ := hsc E hE
      rcases hor with hω | ⟨k, hk, hkC⟩
      · rw [← hee, dualEdge_mem_dualConfig_iff he]
        exact hω
      · exfalso
        rw [hee] at hk
        exact hsC k (mem_support_of_mem_edge s hE hk) hkC
  · -- `Q` crosses no edge of `τ`; mixed interlacing with `τ`
    push Not at hQH
    have hz₂t : z₂ ∉ τ₂.support.tail := fun h => hQH g Q.end_mem_support ⟨z₂, h, hz₂g⟩
    have htₙt : tₙ ∈ τ₂.support.tail :=
      SimpleGraph.Walk.end_mem_tail_support fun hn => hxn hn.eq
    have hz₂lt : perimeterPos lo hi tₙ < perimeterPos lo hi z₂ := lt_of_le_of_ne hz₂d
      fun h => hz₂t (perimeterPos_injOn lo hi hz₂ htₙB h.symm ▸ htₙt)
    have hQτ : dualConfig {e | e ∈ τ.edges} ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
          localConn (Icc (lo - 1) hi) ![hi 0, y] g :=
      dualConfig_inter_image_mem_localConn_of_forall_mem_edges Q hQS fun E hE => by
        obtain ⟨k, hk, hkt⟩ := exists_mem_tail_support_of_mem_edges Q hE
        obtain ⟨e, he, heR, hee, heτ, -⟩ :=
          hcross E hE ⟨k, hk, hQH k (List.mem_of_mem_tail hkt)⟩
        exact ⟨by rw [← hee, dualEdge_mem_dualConfig_iff he]; exact heτ, e, ⟨he, heR⟩, hee⟩
    have hσB : (![hi 0, y] : LatticeSite 2) ∈ boxBoundary lo hi :=
      vec_mem_boxBoundary_iff.2 (by omega)
    have hσpos : perimeterPos lo hi t₀ < perimeterPos lo hi ![hi 0, y] ∧
        perimeterPos lo hi ![hi 0, y] < perimeterPos lo hi tₙ := by
      have hσp : perimeterPos lo hi ![hi 0, y] = hi 0 - lo 0 + (y - lo 1) := by
        by_cases hyl : y = lo 1
        · rw [perimeterPos_of_bottom (by simpa using hyl)]
          simp only [Matrix.cons_val_zero]
          omega
        · rw [perimeterPos_of_right (by simp) (by simpa using hyl)]
          rfl
      rw [perimeterPos_of_bottom ht₀, hd, hσp]
      omega
    exact dualConfig_inter_notMem_localConn_of_interlaced h₀ h₁
      (mem_localConn_edges_of_walk τ fun v hv => (hτ v hv).1) ht₀B htₙB hf hσB
      (by
        rw [mem_Icc_two_iff]
        simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega) hg hz₂ hz₂g (Or.inl ⟨hσpos.1, hσpos.2, Or.inr hz₂lt⟩) hQτ

/-- **Blocking by the seed walk and the ring around the end of the frontier.** Let `γ` be a walk of
faces from a face at `x` to the seed `(hi₀, y)` through faces inside the box, crossing edges
closed in `ζ`, and `τ₂` a walk of the box from `x` to a point `tₙ` of the top side, left of the
right side. No walk of edges open in `ζ` avoiding `τ₂` runs from a boundary point `u` at or
before `(hi₀, y)` to a boundary point `b` after `(hi₀, y)` and before `tₙ` (counterclockwise from
the lower left corner): the dual arm made of `γ` and the ring of faces around `τ₂` would join the
seed to the face above the top edge right of `tₙ`, on the other side of the walk. The theorem
has more than ten hypotheses because it describes the seed walk, the frontier and the open walk. -/
theorem false_of_walk_of_walk (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1) {ζ : Config (LatticeSite 2)}
    {x tₙ : LatticeSite 2} (τ₂ : (zdGraph 2).Walk x tₙ)
    (hτ₂ : ∀ v ∈ τ₂.support, v ∈ Icc lo hi ∧ v 0 < hi 0) (htₙ : tₙ 1 = hi 1) {y : ℤ}
    (hy : lo 1 ≤ y) {h : LatticeSite 2} (γ : (zdGraph 2).Walk h ![hi 0, y])
    (hh : h ∈ Icc (x - 1) x) (hγ : ∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1))
    (hγζ : ∀ e ∈ γ.edges, e ∈ dualConfig ζ) {u b : LatticeSite 2} (W : (zdGraph 2).Walk u b)
    (hW : ∀ v ∈ W.support, v ∈ Icc lo hi) (hWζ : ∀ e ∈ W.edges, e ∈ ζ)
    (hWτ : ∀ v ∈ W.support, v ∉ τ₂.support) (hu : u ∈ boxBoundary lo hi)
    (hb : b ∈ boxBoundary lo hi) (hup : perimeterPos lo hi u ≤ perimeterPos lo hi ![hi 0, y])
    (hbp : perimeterPos lo hi ![hi 0, y] < perimeterPos lo hi b)
    (hbn : perimeterPos lo hi b < perimeterPos lo hi tₙ) : False := by
  have hxR := hτ₂ x τ₂.start_mem_support
  have htₙR := hτ₂ tₙ τ₂.end_mem_support
  have htₙR' := mem_Icc_two_iff.1 htₙR.1
  have hσo : (![hi 0, y] : LatticeSite 2) ∉ Icc lo (hi - 1) := by
    rw [vec_mem_Icc_iff]
    simp only [Pi.sub_apply, Pi.one_apply]
    omega
  -- the walk `γ` restarted at its last face at `x`
  obtain ⟨c, hc, q, s, hqs, hs⟩ := SimpleGraph.Walk.exists_append_eq_of_exists_mem
    (S := Icc (x - 1) x) γ ⟨h, γ.start_mem_support, hh⟩
  have hcσ : c ≠ ![hi 0, y] := by
    rintro rfl
    rw [vec_mem_Icc_iff] at hc
    simp only [Pi.sub_apply, Pi.one_apply] at hc
    omega
  have hcγ : c ∈ γ.support := by
    rw [← hqs]
    exact (SimpleGraph.Walk.mem_support_append_iff q s).2 (Or.inr s.start_mem_support)
  have hcI : c ∈ Icc lo (hi - 1) := hγ c (SimpleGraph.Walk.mem_dropLast_support_of_ne hcγ hcσ)
  have hsd : ∀ w ∈ s.support.dropLast, w ∈ γ.support.dropLast := fun w hw => by
    rw [← hqs, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil s)]
    exact List.mem_append_right _ hw
  have hsn : ¬s.Nil := fun hn => hcσ hn.eq
  set η : Config (LatticeSite 2) := {e | e ∈ W.edges} with hη
  have hδ : IsDualArm η x 0 lo hi s := by
    refine ⟨⟨by simpa using hc, fun w hw => by simpa using hs w hw, hσo,
      fun w hw => hγ w (hsd w hw)⟩, fun e he => ?_⟩
    have he' : e ∈ γ.edges := by
      rw [← hqs, SimpleGraph.Walk.edges_append]
      exact List.mem_append_right _ he
    obtain ⟨e', he'E, hζe', rfl⟩ := (mem_dualConfig_iff' ζ e).1 (hγζ e he')
    exact (dualEdge_mem_dualConfig_iff he'E).2 fun hW' => hζe' (hWζ e' hW')
  obtain ⟨x', hxx', hx'R, hcx'⟩ := exists_mem_dualEdge_of_mem_Icc_sub_one (x := x) hcI (by
    rw [mem_Icc_two_iff] at hc ⊢
    simp only [Pi.sub_apply, Pi.one_apply, Pi.add_apply] at hc ⊢
    omega)
  have hTe : s(tₙ, ![tₙ 0 + 1, hi 1]) ∈ (zdGraph 2).edgeSet :=
    (zdGraph_two_adj_iff _ _).2 (Or.inr ⟨by simp [htₙ], Or.inl (by simp)⟩)
  have key := sbtw_landingPos_iff_of_walk_of_walk h₀ h₁ W (fun e he => he) hW hu hb τ₂
    (fun v hv => (hτ₂ v hv).1)
    (fun v hv e he hve => hWτ v (mem_support_of_mem_edge W he.1 hve) hv) hδ hsn
    τ₂.start_mem_support hxx' hx'R hcx' τ₂.end_mem_support hTe
    (vec_mem_Icc_iff.2 (by omega)) (F := ![tₙ 0, hi 1]) (F' := ![tₙ 0, hi 1 - 1])
    (by
      rw [dualEdge_mk, Sym2.mem_iff, eq_vec_two_iff, eq_vec_two_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega)
    (by rw [vec_mem_Icc_iff]; simp only [Pi.sub_apply, Pi.one_apply]; omega)
    (vec_mem_Icc_iff.2 (by simp only [Pi.sub_apply, Pi.one_apply]; omega))
    (by
      rw [zdGraph_two_adj_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, true_and]
      omega)
  -- the positions
  have hpen : s.penultimate = ![hi 0 - 1, y] := by
    have hpI := mem_Icc_two_iff.1 (hδ.isCrossing.penultimate_mem hsn)
    have hadj := (zdGraph_two_adj_iff _ _).1 (s.adj_penultimate hsn)
    simp only [Pi.sub_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpI hadj
    exact eq_vec_two_iff.2 (by omega)
  have hL : landingPos lo hi false s = 2 * perimeterPos lo hi ![hi 0, y] + 1 := by
    rw [landingPos_false, hpen, perimeterPos_vec_hi y,
      perimeterPos_two_nsmul_of_right (by simp; ring) (by simp; omega)]
    simp
    ring
  have hF : perimeterPos (2 • lo) (2 • hi) (![tₙ 0, hi 1 - 1] + ![tₙ 0, hi 1] + 1) =
      2 * perimeterPos lo hi tₙ - 1 := by
    rw [perimeterPos_two_nsmul_of_top (by simp; ring) (by simp; omega) h₁,
      perimeterPos_of_top htₙ (by omega) (by omega)]
    simp
    ring
  rw [hL, hF, Int.sbtw_iff, Int.sbtw_iff] at key
  omega

/-- **The open arm to the right, by quad duality.** Let `τ₁ ++ τ₂` be a path of the box from its
bottom side to its top end `tₙ`, along edges open in `ζ`, meeting the top side only at `tₙ`, with
all vertices left of the right side, and `x ≠ tₙ` the vertex where `τ₂` starts. Let `γ` be a walk
of faces from a face at `x` to the seed `(hi₀, y)` through faces inside the box and outside the
explored cluster, crossing edges closed in `ζ`, and suppose that no face at a vertex of `τ₂`
after `x` starts such a walk. Then an open path of `ζ` avoiding the explored cluster runs from `x`
through the interior of the box, avoiding the frontier, to a boundary point `b` above
`(hi₀, y)` on the right side or right of `tₙ` on the top side. The theorem has more than ten
hypotheses because it spells out the explored cluster, the frontier and the seed walk. -/
theorem exists_walk_of_forall_walk (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 ≠ hi 0) {t₀ x tₙ : LatticeSite 2}
    (τ₁ : (zdGraph 2).Walk t₀ x) (τ₂ : (zdGraph 2).Walk x tₙ) (hτp : (τ₁.append τ₂).IsPath)
    (hτ : ∀ v ∈ (τ₁.append τ₂).support, v ∈ Icc lo hi ∧ v 0 < hi 0) (ht₀ : t₀ 1 = lo 1)
    (htₙ : tₙ 1 = hi 1) (htop : ∀ v ∈ (τ₁.append τ₂).support, v 1 = hi 1 → v = tₙ)
    (hτζ : ∀ e ∈ (τ₁.append τ₂).edges, e ∈ ζ) (hxn : x ≠ tₙ) {y : ℤ} (hy : lo 1 ≤ y)
    (hy' : y + 2 ≤ hi 1) {h : LatticeSite 2} (γ : (zdGraph 2).Walk h ![hi 0, y])
    (hh : h ∈ Icc (x - 1) x) (hγ : ∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1))
    (hγζ : ∀ e ∈ γ.edges, e ∈ dualConfig ζ)
    (hmax : ∀ v ∈ τ₂.support.tail, ∀ h ∈ Icc (v - 1) v, ∀ γ : (zdGraph 2).Walk h ![hi 0, y],
      (∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1)) → (∀ e ∈ γ.edges, e ∈ dualConfig ζ) →
      (∀ f ∈ γ.support, f ∉ cluster ζ' ![lo 0 - 1, lo 1]) → False) :
    ∃ b, ∃ P : (zdGraph 2).Walk x b, b ∈ boxBoundary lo hi ∧
      ((b 0 = hi 0 ∧ y + 1 ≤ b 1) ∨ (b 1 = hi 1 ∧ tₙ 0 < b 0)) ∧
      (∀ v ∈ P.support, v ∈ Icc lo hi) ∧ (∀ v ∈ P.support.tail, v ∉ (τ₁.append τ₂).support) ∧
      (∀ v ∈ P.support.tail, v ≠ b → v ∈ Icc (lo + 1) (hi - 1)) ∧
      ∀ e ∈ P.edges, e ∈ ζ ∧ ∀ f ∈ dualEdge e, f ∉ cluster ζ' ![lo 0 - 1, lo 1] := by
  classical
  set C := cluster ζ' ![lo 0 - 1, lo 1] with hC
  set τ := τ₁.append τ₂ with hτapp
  have hne : lo ≠ hi := fun h => by rw [h] at h₀; exact lt_irrefl _ h₀
  have hpos : ∀ w ∈ boxBoundary lo hi, 0 ≤ perimeterPos lo hi w ∧
      perimeterPos lo hi w < 2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1) :=
    fun w hw => ⟨perimeterPos_nonneg hw.1, perimeterPos_lt hne hw.1⟩
  have htₙS : tₙ ∈ τ.support := τ.end_mem_support
  have ht₀S : t₀ ∈ τ.support := τ.start_mem_support
  have hxS : x ∈ τ₁.support := τ₁.end_mem_support
  have htₙR := hτ tₙ htₙS
  have ht₀R := hτ t₀ ht₀S
  have htₙR' := mem_Icc_two_iff.1 htₙR.1
  have ht₀R' := mem_Icc_two_iff.1 ht₀R.1
  have ht₀B : t₀ ∈ boxBoundary lo hi := ⟨ht₀R.1, 1, Or.inl ht₀⟩
  have htₙB : tₙ ∈ boxBoundary lo hi := ⟨htₙR.1, 1, Or.inr htₙ⟩
  have hd : perimeterPos lo hi tₙ = hi 0 - lo 0 + (hi 1 - lo 1) + (hi 0 - tₙ 0) :=
    perimeterPos_of_top htₙ (by omega) (by omega)
  have hp₀ : perimeterPos lo hi t₀ = t₀ 0 - lo 0 := perimeterPos_of_bottom ht₀
  have hτ₁S : ∀ v ∈ τ₁.support, v ∈ τ.support := fun v hv => by
    rw [hτapp, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl hv
  have hτ₂S : ∀ v ∈ τ₂.support, v ∈ τ.support := fun v hv => by
    rw [hτapp, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr hv
  have htₙt : tₙ ∈ τ₂.support.tail := SimpleGraph.Walk.end_mem_tail_support fun hn => hxn hn.eq
  have hcpos : perimeterPos lo hi ![hi 0, y + 1] = hi 0 - lo 0 + (y + 1 - lo 1) :=
    perimeterPos_vec_hi _
  have htₙP := hpos tₙ htₙB
  have hacbd : 0 < hi 0 - lo 0 + (y + 1 - lo 1) ∧
      hi 0 - lo 0 + (y + 1 - lo 1) < hi 0 - lo 0 + (y + 1 - lo 1) + 1 ∧
      hi 0 - lo 0 + (y + 1 - lo 1) + 1 < perimeterPos lo hi tₙ ∧
      perimeterPos lo hi tₙ < 2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1) + 0 := by
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- the configuration of the quad duality
  set ζs : Config (LatticeSite 2) := ((ζ \ {e | ∃ f ∈ dualEdge e, f ∈ C}) \
      {e | ∃ v ∈ e, v ∈ τ₂.support.tail}) ∪ {e | e ∈ τ₁.edges} ∪
    {s(![hi 0, y + 1], ![hi 0, y + 2])} with hζs
  have hnodual := not_exists_dualConfig_inter_mem_localConn_of_forall_walk h₀ h₁ hζ' hr τ₁ τ₂ hτ
    ht₀ htₙ hτζ hxn hy hy' hmax (ζs := ζs) (fun e he => Or.inl (Or.inr he))
    (Or.inr rfl) fun e _ heζs hnt => by
      by_contra hc
      push Not at hc
      exact heζs (Or.inl (Or.inl ⟨⟨hc.1, fun ⟨f, hf, hfC⟩ => hc.2 f hf hfC⟩,
        fun ⟨v, hv, hvt⟩ => hnt v hv hvt⟩))
  -- an open path of `ζs` from the arc `A` to the arc `B`
  have hopen : ∃ u v, u ∈ boxBoundary lo hi ∧
      (∃ k : ℤ, perimeterPos lo hi u + k * (2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1)) ∈
      Ico 0 (hi 0 - lo 0 + (y + 1 - lo 1))) ∧ v ∈ boxBoundary lo hi ∧
      (∃ k : ℤ, perimeterPos lo hi v + k * (2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1)) ∈
        Ico (hi 0 - lo 0 + (y + 1 - lo 1) + 1) (perimeterPos lo hi tₙ)) ∧
      ζs ∩ (zdGraph 2).edgeSet ∈ localConn (Icc lo hi) u v := by
    by_contra hno
    obtain ⟨f, g, ⟨hf, z₁, hz₁, hz₁f, k₁, hk₁⟩, ⟨hg, z₂, hz₂, hz₂g, k₂, hk₂⟩, hfg⟩ :=
      exists_dualConfig_inter_mem_localConn_of_not_exists h₀ h₁ (a := 0)
        (c := hi 0 - lo 0 + (y + 1 - lo 1)) (b := hi 0 - lo 0 + (y + 1 - lo 1) + 1)
        (d := perimeterPos lo hi tₙ) hacbd hno
    have e₁ := (Int.exists_add_mul_mem_Ico_iff (P := 2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1))
      (by omega) (hpos z₁ hz₁).1 (hpos z₁ hz₁).2
      (x := hi 0 - lo 0 + (y + 1 - lo 1)) (y := hi 0 - lo 0 + (y + 1 - lo 1) + 1) (by omega)
      (by omega)).1 ⟨k₁, hk₁⟩
    have e₂ := (Int.exists_add_mul_mem_Ico_iff (P := 2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1))
      (by omega) (hpos z₂ hz₂).1 (hpos z₂ hz₂).2
      (x := perimeterPos lo hi tₙ) (y := 2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1) + 0) (by omega)
      (by omega)).1 ⟨k₂, hk₂⟩
    simp only [mem_Ico] at e₁ e₂
    have hz₁0 := (hpos z₁ hz₁).1
    have hz₂P := hpos z₂ hz₂
    have hz₁c : perimeterPos lo hi z₁ = hi 0 - lo 0 + (y + 1 - lo 1) := by
      rcases e₁ with h | h
      · omega
      · have := hacbd.2.2.1
        have := htₙP.2
        omega
    have hz₂d : perimeterPos lo hi tₙ ≤ perimeterPos lo hi z₂ := by
      rcases e₂ with h | h
      · exact h.1
      · omega
    exact hnodual ⟨f, g, ⟨hf, z₁, hz₁, hz₁f, hz₁c⟩, ⟨hg, z₂, hz₂, hz₂g, hz₂d⟩, hfg⟩
  obtain ⟨u, v, hu, ⟨k₁, hk₁⟩, hv, ⟨k₂, hk₂⟩, huv⟩ := hopen
  have hu' := (Int.exists_add_mul_mem_Ico_iff (P := 2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1))
    (by omega) (hpos u hu).1 (hpos u hu).2
    (x := 0) (y := hi 0 - lo 0 + (y + 1 - lo 1)) le_rfl (by omega)).1 ⟨k₁, hk₁⟩
  have hv' := (Int.exists_add_mul_mem_Ico_iff (P := 2 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1))
    (by omega) (hpos v hv).1 (hpos v hv).2
    (x := hi 0 - lo 0 + (y + 1 - lo 1) + 1) (y := perimeterPos lo hi tₙ) (by omega)
    (by omega)).1 ⟨k₂, hk₂⟩
  simp only [mem_Ico] at hu' hv'
  have hu0 := hpos u hu
  have hv0 := hpos v hv
  have hupos : perimeterPos lo hi u < hi 0 - lo 0 + (y + 1 - lo 1) := by omega
  have hvpos : hi 0 - lo 0 + (y + 1 - lo 1) + 1 ≤ perimeterPos lo hi v ∧
      perimeterPos lo hi v < perimeterPos lo hi tₙ := by omega
  clear hu' hv' hk₁ hk₂
  obtain ⟨π, hπS, hπE⟩ := exists_walk_of_mem_localConn huv
  -- the first visit of `π` to `B ∪ C`
  set BC : Set (LatticeSite 2) := {w | w ∈ boxBoundary lo hi ∧
    hi 0 - lo 0 + (y + 1 - lo 1) ≤ perimeterPos lo hi w ∧
      perimeterPos lo hi w < perimeterPos lo hi tₙ} with hBC
  obtain ⟨b, hbBC, π₁, π₂, hπ₁₂, hπ₁⟩ := SimpleGraph.Walk.exists_append_eq_of_mem (S := BC) π
    ⟨hv, by omega, by omega⟩
  -- the last visit of the start of `π` to `τ₁ ∪ A ∪ D`
  set S₀ : Set (LatticeSite 2) := {w | w ∈ τ₁.support ∨ (w ∈ boxBoundary lo hi ∧
    (perimeterPos lo hi w < hi 0 - lo 0 + (y + 1 - lo 1) ∨
      perimeterPos lo hi tₙ ≤ perimeterPos lo hi w))} with hS₀
  obtain ⟨a, haS₀, ρ, P', hρP', hP'⟩ := SimpleGraph.Walk.exists_append_eq_of_exists_mem (S := S₀)
    π₁ ⟨u, π₁.start_mem_support, Or.inr ⟨hu, Or.inl (by omega)⟩⟩
  have hP'π₁ : ∀ w ∈ P'.support, w ∈ π₁.support := fun w hw => by
    rw [← hρP']
    exact (SimpleGraph.Walk.mem_support_append_iff ρ P').2 (Or.inr hw)
  have hπ₁π : ∀ w ∈ π₁.support, w ∈ π.support := fun w hw => by
    rw [← hπ₁₂]
    exact (SimpleGraph.Walk.mem_support_append_iff π₁ π₂).2 (Or.inl hw)
  have hP'E : ∀ e ∈ P'.edges, e ∈ π.edges := fun e he => by
    rw [← hπ₁₂, ← hρP', SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append]
    exact List.mem_append_left _ (List.mem_append_right _ he)
  have hP'S : ∀ w ∈ P'.support, w ∈ Icc lo hi := fun w hw => hπS w (hπ₁π w (hP'π₁ w hw))
  have hP'BC : ∀ w ∈ P'.support, w ∈ BC → w = b := fun w hw hwBC => hπ₁ w (hP'π₁ w hw) hwBC
  -- `τ₁` and the arcs `A`, `D` avoid `B ∪ C`
  have hS₀BC : ∀ w ∈ S₀, w ∉ BC := by
    rintro w (hw | ⟨-, hw⟩) ⟨hwB, hw₁, hw₂⟩
    · have hwR := hτ w (hτ₁S w hw)
      have hwB' := mem_boxBoundary_two_iff.1 hwB
      rcases (show w 1 = hi 1 ∨ w 1 ≠ hi 1 by omega) with hw1 | hw1
      · have := htop w (hτ₁S w hw) hw1
        subst this
        omega
      · have hw1' : w 1 ≠ lo 1 := by
          intro h
          rw [perimeterPos_of_bottom h] at hw₁
          omega
        rw [perimeterPos_of_left (by omega) hw1' hw1] at hw₁ hw₂
        omega
    · omega
  have hab : a ≠ b := fun h => hS₀BC a haS₀ (h ▸ hbBC)
  have hP'n : ¬P'.Nil := fun hn => hab hn.eq
  -- the edges of `P'`
  have hP'e : ∀ e ∈ P'.edges, e ∈ ζ ∧ (∀ f ∈ dualEdge e, f ∉ C) ∧
      ∀ w ∈ e, w ∉ τ₂.support.tail := by
    intro e he
    obtain ⟨p₁, p₂, rfl, hp, hp₁, hp₂⟩ := exists_ne_of_mem_edges P' he
    rcases hπE _ (hP'E _ he) with (⟨⟨hζe, hEe⟩, hTe⟩ | hτe) | hF
    · exact ⟨hζe, fun f hf hfC => hEe ⟨f, hf, hfC⟩, fun w hw hwt => hTe ⟨w, hw, hwt⟩⟩
    · exfalso
      have h₁ : p₁ ∈ S₀ := Or.inl (τ₁.fst_mem_support_of_mem_edges hτe)
      have h₂ : p₂ ∈ S₀ := Or.inl (τ₁.snd_mem_support_of_mem_edges hτe)
      have k₁ : p₁ = a := by
        rcases (SimpleGraph.Walk.mem_support_iff P').1 hp₁ with h | h
        · exact h
        · exact absurd h₁ (hP' p₁ h)
      have k₂ : p₂ = a := by
        rcases (SimpleGraph.Walk.mem_support_iff P').1 hp₂ with h | h
        · exact h
        · exact absurd h₂ (hP' p₂ h)
      exact hp (k₁.trans k₂.symm)
    · exfalso
      rw [mem_singleton_iff] at hF
      have hBC₁ : (![hi 0, y + 1] : LatticeSite 2) ∈ BC :=
        ⟨vec_mem_boxBoundary_iff.2 (by omega), by rw [hcpos], by rw [hcpos]; omega⟩
      have hBC₂ : (![hi 0, y + 2] : LatticeSite 2) ∈ BC :=
        ⟨vec_mem_boxBoundary_iff.2 (by omega), by rw [perimeterPos_vec_hi]; omega,
          by rw [perimeterPos_vec_hi]; omega⟩
      rcases Sym2.eq_iff.1 hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp ((hP'BC _ hp₁ hBC₁).trans (hP'BC _ hp₂ hBC₂).symm)
      · exact hp ((hP'BC _ hp₁ hBC₂).trans (hP'BC _ hp₂ hBC₁).symm)
  -- `P'` avoids `τ₂` after `x`
  have hP'τ₂ : ∀ w ∈ P'.support, w ∉ τ₂.support.tail := by
    intro w hw
    by_cases hwa : w = a
    · subst hwa
      exact (hP'e _ (SimpleGraph.Walk.mk_start_snd_mem_edges hP'n)).2.2 _ (Sym2.mem_mk_left _ _)
    · have hn : ¬(P'.takeUntil w hw).Nil := fun hn => hwa hn.eq.symm
      exact (hP'e _ (P'.edges_takeUntil_subset_edges hw
        (SimpleGraph.Walk.mk_penultimate_end_mem_edges hn))).2.2 _ (Sym2.mem_mk_right _ _)
  have hτsplit : ∀ w ∈ τ.support, w ∈ τ₁.support ∨ w ∈ τ₂.support.tail := by
    intro w hw
    rw [hτapp, SimpleGraph.Walk.support_append, List.mem_append] at hw
    exact hw
  have hP'tτ : ∀ w ∈ P'.support.tail, w ∉ τ.support := fun w hw hwτ => by
    rcases hτsplit w hwτ with h | h
    · exact hP' w hw (Or.inl h)
    · exact hP'τ₂ w (List.mem_of_mem_tail hw) h
  have hbB := hbBC.1
  have hbB' := mem_boxBoundary_two_iff.1 hbB
  by_cases hax : a = x
  · subst hax
    refine ⟨b, P', hbB, ?_, hP'S, hP'tτ, fun w hw hwb => ?_, fun e he =>
      ⟨(hP'e e he).1, (hP'e e he).2.1⟩⟩
    · obtain ⟨-, hb₁, hb₂⟩ := hbBC
      unfold perimeterPos at hb₁ hb₂
      split_ifs at hb₁ hb₂ <;> omega
    · have hwR := hP'S w (List.mem_of_mem_tail hw)
      by_contra hwI
      have hwB : w ∈ boxBoundary lo hi := by
        rw [boxBoundary_eq_Icc_diff_Icc]
        exact ⟨hwR, hwI⟩
      have hpw := hpos w hwB
      rcases (show perimeterPos lo hi w < hi 0 - lo 0 + (y + 1 - lo 1) ∨
          perimeterPos lo hi tₙ ≤ perimeterPos lo hi w ∨
          (hi 0 - lo 0 + (y + 1 - lo 1) ≤ perimeterPos lo hi w ∧
            perimeterPos lo hi w < perimeterPos lo hi tₙ) by omega) with h | h | h
      · exact hP' w hw (Or.inr ⟨hwB, Or.inl h⟩)
      · exact hP' w hw (Or.inr ⟨hwB, Or.inr h⟩)
      · exact hwb (hP'BC w (List.mem_of_mem_tail hw) ⟨hwB, h⟩)
  exfalso
  have haτ₂ : a ∉ τ₂.support := by
    intro h
    rcases (SimpleGraph.Walk.mem_support_iff τ₂).1 h with h | h
    · exact hax h
    · exact hP'τ₂ a P'.start_mem_support h
  have hP'τ₂' : ∀ w ∈ P'.support, w ∉ τ₂.support := by
    intro w hw h
    rcases (SimpleGraph.Walk.mem_support_iff P').1 hw with rfl | hw'
    · exact haτ₂ h
    · rcases (SimpleGraph.Walk.mem_support_iff τ₂).1 h with rfl | h'
      · exact hP' _ hw' (Or.inl hxS)
      · exact hP'τ₂ w hw h'
  have hbpos : perimeterPos lo hi ![hi 0, y] < perimeterPos lo hi b := by
    rw [perimeterPos_vec_hi]
    exact lt_of_lt_of_le (by omega) hbBC.2.1
  by_cases haτ₁ : a ∈ τ₁.support
  · -- `a` on `τ₁`: the walk along `τ₁` to `a`, then `P'`
    have hτ₁p : τ₁.IsPath := hτp.of_append_left
    have hxt : x ∉ (τ₁.takeUntil a haτ₁).support :=
      end_notMem_support_takeUntil_of_isPath hτ₁p haτ₁ hax
    refine false_of_walk_of_walk h₀ h₁ τ₂ (fun w hw => hτ w (hτ₂S w hw)) htₙ hy γ hh hγ hγζ
      ((τ₁.takeUntil a haτ₁).append P') (fun w hw => ?_) (fun e he => ?_) (fun w hw hwτ => ?_)
      ht₀B hbB ?_ hbpos hbBC.2.2
    · rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · exact (hτ w (hτ₁S w (τ₁.support_takeUntil_subset_support haτ₁ hw))).1
      · exact hP'S w hw
    · rw [SimpleGraph.Walk.edges_append, List.mem_append] at he
      rcases he with he | he
      · exact hτζ e (by
          rw [hτapp, SimpleGraph.Walk.edges_append]
          exact List.mem_append_left _ (τ₁.edges_takeUntil_subset_edges haτ₁ he))
      · exact (hP'e e he).1
    · rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · have hw₁ := τ₁.support_takeUntil_subset_support haτ₁ hw
        rcases (SimpleGraph.Walk.mem_support_iff τ₂).1 hwτ with rfl | h'
        · exact hxt hw
        · exact notMem_tail_support_of_isPath_append hτp hw₁ h'
      · exact hP'τ₂' w hw hwτ
    · rw [hp₀, perimeterPos_vec_hi]
      omega
  rcases haS₀ with haτ₁' | ⟨haB, haA | haD⟩
  · exact haτ₁ haτ₁'
  · -- `a` on the arc `A`
    refine false_of_walk_of_walk h₀ h₁ τ₂ (fun w hw => hτ w (hτ₂S w hw)) htₙ hy γ hh hγ hγζ P'
      hP'S (fun e he => (hP'e e he).1) hP'τ₂' haB hbB ?_ hbpos hbBC.2.2
    rw [perimeterPos_vec_hi]
    omega
  · -- `a` on the arc `D`: `P'` and `τ` have interlaced ends
    have hat : a ≠ tₙ := fun h => hP'τ₂ a P'.start_mem_support (h ▸ htₙt)
    have haD' : perimeterPos lo hi tₙ < perimeterPos lo hi a :=
      lt_of_le_of_ne haD fun h => hat (perimeterPos_injOn lo hi haB htₙB h.symm)
    obtain ⟨w, hwτ, hwP⟩ := exists_mem_support_of_interlaced τ P'.reverse
      (fun w hw => (hτ w hw).1) (fun w hw => hP'S w (by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw; exact hw)) ht₀B htₙB hbB
      haB (Or.inl ⟨by rw [hp₀]; exact lt_of_lt_of_le (by omega) hbBC.2.1, hbBC.2.2,
        Or.inr haD'⟩)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwP
    rcases (SimpleGraph.Walk.mem_support_iff P').1 hwP with rfl | hw'
    · rcases hτsplit w hwτ with h | h
      · exact haτ₁ h
      · exact hP'τ₂ w hwP h
    · exact hP'tτ w hw' hwτ

/-- **The dual arm into the explored cluster.** If the explored cluster avoids the right column of
the dual box, a face of the cluster at a point `x` of the interior of the box starts a dual arm of
`ζ` from `x` through faces of the cluster, landing in the left column. -/
theorem exists_isDualArm_of_mem_cluster (h₁ : lo 1 < hi 1) (hle : lo 0 ≤ hi 0)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 ≠ hi 0) {x f : LatticeSite 2}
    (hx : x ∈ Icc (lo + 1) (hi - 1)) (hf : f ∈ cluster ζ' ![lo 0 - 1, lo 1])
    (hfx : f ∈ Icc (x - 1) x) :
    ∃ c d, ∃ δ : (zdGraph 2).Walk c d, IsDualArm ζ x 0 lo hi δ ∧ ¬δ.Nil ∧
      c ∈ Icc lo (hi - 1) ∧ (∀ g ∈ δ.support, g ∈ cluster ζ' ![lo 0 - 1, lo 1]) ∧
      d 0 = lo 0 - 1 ∧ lo 1 ≤ d 1 ∧ d 1 ≤ hi 1 - 1 := by
  obtain ⟨d, q, hd0, hd1, hd1', hqC, hqI, hqe⟩ := exists_walk_left_of_mem_cluster h₁ hle hζ' hr hf
  have hdx : d ∉ Icc (x - 1) x := by
    rw [mem_Icc_two_iff] at hx ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at hx ⊢
    omega
  have hdo : d ∉ Icc lo (hi - 1) := by
    rw [mem_Icc_two_iff]
    simp only [Pi.sub_apply, Pi.one_apply]
    omega
  obtain ⟨c, δ, hδ, hδn, hcI, -, hδq⟩ := exists_isDualArm_of_walk_of_mem_Icc q hfx hqI
    (fun e he => (hqe e he).1) hdo hdx
  exact ⟨c, d, δ, hδ, hδn, hcI, fun g hg => hqC g (hδq g hg), hd0, hd1, hd1'⟩

/-- **The frontier meets a face reached from the seeds.** Let `τ` be a walk of the box from its
bottom side to its top side along edges open in `ζ`, and let the explored cluster stay two columns
away from the right side. If the strip of faces between the rows `y₁` and `y₂` of the dual box is
crossed from left to right by dual edges open once the edges with a face in the cluster are
closed, some face at a vertex of `τ` starts a walk to a face `(hi₀, y)` of the right column,
`y₁ ≤ y ≤ y₂`, through faces inside the box and outside the cluster, crossing edges closed in
`ζ`. The theorem has more than ten hypotheses because it spells out the explored cluster and the
frontier. -/
theorem exists_walk_of_mem_crossing (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 + 1 < hi 0) {t₀ tₙ : LatticeSite 2}
    (τ : (zdGraph 2).Walk t₀ tₙ) (hτ : ∀ v ∈ τ.support, v ∈ Icc lo hi) (ht₀ : t₀ 1 = lo 1)
    (htₙ : tₙ 1 = hi 1) (hτζ : ∀ e ∈ τ.edges, e ∈ ζ) {y₁ y₂ : ℤ} (hy₁ : lo 1 ≤ y₁)
    (hy₂ : y₂ ≤ hi 1 - 1)
    (hU : dualConfig (ζ \ {e | e ∈ (zdGraph 2).edgeSet ∧
        ∃ f ∈ dualEdge e, f ∈ cluster ζ' ![lo 0 - 1, lo 1]}) ∈
      crossing 0 ![lo 0 - 1, y₁] ![hi 0, y₂]) :
    ∃ v ∈ τ.support, ∃ h ∈ Icc (v - 1) v, ∃ y, y₁ ≤ y ∧ y ≤ y₂ ∧
      ∃ γ : (zdGraph 2).Walk h ![hi 0, y], (∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1)) ∧
        (∀ e ∈ γ.edges, e ∈ dualConfig ζ) ∧
        ∀ f ∈ γ.support, f ∉ cluster ζ' ![lo 0 - 1, lo 1] := by
  set C := cluster ζ' ![lo 0 - 1, lo 1] with hC
  have hr' : ∀ f ∈ C, f 0 ≠ hi 0 := fun f hf => by have := hr f hf; omega
  obtain ⟨a, ha, ha0, b, hb, hb0, hab⟩ := hU
  simp only [Matrix.cons_val_zero] at ha0 hb0
  have ha' := mem_Icc_two_iff.1 ha
  have hb' := mem_Icc_two_iff.1 hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha' hb'
  obtain ⟨p, hpS, hpE⟩ := exists_walk_of_mem_localConn hab
  have haC : a ∈ C := by
    rw [eq_vec_two_iff.2 ⟨ha0, rfl⟩]
    exact mem_exploredCluster_of_leftColumn hζ' _ (by omega) (by omega)
  have hbC : b ∉ C := fun h => hr' b h hb0
  -- the last explored face of the crossing
  obtain ⟨c, hcC, q, s, hqs, hs⟩ := SimpleGraph.Walk.exists_append_eq_of_exists_mem (S := C) p
    ⟨a, p.start_mem_support, haC⟩
  have hcb : c ≠ b := fun h => hbC (h ▸ hcC)
  obtain ⟨g, hcg, s', rfl⟩ := s.exists_eq_cons_of_ne hcb
  have hs'C : ∀ w ∈ s'.support, w ∉ C := fun w hw => hs w (by simpa using hw)
  have hsp : ∀ w ∈ s'.support, w ∈ p.support := fun w hw => by
    rw [← hqs]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inr (by simp [hw]))
  have hse : ∀ e ∈ s'.edges, e ∈ p.edges := fun e he => by
    rw [← hqs, SimpleGraph.Walk.edges_append]
    exact List.mem_append_right _ (by simp [he])
  have hcp : c ∈ p.support := by
    rw [← hqs]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inl q.end_mem_support)
  -- its successor `g` is inside the box
  have hgC := hs'C g s'.start_mem_support
  have hgR := mem_Icc_two_iff.1 (hpS g (hsp g s'.start_mem_support))
  have hcR := mem_Icc_two_iff.1 (hpS c hcp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hgR hcR
  have hcr := hr c hcC
  have hcg' := (zdGraph_two_adj_iff c g).1 hcg
  have hg0 : g 0 ≠ lo 0 - 1 := fun h => hgC (by
    rw [eq_vec_two_iff.2 ⟨h, rfl⟩]
    exact mem_exploredCluster_of_leftColumn hζ' _ (by omega) (by omega))
  have hgI : g ∈ Icc lo (hi - 1) := by
    rw [mem_Icc_two_iff]
    simp only [Pi.sub_apply, Pi.one_apply]
    omega
  -- the walk from `g` to its first face outside the box
  obtain ⟨σ, r, r', hrr', hσ, hr₁⟩ := SimpleGraph.Walk.exists_append_eq_of_notMem
    (T := Icc lo (hi - 1)) s' (by
      rw [mem_Icc_two_iff]
      simp only [Pi.sub_apply, Pi.one_apply]
      omega)
  have hrs : ∀ w ∈ r.support, w ∈ s'.support := fun w hw => by
    rw [← hrr']
    exact (SimpleGraph.Walk.mem_support_append_iff r r').2 (Or.inl hw)
  have hre : ∀ e ∈ r.edges, e ∈ s'.edges := fun e he => by
    rw [← hrr', SimpleGraph.Walk.edges_append]
    exact List.mem_append_left _ he
  have hσC := hs'C σ (hrs σ r.end_mem_support)
  have hσR := mem_Icc_two_iff.1 (hpS σ (hsp σ (hrs σ r.end_mem_support)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hσR
  have hσ0 : σ 0 ≠ lo 0 - 1 := fun h => hσC (by
    rw [eq_vec_two_iff.2 ⟨h, rfl⟩]
    exact mem_exploredCluster_of_leftColumn hζ' _ (by omega) (by omega))
  rw [mem_Icc_two_iff] at hσ
  simp only [Pi.sub_apply, Pi.one_apply] at hσ
  have hσ' : σ = ![hi 0, σ 1] := eq_vec_two_iff.2 ⟨by omega, rfl⟩
  -- the edges of `r` are closed
  have hrζ : ∀ e ∈ r.edges, e ∈ dualConfig ζ := by
    intro e he
    have heD := hpE e (hse e (hre e he))
    obtain ⟨e', he', hζe', hee'⟩ := (mem_dualConfig_iff' _ e).1 heD
    rw [← hee', dualEdge_mem_dualConfig_iff he']
    intro hζ
    refine hζe' ⟨hζ, fun ⟨he'E, k, hk, hkC⟩ => ?_⟩
    rw [hee'] at hk
    exact hs'C k (hrs k (mem_support_of_mem_edge r he hk)) hkC
  -- the edge between `c` and `g` is on `τ`
  obtain ⟨e, he, hee⟩ := exists_dualEdge_eq (show s(c, g) ∈ (zdGraph 2).edgeSet from hcg)
  have heR : ∀ v ∈ e, v ∈ Icc lo hi := fun v hv =>
    mem_Icc_of_mem_Icc_sub_one hgI (mem_Icc_of_mem_dualEdge he hv (by
      rw [hee]
      exact Sym2.mem_mk_right _ _))
  have heτ := mem_edges_of_mem_cluster_of_localConn h₀ h₁ hζ' hr' τ hτ ht₀ htₙ hτζ he heR
    (f := c) (g := g) (by rw [hee]; exact Sym2.mem_mk_left _ _)
    (by rw [hee]; exact Sym2.mem_mk_right _ _) hcC hgC (y' := σ 1) ⟨by omega, by omega⟩ (by
      rw [← hσ']
      refine dualConfig_inter_image_mem_localConn_of_forall_mem_edges r (fun w hw => ?_)
        fun E hE => ?_
      · have := mem_Icc_two_iff.1 (hpS w (hsp w (hrs w hw)))
        rw [mem_Icc_two_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
          Pi.one_apply] at this ⊢
        omega
      · obtain ⟨E', hE', hζE', hEE'⟩ := (mem_dualConfig_iff' _ E).1 (hrζ E hE)
        refine ⟨by rw [← hEE', dualEdge_mem_dualConfig_iff hE']; exact fun h => hζE' (hτζ E' h),
          E', ⟨hE', fun v hv => ?_⟩, hEE'⟩
        obtain ⟨k, hkE, hkt⟩ : ∃ k ∈ E, k ∈ r.support.dropLast := by
          obtain ⟨k₁, k₂, rfl, hk, hk₁, hk₂⟩ := exists_ne_of_mem_edges r hE
          by_cases h₁ : k₁ = σ
          · exact ⟨k₂, Sym2.mem_mk_right _ _, SimpleGraph.Walk.mem_dropLast_support_of_ne hk₂
              fun h₂ => hk (h₁.trans h₂.symm)⟩
          · exact ⟨k₁, Sym2.mem_mk_left _ _, SimpleGraph.Walk.mem_dropLast_support_of_ne hk₁ h₁⟩
        exact mem_Icc_of_mem_Icc_sub_one (hr₁ k hkt)
          (mem_Icc_of_mem_dualEdge hE' hv (by rw [hEE']; exact hkE)))
  obtain ⟨v, hve⟩ : ∃ v, v ∈ e := by
    induction e using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left _ _⟩
  have hvg := mem_Icc_of_mem_dualEdge he hve (by rw [hee]; exact Sym2.mem_mk_right _ _)
  refine ⟨v, mem_support_of_mem_edge τ heτ hve, g, ?_, σ 1, by omega, by omega,
    r.copy rfl hσ', fun w hw => ?_, fun E hE => ?_, fun w hw => ?_⟩
  · rw [mem_Icc_two_iff] at hvg ⊢
    simp only [Pi.add_apply, Pi.one_apply, Pi.sub_apply] at hvg ⊢
    omega
  · rw [SimpleGraph.Walk.support_copy] at hw
    exact hr₁ w hw
  · rw [SimpleGraph.Walk.edges_copy] at hE
    exact hrζ E hE
  · rw [SimpleGraph.Walk.support_copy] at hw
    exact hs'C w (hrs w hw)

end Explored

end PercLib.Models.Planar
