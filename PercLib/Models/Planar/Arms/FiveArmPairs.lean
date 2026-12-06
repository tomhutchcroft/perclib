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

public import PercLib.Models.Planar.Arms.FiveArmTopology

/-!
# Two five-arm points never touch the same pair of dual clusters

A **five-arm point** of a box `Icc lo hi` is a point `x` with five disjoint arms to the boundary of
the box, with colours `(open, dual, open, open, dual)` (`![true, false, true, true, false]`),
landing in counterclockwise order: the data of a member of
`multiArmEventTo ![true, false, true, true, false] x 0 lo hi J I`. Its dual arms `1` and `4` start
at faces at `x`. Faces are **dual-joined in the box** when a dual path of `dualConfig ω` crossing
only edges of the box joins them inside `Icc (lo - 1) hi`
(`dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
localConn (Icc (lo - 1) hi) f g`).

* **The dual arms of one five-arm point are not dual-joined in the box**: the open arms `0` and `2`
  form an open path through `x` with the landing point of arm `1` on one side and that of arm `4`
  on the other.
* **Two five-arm points `x`, `y` of one box whose first dual arms are dual-joined in the box, and
  whose second dual arms are dual-joined in the box, are equal.** Write `L i`, `L' i` for the
  landing positions of the arms of `x` and `y`. Dual arms with dual-joined first faces land on the
  same side of every open path of the box (`sbtw_landingPos_iff_of_isOpenArm`). With the open arms
  `0, 2` and `0, 3` of `x`, this puts `L' 1` between `L 0` and `L 2` and `L' 4` between `L 3` and
  `L 0`, so that `L 2` and `L 3` lie between `L' 1` and `L' 4`. Closing the four edges at `x`
  joins the four faces at `x`, hence the two dual arms of `y`; so the open paths made of the arms
  `0, 2` and `0, 3` of `y` both meet `x`, and since the arms `2` and `3` of `y` meet only at `y`,
  `x` lies on the arm `0` of `y`. One of the arms `2`, `3` of `x`, say `k`, avoids
  `y`. Closing the edges at `y` joins the two dual arms of `y`, and the open path made of the arm
  `k` of `x` (reversed) and of the arm `0` of `y` after `x` avoids `y`; so `L' 1` and `L' 4` lie
  on the same side of `L k` and `L' 0`. But `L k` lies between `L' 1` and `L' 4` and `L' 0`
  between `L' 4` and `L' 1`: a contradiction.

This is the topological input of the bound by `K²` on the number of five-arm points of a box,
with `K` the number of dual clusters crossing an annulus.

## Main results

* `dualConfig_inter_notMem_localConn_of_sbtw`: two dual arms from a point landing on either side of
  two open arms from that point are not dual-joined in the box.
* `dualConfig_inter_notMem_localConn_of_isArm_five`: the dual arms of a five-arm point are not
  dual-joined in the box.
* `mem_support_of_isArm_five_of_mem_localConn`: if closing the edges at `x ≠ y` joins the dual
  arms of a five-arm point `y`, then `x` lies on the arm `0` of `y`.
* `eq_of_isArm_five_of_mem_localConn`: two five-arm points whose first dual arms, and whose
  second dual arms, are dual-joined in the box are equal.

## Implementation notes

* The hypotheses about the arms of a five-arm point are exactly those obtained by unpacking
  `multiArmEventTo ![true, false, true, true, false] x 0 lo hi J I`, without the windows. They
  force `x` into the interior `Icc (lo + 1) (hi - 1)` of the box (`mem_Icc_of_isArm_five`): from
  a point outside it every open arm has length zero, and the open arms could not land in strict
  counterclockwise order.
* The joinedness hypotheses are about the first faces of the dual arms; by
  `IsDualArm.mem_localConn` every face of a dual arm is dual-joined in the box to its first face,
  so any faces of the dual arms may be used instead.
-/

@[expose] public section

open Set PercLib.Percolation.Bond PercLib.Models.Site

namespace PercLib.Models.Planar

variable {lo hi : LatticeSite 2}

/-- **Two dual arms on either side of two open arms are not dual-joined.** Let `γ₁`, `γ₂` be open
arms of `η` and `δ₁`, `δ₂` dual arms of `η` from a point `z` of the interior of the box. If the
landing position of `δ₁` lies strictly between those of `γ₁` and `γ₂` counterclockwise and that
of `δ₂` strictly between those of `γ₂` and `γ₁`, the first faces of `δ₁` and `δ₂` are not
dual-joined in the box. -/
theorem dualConfig_inter_notMem_localConn_of_sbtw {η : Config (LatticeSite 2)}
    {z : LatticeSite 2} (hz : z ∈ Icc (lo + 1) (hi - 1)) {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : LatticeSite 2}
    {γ₁ : (zdGraph 2).Walk a₁ b₁} {γ₂ : (zdGraph 2).Walk a₂ b₂} {δ₁ : (zdGraph 2).Walk c₁ d₁}
    {δ₂ : (zdGraph 2).Walk c₂ d₂} (hγ₁ : IsOpenArm η z 0 lo hi γ₁)
    (hγ₂ : IsOpenArm η z 0 lo hi γ₂) (hδ₁ : IsDualArm η z 0 lo hi δ₁)
    (hδ₂ : IsDualArm η z 0 lo hi δ₂)
    (h₁ : sbtw (landingPos lo hi true γ₁) (landingPos lo hi false δ₁) (landingPos lo hi true γ₂))
    (h₂ : sbtw (landingPos lo hi true γ₁) (landingPos lo hi true γ₂)
      (landingPos lo hi false δ₂)) :
    dualConfig η ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∉
      localConn (Icc (lo - 1) hi) c₁ c₂ := by
  intro h
  have hB : Icc (z - ((0 : ℕ) : LatticeSite 2)) (z + ((0 : ℕ) : LatticeSite 2)) ⊆
      Icc (lo + 1) (hi - 1) := by
    simpa using hz
  have h₃ := (sbtw_landingPos_iff_of_isOpenArm hz hγ₁ hγ₂ hδ₁ (hδ₁.not_nil hB) hδ₂
    (hδ₂.not_nil hB) h).1 h₁
  rw [Int.sbtw_iff] at h₂ h₃
  omega

/-- **A five-arm point lies in the interior of the box.** From a point outside the interior every
open arm has length zero, and the open arms `0`, `2`, `3` could not land in strict
counterclockwise order. -/
theorem mem_Icc_of_isArm_five {ω : Config (LatticeSite 2)} {x : LatticeSite 2}
    {a b : Fin 5 → LatticeSite 2} {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    (hγ : ∀ i, IsArm ω (![true, false, true, true, false] i) x 0 lo hi (γ i))
    (ho : ∀ i k l, i < k → k < l →
      sbtw (landingPos lo hi (![true, false, true, true, false] i) (γ i))
        (landingPos lo hi (![true, false, true, true, false] k) (γ k))
        (landingPos lo hi (![true, false, true, true, false] l) (γ l))) :
    x ∈ Icc (lo + 1) (hi - 1) := by
  have h0 : IsOpenArm ω x 0 lo hi (γ 0) := hγ 0
  have h2 : IsOpenArm ω x 0 lo hi (γ 2) := hγ 2
  have o023 : sbtw (landingPos lo hi true (γ 0)) (landingPos lo hi true (γ 2))
      (landingPos lo hi true (γ 3)) := ho 0 2 3 (by decide) (by decide)
  refine h0.mem_Icc_of_landingPos_ne h2 fun he => ?_
  rw [Int.sbtw_iff] at o023
  omega

/-- **The dual arms of a five-arm point are not dual-joined in the box.** For five arms from `x` to
the boundary of `Icc lo hi` with colours `(open, dual, open, open, dual)`, landing in
counterclockwise order, the first faces of the dual arms `1` and `4` are not dual-joined in the
box: the open arms `0` and `2` form an open path through `x`, with the landing point of the arm
`1` on one side and that of the arm `4` on the other. -/
theorem dualConfig_inter_notMem_localConn_of_isArm_five {ω : Config (LatticeSite 2)}
    {x : LatticeSite 2} {a b : Fin 5 → LatticeSite 2} {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    (hγ : ∀ i, IsArm ω (![true, false, true, true, false] i) x 0 lo hi (γ i))
    (ho : ∀ i k l, i < k → k < l →
      sbtw (landingPos lo hi (![true, false, true, true, false] i) (γ i))
        (landingPos lo hi (![true, false, true, true, false] k) (γ k))
        (landingPos lo hi (![true, false, true, true, false] l) (γ l))) :
    dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∉
      localConn (Icc (lo - 1) hi) (a 1) (a 4) :=
  dualConfig_inter_notMem_localConn_of_sbtw (mem_Icc_of_isArm_five hγ ho) (hγ 0) (hγ 2) (hγ 1)
    (hγ 4) (ho 0 1 2 (by decide) (by decide)) (ho 0 2 4 (by decide) (by decide))

/-- **Closing the edges at a point that joins the dual arms of a five-arm point.** Let `y` be a
five-arm point of the box (arms `γ`), and `x ≠ y`. If, with the edges at `x` closed, the first
faces of the dual arms `1` and `4` of `y` are dual-joined in the box, then `x` lies on the arm `0`
of `y`. Otherwise one of the open paths made of the arms `0, 2` or `0, 3` of `y` would avoid `x`
and separate the two dual arms; and `x` cannot lie on both arms `2` and `3`, which meet only at
`y`. -/
theorem mem_support_of_isArm_five_of_mem_localConn {ω : Config (LatticeSite 2)}
    {x y : LatticeSite 2} {a b : Fin 5 → LatticeSite 2} {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    (hγ : ∀ i, IsArm ω (![true, false, true, true, false] i) y 0 lo hi (γ i))
    (hd : ArmsDisjoint ![true, false, true, true, false] γ)
    (ho : ∀ i k l, i < k → k < l →
      sbtw (landingPos lo hi (![true, false, true, true, false] i) (γ i))
        (landingPos lo hi (![true, false, true, true, false] k) (γ k))
        (landingPos lo hi (![true, false, true, true, false] l) (γ l))) (hxy : x ≠ y)
    (h : dualConfig (ω \ {e | x ∈ e}) ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) (a 1) (a 4)) :
    x ∈ (γ 0).support := by
  have hy := mem_Icc_of_isArm_five hγ ho
  have h0 : IsOpenArm ω y 0 lo hi (γ 0) := hγ 0
  have h1 : IsDualArm ω y 0 lo hi (γ 1) := hγ 1
  have h2 : IsOpenArm ω y 0 lo hi (γ 2) := hγ 2
  have h3 : IsOpenArm ω y 0 lo hi (γ 3) := hγ 3
  have h4 : IsDualArm ω y 0 lo hi (γ 4) := hγ 4
  -- an open arm of `y` separating the dual arms, together with the arm `0`, meets `x`
  have key : ∀ {c d : LatticeSite 2} {δ : (zdGraph 2).Walk c d}, IsOpenArm ω y 0 lo hi δ →
      sbtw (landingPos lo hi true (γ 0)) (landingPos lo hi false (γ 1))
        (landingPos lo hi true δ) →
      sbtw (landingPos lo hi true (γ 0)) (landingPos lo hi true δ)
        (landingPos lo hi false (γ 4)) →
      x ∈ (γ 0).support ∨ x ∈ δ.support := by
    intro c d δ hδ o₁ o₂
    by_contra hc
    rw [not_or] at hc
    exact dualConfig_inter_notMem_localConn_of_sbtw hy (h0.sdiff_setOf_mem hc.1)
      (hδ.sdiff_setOf_mem hc.2) (h1.of_subset sdiff_subset) (h4.of_subset sdiff_subset) o₁ o₂ h
  rcases key h2 (ho 0 1 2 (by decide) (by decide)) (ho 0 2 4 (by decide) (by decide)) with
    hx0 | hx2
  · exact hx0
  rcases key h3 (ho 0 1 3 (by decide) (by decide)) (ho 0 3 4 (by decide) (by decide)) with
    hx0 | hx3
  · exact hx0
  -- `x` lies on the arms `2` and `3`, which meet only at `y`
  exfalso
  have ha2 : a 2 = y := by simpa using h2.isCrossing.start_mem
  refine hd.1 2 3 (by decide) rfl rfl x ?_ hx3
  rcases (SimpleGraph.Walk.mem_support_iff _).1 hx2 with he | he
  · exact absurd (he.trans ha2) hxy
  · exact he

/-- **Two five-arm points touching the same ordered pair of dual clusters are equal.** Let `x` and
`y` be five-arm points of the box `Icc lo hi` for one configuration: each has five disjoint arms
(`γ`, `γ'`) to the boundary of the box with colours `(open, dual, open, open, dual)`, landing in
counterclockwise order (the data of `multiArmEventTo ![true, false, true, true, false] x 0 lo hi J
I`, without the windows). If the first faces of the dual arms `1` of `x` and `y` are dual-joined
in the box, and the first faces of their dual arms `4` are dual-joined in the box, then
`x = y`. -/
theorem eq_of_isArm_five_of_mem_localConn {ω : Config (LatticeSite 2)} {x y : LatticeSite 2}
    {a b a' b' : Fin 5 → LatticeSite 2} {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    {γ' : ∀ i, (zdGraph 2).Walk (a' i) (b' i)}
    (hγ : ∀ i, IsArm ω (![true, false, true, true, false] i) x 0 lo hi (γ i))
    (hd : ArmsDisjoint ![true, false, true, true, false] γ)
    (ho : ∀ i k l, i < k → k < l →
      sbtw (landingPos lo hi (![true, false, true, true, false] i) (γ i))
        (landingPos lo hi (![true, false, true, true, false] k) (γ k))
        (landingPos lo hi (![true, false, true, true, false] l) (γ l)))
    (hγ' : ∀ i, IsArm ω (![true, false, true, true, false] i) y 0 lo hi (γ' i))
    (hd' : ArmsDisjoint ![true, false, true, true, false] γ')
    (ho' : ∀ i k l, i < k → k < l →
      sbtw (landingPos lo hi (![true, false, true, true, false] i) (γ' i))
        (landingPos lo hi (![true, false, true, true, false] k) (γ' k))
        (landingPos lo hi (![true, false, true, true, false] l) (γ' l)))
    (h₁ : dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) (a 1) (a' 1))
    (h₄ : dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) (a 4) (a' 4)) :
    x = y := by
  by_contra hxy
  have hx := mem_Icc_of_isArm_five hγ ho
  have hy := mem_Icc_of_isArm_five hγ' ho'
  have hBx : Icc (x - ((0 : ℕ) : LatticeSite 2)) (x + ((0 : ℕ) : LatticeSite 2)) ⊆
      Icc (lo + 1) (hi - 1) := by
    simpa using hx
  have hBy : Icc (y - ((0 : ℕ) : LatticeSite 2)) (y + ((0 : ℕ) : LatticeSite 2)) ⊆
      Icc (lo + 1) (hi - 1) := by
    simpa using hy
  have hpos : lo 0 < hi 0 ∧ lo 1 < hi 1 := by
    have hx' := hx
    rw [mem_Icc_two_iff] at hx'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at hx'
    omega
  have h0 : IsOpenArm ω x 0 lo hi (γ 0) := hγ 0
  have h1 : IsDualArm ω x 0 lo hi (γ 1) := hγ 1
  have h2 : IsOpenArm ω x 0 lo hi (γ 2) := hγ 2
  have h3 : IsOpenArm ω x 0 lo hi (γ 3) := hγ 3
  have h4 : IsDualArm ω x 0 lo hi (γ 4) := hγ 4
  have h0' : IsOpenArm ω y 0 lo hi (γ' 0) := hγ' 0
  have h1' : IsDualArm ω y 0 lo hi (γ' 1) := hγ' 1
  have h4' : IsDualArm ω y 0 lo hi (γ' 4) := hγ' 4
  have hn1' := h1'.not_nil hBy
  have hn4' := h4'.not_nil hBy
  -- the dual arms `1` and `4` of `y` land between the arms `0, 2` and `3, 0` of `x`
  have o012 : sbtw (landingPos lo hi true (γ 0)) (landingPos lo hi false (γ 1))
      (landingPos lo hi true (γ 2)) := ho 0 1 2 (by decide) (by decide)
  have o023 : sbtw (landingPos lo hi true (γ 0)) (landingPos lo hi true (γ 2))
      (landingPos lo hi true (γ 3)) := ho 0 2 3 (by decide) (by decide)
  have o034 : sbtw (landingPos lo hi true (γ 0)) (landingPos lo hi true (γ 3))
      (landingPos lo hi false (γ 4)) := ho 0 3 4 (by decide) (by decide)
  have s₁ := (sbtw_landingPos_iff_of_isOpenArm hx h0 h2 h1 (h1.not_nil hBx) h1' hn1' h₁).1 o012
  have s₄ : ¬sbtw (landingPos lo hi true (γ 0)) (landingPos lo hi false (γ' 4))
      (landingPos lo hi true (γ 3)) := fun hs => by
    have h₃ := (sbtw_landingPos_iff_of_isOpenArm hx h0 h3 h4 (h4.not_nil hBx) h4' hn4' h₄).2 hs
    rw [Int.sbtw_iff] at h₃ o034
    omega
  have n₀ := landingPos_false_ne_landingPos_true h4' hn4' h0 (h0.not_nil hBx)
  have n₃ := landingPos_false_ne_landingPos_true h4' hn4' h3 (h3.not_nil hBx)
  have s₂ : sbtw (landingPos lo hi false (γ' 1)) (landingPos lo hi true (γ 2))
      (landingPos lo hi false (γ' 4)) := by
    rw [Int.sbtw_iff] at s₁ s₄ o023 ⊢
    omega
  have s₃ : sbtw (landingPos lo hi false (γ' 1)) (landingPos lo hi true (γ 3))
      (landingPos lo hi false (γ' 4)) := by
    rw [Int.sbtw_iff] at s₁ s₄ o023 ⊢
    omega
  -- closing the edges at `x` joins the dual arms of `y`, so `x` lies on the arm `0` of `y`
  have hf1 : a 1 ∈ Icc (x - 1) x := by simpa using h1.isCrossing.start_mem
  have hf4 : a 4 ∈ Icc (x - 1) x := by simpa using h4.isCrossing.start_mem
  have hmono : dualConfig ω ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ⊆
      dualConfig (ω \ {e | x ∈ e}) ∩
        dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} :=
    inter_subset_inter_left _ (dualConfig_anti sdiff_subset)
  have hconn : dualConfig (ω \ {e | x ∈ e}) ∩
      dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi} ∈
      localConn (Icc (lo - 1) hi) (a' 1) (a' 4) := by
    have c₁ := localConn_mono hmono h₁
    rw [localConn_comm] at c₁
    exact localConn_trans c₁ (localConn_trans
      (dualConfig_inter_mem_localConn_of_forall_notMem (η := ω \ {e | x ∈ e}) hx
        (fun e he => he.2) hf1 hf4)
      (localConn_mono hmono h₄))
  have hx0 := mem_support_of_isArm_five_of_mem_localConn hγ' hd' ho' hxy hconn
  -- closing the edges at `y`, an open arm of `x` avoiding `y` followed by the arm `0` of `y`
  -- after `x` separates the dual arms of `y`
  have hf1' : a' 1 ∈ Icc (y - 1) y := by simpa using h1'.isCrossing.start_mem
  have hf4' : a' 4 ∈ Icc (y - 1) y := by simpa using h4'.isCrossing.start_mem
  have hconn' := dualConfig_inter_mem_localConn_of_forall_notMem (η := ω \ {e | y ∈ e}) hy
    (fun e he => he.2) hf1' hf4'
  have hn0' := h0'.not_nil hBy
  have hyD : y ∉ ((γ' 0).dropUntil x hx0).support := by
    intro hy'
    rcases (SimpleGraph.Walk.mem_support_iff _).1 hy' with he | he
    · exact hxy he.symm
    · refine h0'.isCrossing.notMem_of_mem_tail y ?_ (by simp)
      rw [← SimpleGraph.Walk.take_spec (γ' 0) hx0, SimpleGraph.Walk.tail_support_append]
      exact List.mem_append_right _ he
  have o'014 : sbtw (landingPos lo hi true (γ' 0)) (landingPos lo hi false (γ' 1))
      (landingPos lo hi false (γ' 4)) := ho' 0 1 4 (by decide) (by decide)
  have final : ∀ {c d : LatticeSite 2} {δ : (zdGraph 2).Walk c d}, IsOpenArm ω x 0 lo hi δ →
      y ∉ δ.support → sbtw (landingPos lo hi false (γ' 1)) (landingPos lo hi true δ)
        (landingPos lo hi false (γ' 4)) → False := by
    intro c d δ hδ hyδ hs
    have hc : c = x := by simpa using hδ.isCrossing.start_mem
    have hnδ := hδ.not_nil hBx
    let W := δ.reverse.append (((γ' 0).dropUntil x hx0).copy hc.symm rfl)
    have hWη : ∀ e ∈ W.edges, e ∈ ω \ {e | y ∈ e} := by
      intro e he
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
        SimpleGraph.Walk.edges_copy, List.mem_append, List.mem_reverse] at he
      rcases he with he | he
      · exact ⟨hδ.mem_of_mem_edges e he, fun hye => hyδ (mem_support_of_mem_edge δ he hye)⟩
      · exact ⟨h0'.mem_of_mem_edges e ((γ' 0).edges_dropUntil_subset_edges hx0 he),
          fun hye => hyD (mem_support_of_mem_edge _ he hye)⟩
    have hW : ∀ w ∈ W.support, w ∈ Icc lo hi := by
      intro w hw
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
        SimpleGraph.Walk.support_copy, List.mem_reverse] at hw
      rcases hw with hw | hw
      · exact hδ.mem_Icc hnδ hw
      · exact h0'.mem_Icc hn0' ((γ' 0).support_dropUntil_subset_support hx0 hw)
    have key := sbtw_landingPos_iff_of_mem_localConn hpos.1 hpos.2 W hWη hW
      (hδ.end_mem_boxBoundary hnδ) (h0'.end_mem_boxBoundary hn0') (h1'.of_subset sdiff_subset)
      hn1' (h4'.of_subset sdiff_subset) hn4' hconn'
    rw [landingPos_true] at hs o'014
    have t₄ : sbtw (2 * perimeterPos lo hi d) (landingPos lo hi false (γ' 4))
        (2 * perimeterPos lo hi (b' 0)) := by
      rw [Int.sbtw_iff] at hs o'014 ⊢
      omega
    have t₁ : ¬sbtw (2 * perimeterPos lo hi d) (landingPos lo hi false (γ' 1))
        (2 * perimeterPos lo hi (b' 0)) := by
      rw [Int.sbtw_iff] at hs o'014 ⊢
      omega
    exact t₁ (key.2 t₄)
  -- one of the arms `2`, `3` of `x` avoids `y`, since they meet only at `x`
  have hy23 : y ∉ (γ 2).support ∨ y ∉ (γ 3).support := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    have ha2 : a 2 = x := by simpa using h2.isCrossing.start_mem
    refine hd.1 2 3 (by decide) rfl rfl y ?_ hc.2
    rcases (SimpleGraph.Walk.mem_support_iff _).1 hc.1 with he | he
    · exact absurd (he.trans ha2).symm hxy
    · exact he
  rcases hy23 with hy2 | hy3
  · exact final h2 hy2 s₂
  · exact final h3 hy3 s₃

end PercLib.Models.Planar
