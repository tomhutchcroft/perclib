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

public import PercLib.Models.Planar.Arms.FiveArmFrontier
public import PercLib.Models.Planar.Arms.HalfPlaneThreeArms

/-!
# The five-arm lower bound: the deterministic half

Let `m ≥ 6`, `Λ = [-8m, 8m]²`, and let `D₀` be the dual cluster of the wired left column of the dual
box of `Λ` for `ω` (`Separation.lean`), with `E` the edges having a face in `D₀`. Suppose `D₀` stays
in the columns `≤ m - 1` and contains a bottom-top walk of faces in the columns `[-3m, -2m - 1]`,
that once `E` is closed the dual configuration crosses the strips of faces between the rows `-2m`
and `-m - 1` and between the rows `-4m` and `-3m - 1` from left to right, and that once `E` is
opened `ω` crosses the strip between the rows `m` and `2m` from left to right. Then some point of
`[-3m, m] × [-4m, 2m + 1]` has five arms to distance `4m`, of colours open, dual, open, open, dual
(`exists_mem_multiArmEvent_five_of_explored`). All hypotheses are properties of the set `D₀` or
crossing events of `ω` with `E` closed (decreasing) or opened (increasing), so that the
probabilistic half can condition on `D₀`.

The construction, on the frontier `τ` of `D₀` (`exists_crossing_choice_clean`), uses
`FiveArmFrontier.lean`:

* **The point.** `x` is the last vertex of `τ` at which a face starts a seed walk: a walk of faces
  outside `D₀` along closed edges to the right side between the rows `-2m` and `-m - 1`. The
  horizontal dual crossing provides one.
* **The arms.** Arm `0` follows `τ` back from `x`, arm `3` follows `τ` on from `x`, each up to its
  first boundary point; arm `1` is the seed walk started at its last face at `x`; arm `4` runs
  through `D₀` to the left column; arm `2` is the open path beyond the frontier given by quad
  duality. The open arms are disjoint since `τ` is a path and arm `2` avoids `τ` after `x`; the dual
  arms are disjoint since one lies in `D₀` and the other outside it.
* **Confinement.** Arm `1` cannot cross the open crossing of the rows `[m, 2m]` nor the walk of `D₀`
  in the columns `[-3m, -2m - 1]`, so `x₁ ≤ 2m + 1` and `x₀ ≥ -3m`; arm `2` cannot cross the dual
  crossing of the rows `[-4m, -3m - 1]`, so `x₁ ≥ -4m + 1`; and `x₀ ≤ m` since `τ` borders `D₀`.
* **Order.** Arms `1` and `2` land on the right side or right of the top end of `τ`, arm `1` first;
  arms `0` and `3` land at the ends of `τ` or on the left side, and arm `4` on the left side. The
  ring of faces around `τ` before `x` joins the first face of arm `4` to the face below the bottom
  edge right of the start of `τ`, so arm `4` lands on the same side of the rest of `τ` after the
  end of arm `3`; the ring around `τ` after `x` does the same with the face above the top edge right
  of the end of `τ`. This puts arm `4` between arms `3` and `0`, and the landing positions are in
  cyclic order. Finally the arms are stopped at distance `4m`
  (`multiArmEventTo_subset_of_le_of_le`).

## Main results

* `mem_multiArmEventTo_five_of_frontier`: five arms at the frontier, in any box.
* `exists_mem_multiArmEvent_five_of_explored`: the deterministic half of the lower bound.
-/

@[expose] public section

open Set PercLib.Percolation.Bond PercLib.Models.Site

namespace PercLib.Models.Planar

section Frontier

variable {lo hi : LatticeSite 2} {ζ ζ' : Config (LatticeSite 2)}

/-- **Five arms at the frontier.** Let `τ₁ ++ τ₂` be a path of the box from its bottom side to its
top side, meeting them only at its ends, along edges open in `ζ`, with all vertices left of the
right side, and `x`, the vertex where `τ₂` starts, a point of the interior with a face of the
explored cluster. Let `γ` be a walk of faces from a face at `x` to the seed `(hi₀, y)` through
faces inside the box and outside the cluster, crossing edges closed in `ζ`, and `P` an open path
from `x` through the interior, avoiding the frontier, to a boundary point `b` above the seed on the
right side or right of the top end of the frontier on the top side. Then `x` has five arms in the
box, open along `τ₁` back to the boundary, dual along `γ`, open along `P`, open along `τ₂`, and
dual through the cluster, in counterclockwise order. The theorem has more than ten hypotheses
because it spells out the explored cluster, the frontier and the arms. -/
theorem mem_multiArmEventTo_five_of_frontier (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (hr : ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 ≠ hi 0) {t₀ x tₙ : LatticeSite 2}
    (τ₁ : (zdGraph 2).Walk t₀ x) (τ₂ : (zdGraph 2).Walk x tₙ) (hτp : (τ₁.append τ₂).IsPath)
    (hτ : ∀ v ∈ (τ₁.append τ₂).support, v ∈ Icc lo hi ∧ v 0 < hi 0) (ht₀ : t₀ 1 = lo 1)
    (htₙ : tₙ 1 = hi 1) (hbot : ∀ v ∈ (τ₁.append τ₂).support, v 1 = lo 1 → v = t₀)
    (htop : ∀ v ∈ (τ₁.append τ₂).support, v 1 = hi 1 → v = tₙ)
    (hτζ : ∀ e ∈ (τ₁.append τ₂).edges, e ∈ ζ) (hx : x ∈ Icc (lo + 1) (hi - 1))
    {f : LatticeSite 2} (hf : f ∈ cluster ζ' ![lo 0 - 1, lo 1]) (hfx : f ∈ Icc (x - 1) x)
    {y : ℤ} (hy : lo 1 ≤ y) (hy' : y + 2 ≤ hi 1) {h : LatticeSite 2}
    (γ : (zdGraph 2).Walk h ![hi 0, y])
    (hh : h ∈ Icc (x - 1) x) (hγ : ∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1))
    (hγζ : ∀ e ∈ γ.edges, e ∈ dualConfig ζ)
    (hγC : ∀ f ∈ γ.support, f ∉ cluster ζ' ![lo 0 - 1, lo 1]) {b : LatticeSite 2}
    (P : (zdGraph 2).Walk x b) (hb : b ∈ boxBoundary lo hi)
    (hbp : (b 0 = hi 0 ∧ y + 1 ≤ b 1) ∨ (b 1 = hi 1 ∧ tₙ 0 < b 0))
    (hPτ : ∀ v ∈ P.support.tail, v ∉ (τ₁.append τ₂).support)
    (hPI : ∀ v ∈ P.support.tail, v ≠ b → v ∈ Icc (lo + 1) (hi - 1))
    (hPζ : ∀ e ∈ P.edges, e ∈ ζ) :
    ζ ∈ multiArmEventTo ![true, false, true, true, false] x 0 lo hi (fun _ => univ)
      (fun _ => univ) := by
  set C := cluster ζ' ![lo 0 - 1, lo 1] with hC
  set τ := τ₁.append τ₂ with hτapp
  have hx' := mem_Icc_two_iff.1 hx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at hx'
  have hB0 : ∀ w : LatticeSite 2, w ∈ Icc (x - ((0 : ℕ) : LatticeSite 2))
      (x + ((0 : ℕ) : LatticeSite 2)) ↔ w = x := fun w => by simp
  have hτ₁S : ∀ v ∈ τ₁.support, v ∈ τ.support := fun v hv => by
    rw [hτapp, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl hv
  have hτ₂S : ∀ v ∈ τ₂.support, v ∈ τ.support := fun v hv => by
    rw [hτapp, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr hv
  have hτ₁E : ∀ e ∈ τ₁.edges, e ∈ ζ := fun e he => hτζ e (by
    rw [hτapp, SimpleGraph.Walk.edges_append]
    exact List.mem_append_left _ he)
  have hτ₂E : ∀ e ∈ τ₂.edges, e ∈ ζ := fun e he => hτζ e (by
    rw [hτapp, SimpleGraph.Walk.edges_append]
    exact List.mem_append_right _ he)
  have hτ₁p : τ₁.IsPath := hτp.of_append_left
  have hτ₂p : τ₂.IsPath := hτp.of_append_right
  have hdisj : ∀ v ∈ τ₁.support, v ∉ τ₂.support.tail :=
    fun v hv => notMem_tail_support_of_isPath_append hτp hv
  have htₙR := hτ tₙ τ.end_mem_support
  have ht₀R := hτ t₀ τ.start_mem_support
  have htₙR' := mem_Icc_two_iff.1 htₙR.1
  have ht₀R' := mem_Icc_two_iff.1 ht₀R.1
  have ht₀B : t₀ ∈ boxBoundary lo hi := ⟨ht₀R.1, 1, Or.inl ht₀⟩
  have htₙB : tₙ ∈ boxBoundary lo hi := ⟨htₙR.1, 1, Or.inr htₙ⟩
  have hd : perimeterPos lo hi tₙ = hi 0 - lo 0 + (hi 1 - lo 1) + (hi 0 - tₙ 0) :=
    perimeterPos_of_top htₙ (by omega) (by omega)
  have hp₀ : perimeterPos lo hi t₀ = t₀ 0 - lo 0 := perimeterPos_of_bottom ht₀
  have hxn : x ≠ tₙ := by
    rintro rfl
    omega
  have hx₀ : x ≠ t₀ := by
    rintro rfl
    omega
  have htₙt : tₙ ∈ τ₂.support.tail := SimpleGraph.Walk.end_mem_tail_support fun hn => hxn hn.eq
  have hnotI : ∀ v, v 1 = lo 1 ∨ v 1 = hi 1 → v ∉ Icc (lo + 1) (hi - 1) := by
    intro v hv hvI
    rw [mem_Icc_two_iff] at hvI
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at hvI
    omega
  -- the arm `0`, along `τ₁` back to the boundary
  obtain ⟨c₀, a₀, r₀, har₀, hc₀, ha₀⟩ := SimpleGraph.Walk.exists_append_eq_of_notMem
    (T := Icc (lo + 1) (hi - 1)) τ₁.reverse (hnotI t₀ (Or.inl ht₀))
  have ha₀t : ∀ v ∈ a₀.support.tail, v ∈ τ₁.support ∧ v ≠ x := fun v hv => by
    have : v ∈ τ₁.reverse.support.tail := by
      rw [← har₀, SimpleGraph.Walk.tail_support_append]
      exact List.mem_append_left _ hv
    refine ⟨?_, fun hvx => start_notMem_tail_support_of_isPath hτ₁p.reverse (hvx ▸ this)⟩
    have := List.mem_of_mem_tail this
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
  have ha₀S : ∀ v ∈ a₀.support, v ∈ τ₁.support := fun v hv => by
    rcases (SimpleGraph.Walk.mem_support_iff a₀).1 hv with rfl | hv'
    · exact τ₁.end_mem_support
    · exact (ha₀t v hv').1
  have hr₀S : ∀ v ∈ r₀.support, v ∈ τ₁.support ∧ v ≠ x := fun v hv => by
    have hp : (a₀.append r₀).IsPath := by rw [har₀]; exact hτ₁p.reverse
    have h₁ : v ∈ τ₁.reverse.support := by
      rw [← har₀]
      exact (SimpleGraph.Walk.mem_support_append_iff a₀ r₀).2 (Or.inr hv)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h₁
    refine ⟨h₁, fun hvx => ?_⟩
    subst hvx
    rcases (SimpleGraph.Walk.mem_support_iff r₀).1 hv with h | h
    · exact hc₀ (h ▸ hx)
    · exact notMem_tail_support_of_isPath_append hp a₀.start_mem_support h
  have hA₀ : IsOpenArm ζ x 0 lo hi a₀ := by
    refine ⟨⟨(hB0 x).2 rfl, fun v hv => fun h' => (ha₀t v hv).2 ((hB0 v).1 h'), hc₀, ha₀⟩,
      fun e he => hτ₁E e ?_⟩
    have : e ∈ τ₁.reverse.edges := by
      rw [← har₀, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
  -- the arm `3`, along `τ₂` to the boundary
  obtain ⟨c₃, a₃, r₃, har₃, hc₃, ha₃⟩ := SimpleGraph.Walk.exists_append_eq_of_notMem
    (T := Icc (lo + 1) (hi - 1)) τ₂ (hnotI tₙ (Or.inr htₙ))
  have ha₃t : ∀ v ∈ a₃.support.tail, v ∈ τ₂.support.tail := fun v hv => by
    rw [← har₃, SimpleGraph.Walk.tail_support_append]
    exact List.mem_append_left _ hv
  have ha₃S : ∀ v ∈ a₃.support, v ∈ τ₂.support := fun v hv => by
    rw [← har₃]
    exact (SimpleGraph.Walk.mem_support_append_iff a₃ r₃).2 (Or.inl hv)
  have hr₃S : ∀ v ∈ r₃.support, v ∈ τ₂.support.tail := fun v hv => by
    have hp : (a₃.append r₃).IsPath := by rw [har₃]; exact hτ₂p
    have h₁ : v ∈ τ₂.support := by
      rw [← har₃]
      exact (SimpleGraph.Walk.mem_support_append_iff a₃ r₃).2 (Or.inr hv)
    rcases (SimpleGraph.Walk.mem_support_iff τ₂).1 h₁ with rfl | h
    · exfalso
      rcases (SimpleGraph.Walk.mem_support_iff r₃).1 hv with h | h
      · exact hc₃ (h ▸ hx)
      · exact notMem_tail_support_of_isPath_append hp a₃.start_mem_support h
    · exact h
  have hA₃ : IsOpenArm ζ x 0 lo hi a₃ := by
    refine ⟨⟨(hB0 x).2 rfl, fun v hv => fun h' => ?_, hc₃, ha₃⟩, fun e he => hτ₂E e ?_⟩
    · exact start_notMem_tail_support_of_isPath hτ₂p ((hB0 v).1 h' ▸ ha₃t v hv)
    · rw [← har₃, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
  -- the arm `1`, along `γ`
  have hσo : (![hi 0, y] : LatticeSite 2) ∉ Icc lo (hi - 1) := by
    rw [vec_mem_Icc_iff]
    simp only [Pi.sub_apply, Pi.one_apply]
    omega
  obtain ⟨c₁, s₁, hA₁, hs₁n, hc₁I, -, hs₁γ⟩ := exists_isDualArm_of_walk_of_mem_Icc γ hh hγ hγζ hσo
    (by rw [vec_mem_Icc_iff]; simp only [Pi.sub_apply, Pi.one_apply]; omega)
  -- the arm `4`, through the explored cluster
  obtain ⟨c₄, d₄, δ₄, hA₄, hδ₄n, hc₄I, hδ₄C, hd₄₀, hd₄₁, hd₄₁'⟩ :=
    exists_isDualArm_of_mem_cluster h₁ h₀.le hζ' hr hx hf hfx
  -- the arm `2`, along `P` up to its first exit from the interior
  obtain ⟨b', a₂, r₂, har₂, hb', ha₂⟩ := SimpleGraph.Walk.exists_append_eq_of_notMem
    (T := Icc (lo + 1) (hi - 1)) P (fun hbI => by
      rw [boxBoundary_eq_Icc_diff_Icc] at hb
      exact hb.2 hbI)
  have ha₂P : ∀ v ∈ a₂.support, v ∈ P.support := fun v hv => by
    rw [← har₂]
    exact (SimpleGraph.Walk.mem_support_append_iff a₂ r₂).2 (Or.inl hv)
  have ha₂t : ∀ v ∈ a₂.support.tail, v ∈ P.support.tail := fun v hv => by
    rw [← har₂, SimpleGraph.Walk.tail_support_append]
    exact List.mem_append_left _ hv
  have hb'b : b' = b := by
    by_contra hne
    rcases (SimpleGraph.Walk.mem_support_iff P).1 (ha₂P b' a₂.end_mem_support) with h' | h'
    · exact hb' (h' ▸ hx)
    · exact hb' (hPI b' h' hne)
  subst b'
  have hA₂ : IsOpenArm ζ x 0 lo hi a₂ := by
    refine ⟨⟨(hB0 x).2 rfl, fun v hv h' => hPτ v (ha₂t v hv) ((hB0 v).1 h' ▸ hτ₁S x
      τ₁.end_mem_support), hb', ha₂⟩, fun e he => hPζ e ?_⟩
    rw [← har₂, SimpleGraph.Walk.edges_append]
    exact List.mem_append_left _ he
  -- the landing positions
  have hc₀τ := ha₀S c₀ a₀.end_mem_support
  have hc₃τ := ha₃S c₃ a₃.end_mem_support
  have hc₀R := hτ c₀ (hτ₁S c₀ hc₀τ)
  have hc₃R := hτ c₃ (hτ₂S c₃ hc₃τ)
  have hc₀B : c₀ ∈ boxBoundary lo hi := by
    rw [boxBoundary_eq_Icc_diff_Icc]
    exact ⟨hc₀R.1, hc₀⟩
  have hc₃B : c₃ ∈ boxBoundary lo hi := by
    rw [boxBoundary_eq_Icc_diff_Icc]
    exact ⟨hc₃R.1, hc₃⟩
  have hc₀B' := mem_boxBoundary_two_iff.1 hc₀B
  have hc₃B' := mem_boxBoundary_two_iff.1 hc₃B
  have hc₀n : c₀ 1 ≠ hi 1 := fun h' => hdisj c₀ hc₀τ (htop c₀ (hτ₁S c₀ hc₀τ) h' ▸ htₙt)
  have hc₃t : c₃ ∈ τ₂.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff τ₂).1 hc₃τ with h' | h'
    · exact absurd (h' ▸ hx) hc₃
    · exact h'
  have hc₃n : c₃ 1 ≠ lo 1 := fun h' =>
    hdisj t₀ τ₁.start_mem_support (hbot c₃ (hτ₂S c₃ hc₃τ) h' ▸ hc₃t)
  have hc₀cases : c₀ = t₀ ∨ (c₀ 0 = lo 0 ∧ lo 1 < c₀ 1 ∧ c₀ 1 < hi 1) := by
    by_cases h' : c₀ 1 = lo 1
    · exact Or.inl (hbot c₀ (hτ₁S c₀ hc₀τ) h')
    · exact Or.inr ⟨by have := hc₀R.2; omega, by omega, by omega⟩
  have hc₃cases : c₃ = tₙ ∨ (c₃ 0 = lo 0 ∧ lo 1 < c₃ 1 ∧ c₃ 1 < hi 1) := by
    by_cases h' : c₃ 1 = hi 1
    · exact Or.inl (htop c₃ (hτ₂S c₃ hc₃τ) h')
    · exact Or.inr ⟨by have := hc₃R.2; omega, by omega, by omega⟩
  have hleft : ∀ v : LatticeSite 2, v 0 = lo 0 → lo 1 < v 1 → v 1 < hi 1 →
      perimeterPos lo hi v = 2 * (hi 0 - lo 0) + (hi 1 - lo 1) + (hi 1 - v 1) :=
    fun v h₁' h₂' h₃' => perimeterPos_of_left (by omega) (by omega) (by omega)
  have hpen₁ : s₁.penultimate = ![hi 0 - 1, y] := by
    have hpI := mem_Icc_two_iff.1 (hA₁.isCrossing.penultimate_mem hs₁n)
    have hadj := (zdGraph_two_adj_iff _ _).1 (s₁.adj_penultimate hs₁n)
    simp only [Pi.sub_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpI hadj
    exact eq_vec_two_iff.2 (by omega)
  have hL₁ : landingPos lo hi false s₁ = 2 * (hi 0 - lo 0 + (y - lo 1)) + 1 := by
    rw [landingPos_false, hpen₁, perimeterPos_two_nsmul_of_right (by simp; ring) (by simp; omega)]
    simp
    ring
  have hpen₄ : δ₄.penultimate = ![lo 0, d₄ 1] := by
    have hpI := mem_Icc_two_iff.1 (hA₄.isCrossing.penultimate_mem hδ₄n)
    have hadj := (zdGraph_two_adj_iff _ _).1 (δ₄.adj_penultimate hδ₄n)
    simp only [Pi.sub_apply, Pi.one_apply] at hpI
    exact eq_vec_two_iff.2 (by omega)
  have hL₄ : landingPos lo hi false δ₄ =
      4 * (hi 0 - lo 0) + 2 * (hi 1 - lo 1) + (2 * hi 1 - (2 * d₄ 1 + 1)) := by
    have hq0 : (![lo 0, d₄ 1] + d₄ + 1 : LatticeSite 2) 0 = 2 * lo 0 := by
      simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero]
      omega
    have hq1 : (![lo 0, d₄ 1] + d₄ + 1 : LatticeSite 2) 1 = 2 * d₄ 1 + 1 := by
      simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    rw [landingPos_false, hpen₄, perimeterPos_two_nsmul_of_left hq0 (by rw [hq1]; omega)
      (by rw [hq1]; omega) h₀, hq1]
  have hbpos : hi 0 - lo 0 + (y - lo 1) < perimeterPos lo hi b ∧
      perimeterPos lo hi b < hi 0 - lo 0 + (hi 1 - lo 1) + (hi 0 - tₙ 0) := by
    have hbB := mem_boxBoundary_two_iff.1 hb
    unfold perimeterPos
    split_ifs <;> omega
  -- the arm `4` lands between the arms `3` and `0`, by the rings around `τ₁` and `τ₂`
  have hc₄x : c₄ ∈ Icc (x - 1) x := by simpa using hA₄.isCrossing.start_mem
  obtain ⟨x', hxx', hx'R, hc₄x'⟩ := exists_mem_dualEdge_of_mem_Icc_sub_one (x := x) hc₄I (by
    rw [mem_Icc_two_iff] at hc₄x ⊢
    simp only [Pi.sub_apply, Pi.one_apply, Pi.add_apply] at hc₄x ⊢
    omega)
  have hF₃ : (c₃ 0 = lo 0 ∧ lo 1 < c₃ 1 ∧ c₃ 1 < hi 1) →
      2 * perimeterPos lo hi c₃ < landingPos lo hi false δ₄ := by
    intro hc₃l
    have key := sbtw_landingPos_iff_of_walk_of_walk h₀ h₁ r₃ (η := {e | e ∈ r₃.edges})
      (fun e he => he) (fun v hv => (hτ v (hτ₂S v (List.mem_of_mem_tail (hr₃S v hv)))).1) hc₃B
      htₙB τ₁ (fun v hv => (hτ v (hτ₁S v hv)).1)
      (fun v hv e he hve => hdisj v hv (hr₃S v (mem_support_of_mem_edge r₃ he.1 hve)))
      (hA₄.of_subset fun e he => hτ₂E e (by
        rw [← har₃, SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ he)) hδ₄n τ₁.end_mem_support hxx' hx'R hc₄x'
      τ₁.start_mem_support (w₂' := ![t₀ 0 + 1, lo 1])
      ((zdGraph_two_adj_iff _ _).2 (Or.inr ⟨by simp [ht₀], Or.inl (by simp)⟩))
      (vec_mem_Icc_iff.2 (by omega)) (F := ![t₀ 0, lo 1 - 1]) (F' := ![t₀ 0, lo 1])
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
    rw [perimeterPos_two_nsmul_of_bottom (by simp; ring), hL₄, hleft c₃ hc₃l.1 hc₃l.2.1 hc₃l.2.2,
      hd, Int.sbtw_iff, Int.sbtw_iff] at key
    simp only [Pi.add_apply, Matrix.cons_val_zero, Pi.one_apply] at key
    rw [hL₄, hleft c₃ hc₃l.1 hc₃l.2.1 hc₃l.2.2]
    omega
  have hF₀ : (c₀ 0 = lo 0 ∧ lo 1 < c₀ 1 ∧ c₀ 1 < hi 1) →
      landingPos lo hi false δ₄ < 2 * perimeterPos lo hi c₀ := by
    intro hc₀l
    have key := sbtw_landingPos_iff_of_walk_of_walk h₀ h₁ r₀.reverse
      (η := {e | e ∈ r₀.reverse.edges}) (fun e he => he) (fun v hv => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
        exact (hτ v (hτ₁S v (hr₀S v hv).1)).1) ht₀B hc₀B τ₂ (fun v hv => (hτ v (hτ₂S v hv)).1)
      (fun v hv e he hve => by
        have h₁' := mem_support_of_mem_edge r₀.reverse he.1 hve
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h₁'
        obtain ⟨hv₁, hvx⟩ := hr₀S v h₁'
        rcases (SimpleGraph.Walk.mem_support_iff τ₂).1 hv with h' | h'
        · exact hvx h'
        · exact hdisj v hv₁ h')
      (hA₄.of_subset fun e he => hτ₁E e (by
        have h₁' : e ∈ r₀.edges := by
          rw [mem_ofPred_eq, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
          exact he
        have : e ∈ τ₁.reverse.edges := by
          rw [← har₀, SimpleGraph.Walk.edges_append]
          exact List.mem_append_right _ h₁'
        rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this)) hδ₄n
      τ₂.start_mem_support hxx' hx'R hc₄x' τ₂.end_mem_support (w₂' := ![tₙ 0 + 1, hi 1])
      ((zdGraph_two_adj_iff _ _).2 (Or.inr ⟨by simp [htₙ], Or.inl (by simp)⟩))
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
    rw [perimeterPos_two_nsmul_of_top (by simp; ring) (by simp; omega) h₁, hL₄,
      hleft c₀ hc₀l.1 hc₀l.2.1 hc₀l.2.2, hp₀, Int.sbtw_iff, Int.sbtw_iff] at key
    simp only [Pi.add_apply, Matrix.cons_val_zero, Pi.one_apply] at key
    rw [hL₄, hleft c₀ hc₀l.1 hc₀l.2.1 hc₀l.2.2]
    omega
  -- the five arms
  have hPτx : ∀ v ∈ P.support, v ∈ τ.support → v = x := fun v hv hvτ => by
    rcases (SimpleGraph.Walk.mem_support_iff P).1 hv with h' | h'
    · exact h'
    · exact absurd hvτ (hPτ v h')
  refine mem_multiArmEventTo_five_of_isArm hA₀ hA₁ hA₂ hA₃ hA₄
    (fun v hv hv' => (ha₀t v hv).2 (hPτx v (ha₂P v hv') (hτ₁S v (ha₀t v hv).1)))
    (fun v hv hv' => hPτ v (ha₂t v hv) (hτ₁S v (ha₀S v hv')))
    (fun v hv hv' => by
      obtain ⟨hv₁, hvx⟩ := ha₀t v hv
      rcases (SimpleGraph.Walk.mem_support_iff τ₂).1 (ha₃S v hv') with h' | h'
      · exact hvx h'
      · exact hdisj v hv₁ h')
    (fun v hv hv' => hdisj v (ha₀S v hv') (ha₃t v hv))
    (fun v hv hv' => hPτ v (ha₂t v hv) (hτ₂S v (ha₃S v hv')))
    (fun v hv hv' => by
      have h' := hPτx v (ha₂P v hv') (hτ₂S v (List.mem_of_mem_tail (ha₃t v hv)))
      subst h'
      exact start_notMem_tail_support_of_isPath hτ₂p (ha₃t _ hv))
    (fun v hv hv' => hγC v (hs₁γ v hv) (hδ₄C v hv')) ?_
  dsimp only
  rw [landingPos_true, landingPos_true, landingPos_true, hL₁, hL₄]
  have hd₄₁c := hd₄₁
  rcases hc₀cases with hc₀e | hc₀l <;> rcases hc₃cases with hc₃e | hc₃l
  · rw [hc₀e, hc₃e, hp₀, hd]
    omega
  · have := hF₃ hc₃l
    rw [hc₀e, hp₀, hleft c₃ hc₃l.1 hc₃l.2.1 hc₃l.2.2]
    rw [hL₄, hleft c₃ hc₃l.1 hc₃l.2.1 hc₃l.2.2] at this
    omega
  · have := hF₀ hc₀l
    rw [hc₃e, hd, hleft c₀ hc₀l.1 hc₀l.2.1 hc₀l.2.2]
    rw [hL₄, hleft c₀ hc₀l.1 hc₀l.2.1 hc₀l.2.2] at this
    omega
  · have h₃' := hF₃ hc₃l
    have h₀' := hF₀ hc₀l
    rw [hleft c₀ hc₀l.1 hc₀l.2.1 hc₀l.2.2, hleft c₃ hc₃l.1 hc₃l.2.1 hc₃l.2.2]
    rw [hL₄, hleft c₃ hc₃l.1 hc₃l.2.1 hc₃l.2.2] at h₃'
    rw [hL₄, hleft c₀ hc₀l.1 hc₀l.2.1 hc₀l.2.2] at h₀'
    omega

end Frontier

/-! ### The deterministic half of the lower bound -/

/-- **A five-arm point at the frontier of an explored dual cluster.** Let `m ≥ 6`, let `ζ'` be the
dual configuration of `ω` in the box `[-8m, 8m]²` with the left column of its dual box wired, and
let the dual cluster `D₀` of that column be admissible: it stays in the columns `≤ m - 1` and
contains a bottom-top walk of faces in the columns `[-3m, -2m - 1]`. Write `E` for the edges with
a face in `D₀`. If, once `E` is closed, the dual configuration crosses the strips of faces between
the rows `-2m` and `-m - 1` and between the rows `-4m` and `-3m - 1` from left to right, and if,
once `E` is opened, `ω` crosses the strip between the rows `m` and `2m` from left to right, then
some point of the box `[-3m, m] × [-4m, 2m + 1]` has five arms of colours open, dual, open, open,
dual to distance `4m`. The point is the last vertex of the right boundary of `D₀` touched by a
face joined to the right side below the row `-m` through closed edges outside `D₀`. -/
theorem exists_mem_multiArmEvent_five_of_explored {m : ℕ} (hm : 6 ≤ m)
    {ω ζ' : Config (LatticeSite 2)} {D₀ : Finset (LatticeSite 2)}
    (hζ' : ζ' = dualConfig ω ∩
        {s | ∀ v ∈ s, v ∈ Icc (![-(8 * m : ℤ) - 1, -(8 * m)] : LatticeSite 2) ![8 * m, 8 * m - 1]} ∪
      {s | ∃ y : ℤ, -(8 * m : ℤ) ≤ y ∧ y + 1 ≤ 8 * m - 1 ∧
        s = s(![-(8 * m : ℤ) - 1, y], (![-(8 * m : ℤ) - 1, y + 1] : LatticeSite 2))})
    (hD : cluster ζ' ![-(8 * m : ℤ) - 1, -(8 * m)] = ↑D₀)
    (hA₁ : ∀ f ∈ D₀, f 0 ≤ (m : ℤ) - 1)
    (hA₂ : ∃ (a b : LatticeSite 2) (F : (zdGraph 2).Walk a b), a 1 = -(8 * m : ℤ) ∧
      b 1 = 8 * m - 1 ∧ ∀ f ∈ F.support, f ∈ D₀ ∧ -(3 * m : ℤ) ≤ f 0 ∧ f 0 ≤ -(2 * m : ℤ) - 1)
    (hU₁ : dualConfig (ω \ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}) ∈
      crossing 0 ![-(8 * m : ℤ) - 1, -(2 * m)] ![8 * m, -(m : ℤ) - 1])
    (hU₂ : dualConfig (ω \ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}) ∈
      crossing 0 ![-(8 * m : ℤ) - 1, -(4 * m)] ![8 * m, -(3 * m : ℤ) - 1])
    (hU₃ : ω ∪ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} ∈
      crossing 0 ![-(8 * m : ℤ), m] ![8 * m, 2 * m]) :
    ∃ x ∈ Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2) ![m, 2 * m + 1],
      ω ∈ multiArmEvent ![true, false, true, true, false] x 0 (4 * m) := by
  classical
  -- the box `Λ = Icc lo hi`
  obtain ⟨lo, hlo⟩ : ∃ lo : LatticeSite 2, lo = ![-(8 * m : ℤ), -(8 * m)] := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : LatticeSite 2, hi = ![(8 * m : ℤ), 8 * m] := ⟨_, rfl⟩
  have hlo0 : lo 0 = -(8 * m : ℤ) := by rw [hlo]; rfl
  have hlo1 : lo 1 = -(8 * m : ℤ) := by rw [hlo]; rfl
  have hhi0 : hi 0 = (8 * m : ℤ) := by rw [hhi]; rfl
  have hhi1 : hi 1 = (8 * m : ℤ) := by rw [hhi]; rfl
  have h₀ : lo 0 < hi 0 := by omega
  have h₁ : lo 1 < hi 1 := by omega
  have hle : lo ≤ hi := Pi.le_def.2 (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
  have hζl : ζ' = dualConfig ω ∩
      {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))} := by
    rw [hlo0, hlo1, hhi0, hhi1]
    exact hζ'
  have hDl : cluster ζ' ![lo 0 - 1, lo 1] = ↑D₀ := by
    rw [hlo0, hlo1]
    exact hD
  set C := cluster ζ' ![lo 0 - 1, lo 1] with hC
  have hCD : ∀ f, f ∈ C ↔ f ∈ D₀ := fun f => by rw [hDl, Finset.mem_coe]
  have hCm : ∀ f ∈ C, f 0 ≤ (m : ℤ) - 1 := fun f hf => hA₁ f ((hCD f).1 hf)
  have hr : ∀ f ∈ C, f 0 ≠ hi 0 := fun f hf => by have := hCm f hf; omega
  have hr₂ : ∀ f ∈ C, f 0 + 1 < hi 0 := fun f hf => by have := hCm f hf; omega
  have hE : {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} =
      {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ C} := by
    ext e
    constructor
    · rintro ⟨h1, f, hf, hfD⟩
      exact ⟨h1, f, hf, (hCD f).2 hfD⟩
    · rintro ⟨h1, f, hf, hfC⟩
      exact ⟨h1, f, hf, (hCD f).1 hfC⟩
  -- the frontier `τ`, the right boundary of `D₀`
  obtain ⟨cc, dd, Γ, hΓ⟩ := exists_crossing_choice_clean hle
  obtain ⟨⟨-, ht₀, -, htₙ, hτR, hτE⟩, hτp, hbot, htop⟩ := hΓ D₀
    (fun y hy hy' => (hCD _).1 (mem_exploredCluster_of_leftColumn hζl y hy hy'))
    (fun f hf => hr f ((hCD f).2 hf))
  set τ := Γ D₀ with hτapp
  have hτω : ∀ e ∈ τ.edges, e ∈ ω := fun e he => by
    obtain ⟨heL, heT, ⟨f, hf, hfD⟩, ⟨g, hg, hgD⟩⟩ := hτE e he
    exact mem_of_mem_exploredCluster_of_notMem hζl heL heT ⟨f, hf, (hCD f).2 hfD⟩
      ⟨g, hg, fun h' => hgD ((hCD g).1 h')⟩
  have hτn : ¬τ.Nil := fun hn => by
    have := congrFun hn.eq 1
    rw [ht₀, htₙ] at this
    omega
  have hτm : ∀ v ∈ τ.support, v 0 ≤ (m : ℤ) := fun v hv => by
    obtain ⟨e, he, hve⟩ := exists_mem_edges_of_mem_support hτn hv
    obtain ⟨heL, -, ⟨f, hf, hfD⟩, -⟩ := hτE e he
    have k₁ := mem_Icc_two_iff.1 (mem_Icc_of_mem_dualEdge heL hve hf)
    have k₂ := hA₁ f hfD
    simp only [Pi.add_apply, Pi.one_apply] at k₁
    omega
  have hτ : ∀ v ∈ τ.support, v ∈ Icc lo hi ∧ v 0 < hi 0 := fun v hv =>
    ⟨hτR v hv, by have := hτm v hv; omega⟩
  -- a vertex of `τ` touched by a face joined to the seeds
  obtain ⟨v₀, hv₀, hv₀S⟩ : ∃ v ∈ τ.support, v ∈ {v : LatticeSite 2 | ∃ h ∈ Icc (v - 1) v,
      ∃ y : ℤ, -(2 * m : ℤ) ≤ y ∧ y ≤ -(m : ℤ) - 1 ∧ ∃ γ : (zdGraph 2).Walk h ![hi 0, y],
        (∀ f ∈ γ.support.dropLast, f ∈ Icc lo (hi - 1)) ∧ (∀ e ∈ γ.edges, e ∈ dualConfig ω) ∧
        ∀ f ∈ γ.support, f ∉ C} := by
    obtain ⟨v, hv, h, hh, y, hy₁, hy₂, γ, hγ⟩ := exists_walk_of_mem_crossing h₀ h₁ hζl hr₂ τ
      (fun v hv => (hτ v hv).1) ht₀ htₙ hτω (y₁ := -(2 * m : ℤ)) (y₂ := -(m : ℤ) - 1)
      (by omega) (by omega) (by rw [← hE, hlo0, hhi0]; exact hU₁)
    exact ⟨v, hv, h, hh, y, hy₁, hy₂, γ, hγ⟩
  -- the last such vertex `x`
  obtain ⟨x, hxS, τ₁, τ₂, hτ₁₂, hτ₂S⟩ := SimpleGraph.Walk.exists_append_eq_of_exists_mem τ
    ⟨v₀, hv₀, hv₀S⟩
  obtain ⟨h, hh, y, hy₁, hy₂, γ, hγ, hγω, hγC⟩ := hxS
  have hτp' : (τ₁.append τ₂).IsPath := by rw [hτ₁₂]; exact hτp
  have hτ' : ∀ v ∈ (τ₁.append τ₂).support, v ∈ Icc lo hi ∧ v 0 < hi 0 := by
    rw [hτ₁₂]; exact hτ
  have hbot' : ∀ v ∈ (τ₁.append τ₂).support, v 1 = lo 1 → v = cc D₀ := by
    rw [hτ₁₂]; exact hbot
  have htop' : ∀ v ∈ (τ₁.append τ₂).support, v 1 = hi 1 → v = dd D₀ := by
    rw [hτ₁₂]; exact htop
  have hτω' : ∀ e ∈ (τ₁.append τ₂).edges, e ∈ ω := by rw [hτ₁₂]; exact hτω
  have hxτ : x ∈ τ.support := by
    rw [← hτ₁₂]
    exact (SimpleGraph.Walk.mem_support_append_iff τ₁ τ₂).2 (Or.inl τ₁.end_mem_support)
  have hxR := hτ x hxτ
  have hxm := hτm x hxτ
  have hxR' := mem_Icc_two_iff.1 hxR.1
  have hh' := mem_Icc_two_iff.1 hh
  simp only [Pi.sub_apply, Pi.one_apply] at hh'
  have hγC' : ∀ f ∈ γ.support, f ∉ D₀ := fun f hf h' => hγC f hf ((hCD f).2 h')
  have hγσ : ∀ f ∈ γ.support, f ≠ ![hi 0, y] → f ∈ Icc lo (hi - 1) := fun f hf hfσ =>
    hγ f (SimpleGraph.Walk.mem_dropLast_support_of_ne hf hfσ)
  -- the seed walk crosses closed edges outside `E`
  have hγE : ∀ e ∈ γ.edges, ∀ e' ∈ (zdGraph 2).edgeSet, dualEdge e' = e →
      e' ∉ ω ∪ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} := by
    intro e he e' he' hee' hmem
    have hd := hγω e he
    rw [← hee', dualEdge_mem_dualConfig_iff he'] at hd
    rcases hmem with h' | ⟨-, f, hf, hfD⟩
    · exact hd h'
    · rw [hee'] at hf
      exact hγC' f (mem_support_of_mem_edge γ he hf) hfD
  -- confinement by the open crossing of the rows `[m, 2m]`
  have hx₁ : x 1 ≤ 2 * m + 1 := by
    by_contra hx₁
    obtain ⟨c, hcP, q, hqS, hqE, hqF⟩ := SimpleGraph.Walk.exists_walk_first_mem
      (fun f : LatticeSite 2 => f 1 ≤ (m : ℤ) - 1) γ
      ⟨_, γ.end_mem_support, show y ≤ (m : ℤ) - 1 by omega⟩
    have hhc : h ≠ c := fun h' => by
      have : h 1 ≤ (m : ℤ) - 1 := h' ▸ hcP
      omega
    have hqn : ¬q.Nil := fun hn => hhc hn.eq
    have hpen : q.penultimate ∈ q.support := q.getVert_mem_support _
    have hpenc : q.penultimate ≠ c := (q.adj_penultimate hqn).ne
    have hpen1 : (m : ℤ) ≤ q.penultimate 1 := by
      by_contra h'
      exact hpenc (hqF _ hpen (by omega))
    have hadj := (zdGraph_two_adj_iff _ _).1 (q.adj_penultimate hqn)
    have hc1 : c 1 = (m : ℤ) - 1 := by omega
    have hqI : ∀ f ∈ q.support, f ∈ Icc lo (hi - 1) := fun f hf => by
      refine hγσ f (hqS f hf) fun hfσ => ?_
      have hfc : f = c := hqF f hf (by rw [hfσ]; change y ≤ (m : ℤ) - 1; omega)
      have : f 1 = y := by rw [hfσ]; rfl
      rw [hfc] at this
      omega
    have hcross : dualConfig (ω ∪ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}) ∈
        crossing 1 ![-(8 * m : ℤ), (m : ℤ) - 1] ![8 * m - 1, 2 * m] := by
      refine mem_crossing_of_walk_of_le (lo' := ![-(8 * m : ℤ), -(8 * m)])
        (hi' := ![8 * m - 1, 8 * m - 1]) (fun j hj => ?_) (by change (m : ℤ) - 1 ≤ 2 * m; omega)
        q.reverse (fun f hf => ?_) (fun e he => ?_) (show c 1 ≤ (m : ℤ) - 1 by omega)
        (show (2 * m : ℤ) ≤ h 1 by omega)
      · fin_cases j
        · exact ⟨rfl, rfl⟩
        · exact absurd rfl hj
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hf
        have := mem_Icc_two_iff.1 (hqI f hf)
        rw [mem_Icc_vec_iff]
        simp only [Pi.sub_apply, Pi.one_apply] at this
        omega
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        obtain ⟨e', he', hee'⟩ := exists_dualEdge_eq (dualConfig_subset_edgeSet ω (hγω e
          (hqE e he)))
        rw [← hee', dualEdge_mem_dualConfig_iff he']
        exact hγE e (hqE e he) e' he' hee'
    exact (mem_crossing_zero_iff_dualConfig_notMem_crossing_one
      (Pi.le_def.2 (Fin.forall_fin_two.2 ⟨by change -(8 * m : ℤ) ≤ 8 * m; omega,
        by change (m : ℤ) ≤ 2 * m; omega⟩)) _).1 hU₃ hcross
  -- confinement by the walk of `D₀` across the columns `[-3m, -2m - 1]`
  have hx₀ : -(3 * m : ℤ) ≤ x 0 := by
    by_contra hx₀
    obtain ⟨a, b, F, ha, hb, hF⟩ := hA₂
    obtain ⟨a', -, ha'0, b', -, hb'0, hab'⟩ := mem_crossing_of_walk_of_le (ω := {e | e ∈ γ.edges})
      (lo := ![-(3 * m : ℤ), -(8 * m)]) (hi := ![-(2 * m : ℤ) - 1, 8 * m - 1])
      (lo' := ![-(8 * m : ℤ), -(8 * m)]) (hi' := ![8 * m, 8 * m - 1]) (i := 0)
      (fun j hj => by
        fin_cases j
        · exact absurd rfl hj
        · exact ⟨rfl, rfl⟩) (by change -(3 * m : ℤ) ≤ -(2 * m) - 1; omega) γ (fun f hf => by
        rw [mem_Icc_vec_iff]
        by_cases hfσ : f = ![hi 0, y]
        · rw [hfσ]
          change -(8 * m : ℤ) ≤ hi 0 ∧ hi 0 ≤ 8 * m ∧ -(8 * m : ℤ) ≤ y ∧ y ≤ 8 * m - 1
          omega
        · have := mem_Icc_two_iff.1 (hγσ f hf hfσ)
          simp only [Pi.sub_apply, Pi.one_apply] at this
          omega) (fun e he => he) (show h 0 ≤ -(3 * m : ℤ) by omega)
      (show -(2 * m : ℤ) - 1 ≤ hi 0 by omega)
    simp only [Matrix.cons_val_zero] at ha'0 hb'0
    obtain ⟨p, hpS, hpE⟩ := exists_walk_of_mem_localConn hab'
    obtain ⟨w, hwp, hwF⟩ := exists_mem_support_of_crossing_walks
      (show (![-(3 * m : ℤ), -(8 * m)] : LatticeSite 2) 1 < ![-(2 * m : ℤ) - 1, 8 * m - 1] 1 by
        change -(8 * m : ℤ) < 8 * m - 1
        omega) p F hpS (fun f hf => by
        obtain ⟨hfD, hf₁, hf₂⟩ := hF f hf
        have := hτR
        have hfT := exploredCluster_subset h₁ h₀.le hζl ((hCD f).2 hfD)
        rw [mem_Icc_two_iff] at hfT
        rw [mem_Icc_vec_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hfT
        omega) ha'0 hb'0 (by rw [ha]; rfl) (by rw [hb]; rfl)
    have hpn : ¬p.Nil := fun hn => by
      have := congrFun hn.eq 0
      omega
    obtain ⟨e, he, hwe⟩ := exists_mem_edges_of_mem_support hpn hwp
    exact hγC' w (mem_support_of_mem_edge γ (hpE e he) hwe) (hF w hwF).1
  -- the open arm to the right
  have hxn : x ≠ dd D₀ := fun h' => by
    have : x 1 = 8 * m := by rw [h', htₙ, hhi1]
    omega
  obtain ⟨b, P, hb, hbp, hPΛ, hPτ, hPI, hPe⟩ := exists_walk_of_forall_walk h₀ h₁ hζl hr τ₁ τ₂
    hτp' hτ' ht₀ htₙ htop' hτω' hxn (y := y) (by omega) (by omega) γ hh hγ hγω
    (fun v hv h' hh'' γ' hγ'₁ hγ'₂ hγ'₃ => hτ₂S v hv ⟨h', hh'', y, hy₁, hy₂, γ', hγ'₁, hγ'₂, hγ'₃⟩)
  -- confinement by the dual crossing of the rows `[-4m, -3m - 1]`
  have hx₁' : -(4 * m : ℤ) + 1 ≤ x 1 := by
    by_contra hx₁'
    have hcross : ω \ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} ∈
        crossing 1 ![-(8 * m : ℤ), -(4 * m)] ![8 * m, -(3 * m : ℤ)] := by
      refine mem_crossing_of_walk_of_le (lo' := lo) (hi' := hi) (fun j hj => ?_)
        (by change -(4 * m : ℤ) ≤ -(3 * m); omega) P hPΛ (fun e he => ⟨(hPe e he).1, ?_⟩)
        (show x 1 ≤ -(4 * m : ℤ) by omega) (show -(3 * m : ℤ) ≤ b 1 by
          have := mem_boxBoundary_two_iff.1 hb
          omega)
      · fin_cases j
        · exact ⟨show lo 0 = -(8 * m : ℤ) from hlo0, show hi 0 = (8 * m : ℤ) from hhi0⟩
        · exact absurd rfl hj
      · rintro ⟨-, f, hf, hfD⟩
        exact (hPe e he).2 f hf ((hCD f).2 hfD)
    exact (mem_crossing_one_iff_dualConfig_notMem_crossing_zero
      (Pi.le_def.2 (Fin.forall_fin_two.2 ⟨by change -(8 * m : ℤ) ≤ 8 * m; omega,
        by change -(4 * m : ℤ) ≤ -(3 * m); omega⟩)) _).1 hcross hU₂
  -- `x` is in the interior; a face of `D₀` at `x`
  have hxI : x ∈ Icc (lo + 1) (hi - 1) := by
    rw [mem_Icc_two_iff]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    omega
  have hτ₂n : ¬τ₂.Nil := fun hn => hxn hn.eq
  obtain ⟨-, -, ⟨f, hf, hfD⟩, -⟩ := hτE _ (by
    rw [← hτ₁₂, SimpleGraph.Walk.edges_append]
    exact List.mem_append_right _ (SimpleGraph.Walk.mk_start_snd_mem_edges hτ₂n))
  have hfx : f ∈ Icc (x - 1) x := by
    have := mem_Icc_two_iff.1 (mem_Icc_of_mem_dualEdge (τ₂.adj_snd hτ₂n)
      (Sym2.mem_mk_left _ _) hf)
    rw [mem_Icc_two_iff]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at this ⊢
    omega
  have h5 := mem_multiArmEventTo_five_of_frontier h₀ h₁ hζl hr τ₁ τ₂ hτp' hτ' ht₀ htₙ hbot' htop'
    hτω' hxI ((hCD f).2 hfD) hfx (y := y) (by omega) (by omega) γ hh hγ hγω hγC P hb hbp hPτ hPI
    fun e he => (hPe e he).1
  -- the arms, stopped at distance `4m`
  refine ⟨x, ?_, multiArmEventTo_subset_of_le_of_le (lo' := x - ((4 * m : ℕ) : LatticeSite 2))
    (hi' := x + ((4 * m : ℕ) : LatticeSite 2)) ?_ ?_ ?_ h5⟩
  · rw [mem_Icc_vec_iff]
    omega
  · refine Pi.le_def.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    · simp only [Pi.sub_apply, Pi.natCast_apply]
      push_cast
      omega
  · refine Pi.le_def.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    · simp only [Pi.add_apply, Pi.natCast_apply]
      push_cast
      omega
  · intro w hw
    rw [mem_Icc_two_iff] at hw ⊢
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hw ⊢
    push_cast at hw ⊢
    omega

end PercLib.Models.Planar
