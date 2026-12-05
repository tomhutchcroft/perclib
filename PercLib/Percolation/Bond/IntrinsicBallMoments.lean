/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.IntrinsicBalls
public import PercLib.Percolation.Bond.IntrinsicGeometry.Defs
public import PercLib.Percolation.Bond.IntrinsicRenewal
public import PercLib.Probability.CountableBK

/-!
# Intrinsic-ball second moments

## Main results

* `law_mem_intrinsicBall_and_mem_intrinsicBall_le` is the radius-restricted tree-graph bound.
* `lintegral_intrinsicBall_sq_le_cube` bounds the second moment by the cube of the mean.
* `lintegral_encard_intrinsicBall_sq` expresses the second moment as a sum of joint
  ball-membership probabilities, allowing infinite volume.
-/

@[expose] public section

open MeasureTheory Set PercLib.Probability
open scoped ENNReal

namespace PercLib.Percolation.Bond

open SimpleGraph

private theorem walk_to_first_meeting {V : Type*} {G : SimpleGraph V} {x o u v : V}
    (p : G.Walk x o) (q : G.Walk u v) :
    o ∈ q.support → ∃ z, ∃ w : G.Walk x z,
      z ∈ q.support ∧ w.length ≤ p.length ∧ w.edges.Disjoint q.edges := by
  classical
  induction p with
  | nil =>
      intro ho
      exact ⟨_, .nil, ho, le_rfl, by simp⟩
  | @cons a b c hab tail ih =>
      intro ho
      by_cases ha : a ∈ q.support
      · exact ⟨a, .nil, ha, Nat.zero_le _, by simp⟩
      · obtain ⟨z, w, hz, hlen, hdis⟩ := ih ho
        refine ⟨z, .cons hab w, hz, Nat.succ_le_succ hlen, ?_⟩
        rw [Walk.edges_cons, List.disjoint_cons_left]
        exact ⟨fun he => ha (q.fst_mem_support_of_mem_edges he), hdis⟩

private theorem exists_three_short_walks {V : Type*} {G : SimpleGraph V} {o x y : V}
    (p : G.Walk o x) (q : G.Walk o y) (r : ℕ) (hp : p.length ≤ r) (hq : q.length ≤ r) :
    ∃ z, ∃ (w₀ : G.Walk o z) (w₁ : G.Walk z x) (w₂ : G.Walk z y),
      w₀.length ≤ r ∧ w₁.length ≤ r ∧ w₂.length ≤ r ∧
      w₀.edges.Disjoint w₁.edges ∧ w₀.edges.Disjoint w₂.edges ∧ w₁.edges.Disjoint w₂.edges := by
  classical
  -- Walk backward from x to the first vertex on the simple path from o to y.
  let t := q.bypass
  obtain ⟨z, w, hz, hwlen, hwdis⟩ := walk_to_first_meeting p.reverse t t.start_mem_support
  have htlen : t.length ≤ r := q.length_bypass_le_length.trans hq
  have ht := q.bypass_isPath.isTrail
  have hrev : w.reverse.edges.Disjoint t.edges := by
    simpa only [Walk.edges_reverse, List.disjoint_left, List.mem_reverse] using hwdis
  refine ⟨z, t.takeUntil z hz, w.reverse, t.dropUntil z hz,
    (t.length_takeUntil_le_length hz).trans htlen, ?_,
    (t.length_dropUntil_le_length hz).trans htlen, ?_,
    ht.disjoint_edges_takeUntil_dropUntil hz, ?_⟩
  · simpa only [Walk.length_reverse] using hwlen.trans
      (by simpa only [Walk.length_reverse] using hp)
  · exact fun _ h₀ h₁ => hrev h₁ (t.edges_takeUntil_subset_edges hz h₀)
  · exact fun _ h₁ h₂ => hrev h₁ (t.edges_dropUntil_subset_edges hz h₂)

private theorem exists_walk_of_mem_intrinsicBall {V : Type*} {ω : Config V} {u v : V}
    {r : ℕ} (h : v ∈ intrinsicBall ω u r) :
    ∃ w : (openGraph ω).Walk u v, w.length ≤ r := by
  have hd := mem_intrinsicBall.mp h
  have hr := reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hd)
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
  exact ⟨w, by exact_mod_cast (show (w.length : ℕ∞) ≤ r from hw ▸ hd)⟩

private theorem walk_edges_witness {V : Type*} {ω η : Config V} {u v : V}
    (w : (openGraph ω).Walk u v) {r : ℕ} (hlen : w.length ≤ r)
    (he : ∀ e ∈ w.edges, e ∈ η) : v ∈ intrinsicBall η u r := by
  have htransfer (e) (hw : e ∈ w.edges) : e ∈ (openGraph η).edgeSet := by
    have hω := w.edges_subset_edgeSet hw
    rw [openGraph, edgeSet_fromEdgeSet] at hω ⊢
    exact ⟨he e hw, hω.2⟩
  apply mem_intrinsicBall.mpr
  exact (edist_le (w.transfer (openGraph η) htransfer)).trans (by
    rw [Walk.length_transfer]
    exact_mod_cast hlen)

/-- Joint ball membership is bounded by the sum of three radius-restricted path probabilities
over the possible branch vertices. -/
theorem law_mem_intrinsicBall_and_mem_intrinsicBall_le {V : Type*} [Countable V]
    (q : Sym2 V → unitInterval) (o x y : V) (r : ℕ) :
    law q {ω | x ∈ intrinsicBall ω o r ∧ y ∈ intrinsicBall ω o r} ≤
      ∑' z, law q {ω | z ∈ intrinsicBall ω o r} *
        law q {ω | x ∈ intrinsicBall ω z r} * law q {ω | y ∈ intrinsicBall ω z r} := by
  classical
  let B (u v : V) : Set (Config V) := {ω | v ∈ intrinsicBall ω u r}
  have hup (u v : V) : IsUpperSet (B u v) :=
    fun _ _ h hmem => intrinsicBall_mono_config h u r hmem
  have hsub : {ω : Config V | x ∈ intrinsicBall ω o r ∧ y ∈ intrinsicBall ω o r} ⊆
      ⋃ z, disjointOccurrence (B o z) (disjointOccurrence (B z x) (B z y)) := by
    intro ω hω
    obtain ⟨p, hp⟩ := exists_walk_of_mem_intrinsicBall hω.1
    obtain ⟨s, hs⟩ := exists_walk_of_mem_intrinsicBall hω.2
    obtain ⟨z, w₀, w₁, w₂, l₀, l₁, l₂, d₀₁, d₀₂, d₁₂⟩ :=
      exists_three_short_walks p s r hp hs
    let F₀ := w₀.edges.toFinset
    let F₁ := w₁.edges.toFinset
    let F₂ := w₂.edges.toFinset
    have hw {u v : V} (w : (openGraph ω).Walk u v) :
        (↑w.edges.toFinset : Config V) ⊆ ω := by
      intro e he
      have h := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [openGraph, edgeSet_fromEdgeSet] at h
      exact h.1
    have hdis {u v a b : V} {w : (openGraph ω).Walk u v} {w' : (openGraph ω).Walk a b}
        (h : w.edges.Disjoint w'.edges) :
        Disjoint (↑w.edges.toFinset : Config V) (↑w'.edges.toFinset : Config V) :=
      Set.disjoint_left.2 fun e he => h (List.mem_toFinset.mp he) ∘ List.mem_toFinset.mp
    refine Set.mem_iUnion.2 ⟨z, (mem_disjointOccurrence_iff_open (hup o z)
      (isUpperSet_disjointOccurrence (hup z x) (hup z y)) ω).2
      ⟨↑F₀, ↑F₁ ∪ ↑F₂, F₀.finite_toSet, F₁.finite_toSet.union F₂.finite_toSet,
        disjoint_union_right.2 ⟨hdis d₀₁, hdis d₀₂⟩, hw w₀,
        Set.union_subset (hw w₁) (hw w₂), ?_, ?_⟩⟩
    · exact walk_edges_witness w₀ l₀ (fun e he => List.mem_toFinset.mpr he)
    · exact (mem_disjointOccurrence_iff_open (hup z x) (hup z y) _).2
        ⟨↑F₁, ↑F₂, F₁.finite_toSet, F₂.finite_toSet, hdis d₁₂, Set.subset_union_left,
          Set.subset_union_right, walk_edges_witness w₁ l₁ (fun e he => List.mem_toFinset.mpr he),
          walk_edges_witness w₂ l₂ (fun e he => List.mem_toFinset.mpr he)⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun z => ?_))
  rw [mul_assoc]
  exact (countable_profile_bk q (hup o z) (isUpperSet_disjointOccurrence (hup z x) (hup z y))).trans
    (mul_le_mul' le_rfl (countable_profile_bk q (hup z x) (hup z y)))

/-- The square of ball volume counts ordered pairs of vertices in the ball. -/
theorem lintegral_encard_intrinsicBall_sq {V : Type*} [Countable V]
    (μ : Measure (Config V)) (o : V) (r : ℕ) :
    (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ^ 2 ∂μ) =
      ∑' x, ∑' y, μ {ω | x ∈ intrinsicBall ω o r ∧ y ∈ intrinsicBall ω o r} := by
  let event (x : V) : Set (Config V) := {ω | x ∈ intrinsicBall ω o r}
  have hm (x : V) : MeasurableSet (event x) := measurableSet_edist_le o x r
  calc
    _ = ∫⁻ ω, ∑' x, ∑' y, (event x ∩ event y).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
      apply lintegral_congr
      intro ω
      change (({x | (openGraph ω).edist o x ≤ r} : Set V).encard : ℝ≥0∞) ^ 2 = _
      rw [encard_ball_eq_tsum, pow_two, ← ENNReal.tsum_mul_right]
      congr 1
      ext x
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      by_cases hx : ω ∈ event x <;> by_cases hy : ω ∈ event y <;>
        simp only [event, intrinsicBall, Set.mem_ofPred_eq] at hx hy ⊢ <;>
        simp [hx, hy]
    _ = _ := by
      rw [lintegral_tsum fun x =>
        (Measurable.tsum fun y => measurable_const.indicator ((hm x).inter (hm y))).aemeasurable]
      refine tsum_congr fun x => ?_
      rw [lintegral_tsum fun y =>
        (measurable_const.indicator ((hm x).inter (hm y))).aemeasurable]
      exact tsum_congr fun y => lintegral_indicator_one ((hm x).inter (hm y))

/-- Summing a pointwise three-path bound yields the cubic volume estimate under transitivity. -/
private theorem lintegral_encard_intrinsicBall_sq_le_cube_of_three_path
    {V : Type*} [Countable V] (q : Sym2 V → unitInterval)
    (hq : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, q (Sym2.map σ e) = q e)
    (o : V) (r : ℕ)
    (hthree : ∀ x y : V,
      law q {ω | x ∈ intrinsicBall ω o r ∧ y ∈ intrinsicBall ω o r} ≤
        ∑' z, law q {ω | z ∈ intrinsicBall ω o r} *
          law q {ω | x ∈ intrinsicBall ω z r} * law q {ω | y ∈ intrinsicBall ω z r}) :
    (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ^ 2 ∂law q) ≤
      (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ∂law q) ^ 3 := by
  let a (u v : V) := law q {ω | v ∈ intrinsicBall ω u r}
  let m := ∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ∂law q
  have hmean (u : V) : ∑' v, a u v = m :=
    (lintegral_encard_ball (law q) u r).symm.trans
      (lintegral_encard_ball_eq_of_transitive q hq u o r)
  rw [lintegral_encard_intrinsicBall_sq]
  calc
    _ ≤ ∑' x, ∑' y, ∑' z, a o z * a z x * a z y :=
      tsum_le_tsum (fun x => tsum_le_tsum (hthree x))
    _ = ∑' z, ∑' x, ∑' y, a o z * a z x * a z y := by
      simp_rw [tsum_comm (f := fun y z => a o z * a z _ * a z y)]
      exact tsum_comm
    _ = ∑' z, (a o z * m) * m := by
      refine tsum_congr fun z => ?_
      calc
        _ = ∑' x, (a o z * a z x) * m := by
          congr 1
          ext x
          rw [ENNReal.tsum_mul_left, hmean]
        _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hmean]
    _ = m ^ 3 := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, hmean]
      ring

/-- Under a transitive independent bond law, the second moment of ball volume is at most
the cube of its mean, in the extended nonnegative reals. -/
theorem lintegral_intrinsicBall_sq_le_cube {V : Type*} [Countable V]
    (q : Sym2 V → unitInterval)
    (hq : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, q (Sym2.map σ e) = q e)
    (o : V) (r : ℕ) :
    (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ^ 2 ∂law q) ≤
      (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ∂law q) ^ 3 :=
  lintegral_encard_intrinsicBall_sq_le_cube_of_three_path q hq o r fun x y =>
    law_mem_intrinsicBall_and_mem_intrinsicBall_le q o x y r

end PercLib.Percolation.Bond
