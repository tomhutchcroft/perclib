/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.BallExploration
public import PercLib.Percolation.Bond.CrossEdge
public import PercLib.Probability.DeterminedIndependence
public import PercLib.Probability.OffspringTransform
public import Mathlib.InformationTheory.Hamming

/-!
# Hypercube frontier collisions

A distance-two pair of frontier vertices may have two undiscovered common
neighbours. An already visited common predecessor reduces this bound to one.

## Main results

* `hammingDist_one_card` gives the degree of a Boolean cube vertex.
* `card_undiscovered_common_neighbours_le` gives the good and bad pair bounds.
* `hypercube_frontier_history_mean` gives the conditional next-sphere mean.
* `hypercube_frontier_history_bounds` gives the ordered collision bound and its good/bad estimate.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set PercLib.Probability
open scoped ENNReal

namespace PercLib.Percolation.Bond

variable {m : ℕ}

private theorem hammingDist_one_iff_update (x y : Fin m → Bool) :
    hammingDist x y = 1 ↔ ∃ i, y = Function.update x i (!x i) := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    have hdiff (j : Fin m) : x j ≠ y j ↔ j = i := by
      have hmem := congrArg (fun s : Finset (Fin m) => j ∈ s) hi
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        Iff.of_eq hmem
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using
        (Bool.eq_not_iff.mpr ((hdiff i).2 rfl).symm)
    · rw [Function.update_of_ne hj, eq_comm]
      exact not_ne_iff.mp (fun h => hj ((hdiff j).1 h))
  · rintro ⟨i, rfl⟩
    unfold hammingDist
    rw [show (Finset.univ.filter (fun j => x j ≠ Function.update x i (!x i) j)) = {i} by
      ext j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_singleton, iff_true]
        exact Bool.self_ne_not _
      · simp [hj, Function.update_of_ne]]
    exact Finset.card_singleton _

private theorem update_not_injective (x : Fin m → Bool) :
    Function.Injective (fun i => Function.update x i (!x i)) := by
  intro i j h
  by_contra hij
  have hh := congrFun h i
  change Function.update x i (!x i) i = Function.update x j (!x j) i at hh
  rw [Function.update_self, Function.update_of_ne hij] at hh
  exact Bool.not_ne_self _ hh

/-- Each vertex of the `m`-cube has exactly `m` neighbours. -/
theorem hammingDist_one_card (x : Fin m → Bool) :
    (Finset.univ.filter (fun y => hammingDist x y = 1)).card = m := by
  classical
  have hs : Finset.univ.filter (fun y => hammingDist x y = 1) =
      Finset.univ.image (fun i => Function.update x i (!x i)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hammingDist_one_iff_update]
    exact exists_congr fun _ => eq_comm
  rw [hs, Finset.card_image_of_injective _ (update_not_injective x), Finset.card_univ,
    Fintype.card_fin]

private theorem common_neighbour_coordinates {x y z : Fin m → Bool} (hxy : x ≠ y)
    (hx : hammingDist x z = 1) (hy : hammingDist y z = 1) :
    ∃ i j : Fin m, i ≠ j ∧ z = Function.update x i (!x i) ∧
      z = Function.update y j (!y j) ∧
      ∀ k, x k ≠ y k ↔ k = i ∨ k = j := by
  obtain ⟨i, hi⟩ := (hammingDist_one_iff_update x z).mp hx
  obtain ⟨j, hj⟩ := (hammingDist_one_iff_update y z).mp hy
  have hij : i ≠ j := by
    intro h
    subst j
    apply hxy
    funext k
    have he := congrFun (hi.symm.trans hj) k
    by_cases hk : k = i
    · subst k
      cases hx : x i <;> cases hy : y i <;> simp_all
    · simpa only [Function.update_of_ne hk] using he
  refine ⟨i, j, hij, hi, hj, fun k => ?_⟩
  have he := congrFun (hi.symm.trans hj) k
  rcases eq_or_ne k i with rfl | hki
  · rw [Function.update_self, Function.update_of_ne hij] at he
    simp only [true_or, iff_true]
    rw [← he]
    exact Bool.self_ne_not _
  rcases eq_or_ne k j with rfl | hkj
  · rw [Function.update_of_ne hij.symm, Function.update_self] at he
    simp only [or_true, iff_true]
    rw [he]
    exact Bool.not_ne_self _
  · rw [Function.update_of_ne hki, Function.update_of_ne hkj] at he
    simp [hki, hkj, he]

/-- Distinct vertices of a Boolean cube with a common neighbour have Hamming distance two. -/
theorem hammingDist_two_of_common_neighbour {x y z : Fin m → Bool} (hxy : x ≠ y)
    (hx : hammingDist x z = 1) (hy : hammingDist y z = 1) :
    hammingDist x y = 2 := by
  classical
  obtain ⟨i, j, hij, _, _, h⟩ := common_neighbour_coordinates hxy hx hy
  unfold hammingDist
  rw [show Finset.univ.filter (fun k => x k ≠ y k) = {i, j} by
    ext k
    simp [h k]]
  simp [hij]

/-- The number of common neighbours outside any visited set is at most two.
If a common neighbour has already been visited, the bound improves to one. -/
theorem card_undiscovered_common_neighbours_le (B : Finset (Fin m → Bool))
    {x y : Fin m → Bool} (hxy : x ≠ y) :
    let C := (Finset.univ \ B).filter (fun z => hammingDist x z = 1 ∧ hammingDist y z = 1)
    C.card ≤ 2 ∧ (∀ z ∈ B, hammingDist x z = 1 → hammingDist y z = 1 → C.card ≤ 1) := by
  classical
  intro C
  let S := Finset.univ.filter (fun z => hammingDist x z = 1 ∧ hammingDist y z = 1)
  have hS : S.card ≤ 2 := by
    by_cases h0 : S = ∅
    · simp [h0]
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hw' := (Finset.mem_filter.mp hw).2
    let D := Finset.univ.filter (fun i => x i ≠ y i)
    have hD : D.card = 2 := hammingDist_two_of_common_neighbour hxy hw'.1 hw'.2
    have hsubset : S ⊆ D.image (fun i => Function.update x i (!x i)) := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      obtain ⟨i, j, _, hi, _, h⟩ := common_neighbour_coordinates hxy hz'.1 hz'.2
      exact Finset.mem_image.mpr ⟨i, by simp [D, h i], hi.symm⟩
    exact (Finset.card_le_card hsubset).trans (Finset.card_image_le.trans hD.le)
  have hCS : C ⊆ S := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hz).2⟩
  refine ⟨(Finset.card_le_card hCS).trans hS, fun z hz hx hy => ?_⟩
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩
  have hsub : C ⊆ S.erase z := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, hCS hw⟩
    rintro rfl
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2 hz
  have hle := Finset.card_le_card hsub
  have hcard := Finset.card_erase_add_one hzS
  omega


private theorem cube_adj_iff (ω : Config (Fin m → Bool)) (x y : Fin m → Bool) :
    let K := SimpleGraph.fromRel (fun (u v : Fin m → Bool) => hammingDist u v = 1)
    (openGraph (ω ∩ K.edgeSet)).Adj x y ↔ s(x, y) ∈ ω ∧ hammingDist x y = 1 := by
  dsimp
  rw [openGraph_adj_iff, Set.mem_inter_iff, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj,
    hammingDist_comm y x, or_self]
  refine ⟨fun h => ⟨h.1.1, h.1.2.2⟩, fun h => ?_⟩
  have hne : x ≠ y := by
    rintro rfl
    simpa using h.2
  exact ⟨⟨h.1, hne, h.2⟩, hne⟩

private theorem sphere_succ_iff_frontier {V : Type*} (G : SimpleGraph V) (o v : V) (r : ℕ)
    (hv : ¬ G.edist o v ≤ (r + 1 : ℕ)) :
    G.edist o v = (r + 2 : ℕ) ↔
      ∃ x, G.edist o x = (r + 1 : ℕ) ∧ G.Adj x v := by
  change G.edist o v = ((r + 1) + 1 : ℕ) ↔ _
  rw [edist_eq_succ_iff, and_iff_left hv, edist_le_succ_iff]
  constructor
  · rintro (rfl | ⟨x, hxv, hx⟩)
    · exact (hv (by simp)).elim
    refine ⟨x, (edist_eq_succ_iff G o x r).2 ⟨hx, fun hx' => ?_⟩, hxv⟩
    exact hv ((edist_le_succ_iff G o v r).2 (Or.inr ⟨x, hxv, hx'⟩))
  · rintro ⟨x, hx, hxv⟩
    exact Or.inr ⟨x, hxv, hx.le⟩

private theorem law_exists_open_inter (p : unitInterval) {R : Set (Sym2 (Fin m → Bool))}
    {H : Set (Config (Fin m → Bool))} (hH : MeasurableSet H)
    (hHd : ∀ ω, ω ∈ H ↔ ω ∩ R ∈ H) (D : Finset (Sym2 (Fin m → Bool)))
    (hD : Disjoint R (D : Set (Sym2 (Fin m → Bool)))) :
    (law (fun _ => p)).real ({ω | ∃ e ∈ D, e ∈ ω} ∩ H) =
      (law (fun _ => p)).real H * (1 - (1 - (p : ℝ)) ^ D.card) := by
  let E : Set (Config (Fin m → Bool)) := {ω | ∃ e ∈ D, e ∈ ω}
  have hEd (ω : Config (Fin m → Bool)) : ω ∈ E ↔ ω ∩ ↑D ∈ E := by
    constructor
    · rintro ⟨e, he, hω⟩
      exact ⟨e, he, hω, he⟩
    · rintro ⟨e, he, hω, _⟩
      exact ⟨e, he, hω⟩
  have hE := measurableSet_of_determined_finite (Finset.finite_toSet D) hEd
  have hEc : Eᶜ = {ω | ∀ e ∈ D, e ∉ ω} := by ext ω; simp [E]
  have hclosed : law (fun _ => p) Eᶜ =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ D.card := by
    rw [hEc, law_all_closed_eq, Finset.prod_const]
  have hprob : law (fun _ => p) E = 1 - law (fun _ => p) Eᶜ := by
    simpa using prob_compl_eq_one_sub (μ := law (fun _ => p)) hE.compl
  have hmul : law (fun _ => p) (E ∩ H) =
      law (fun _ => p) E * law (fun _ => p) H :=
    prodBernoulli_inter_of_determined_inter _ _ _ hD.symm hE hH hEd hHd
  change (law (fun _ => p)).real (E ∩ H) = _
  rw [measureReal_def, hmul, ENNReal.toReal_mul, hprob,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, hclosed]
  simp [measureReal_def, ENNReal.toReal_pow, unitInterval.symm, mul_comm]

/-- The mean size of the next sphere times the history probability is the restricted integral
of its size. A history specifies the states of all cube edges touching the ball of radius
`r` in a reference configuration. On a positive-probability history the conditional mean
is obtained by dividing by the history probability. This identity also holds on null
histories and for `p = 0` or `p = 1`. -/
theorem hypercube_frontier_history_mean (p : unitInterval) (o : Fin m → Bool)
    (r : ℕ) (ω₀ : Config (Fin m → Bool)) :
    let K := SimpleGraph.fromRel (fun (x y : Fin m → Bool) => hammingDist x y = 1)
    let G := fun ω => openGraph (ω ∩ K.edgeSet)
    let A : Set (Fin m → Bool) := {x | (G ω₀).edist o x ≤ r}
    let R : Set (Sym2 (Fin m → Bool)) := {e | ∃ x ∈ A, x ∈ e}
    let H : Set (Config (Fin m → Bool)) :=
      {ω | (ω ∩ K.edgeSet) ∩ R = (ω₀ ∩ K.edgeSet) ∩ R}
    let U := Finset.univ.filter (fun v => ¬ (G ω₀).edist o v ≤ (r + 1 : ℕ))
    let F := Finset.univ.filter (fun x => (G ω₀).edist o x = (r + 1 : ℕ))
    let a := fun v => (F.filter (fun x => hammingDist x v = 1)).card
    let μ := law (fun _ : Sym2 (Fin m → Bool) => p)
    let mass := (∫⁻ ω in H, (({v | (G ω).edist o v = (r + 2 : ℕ)} : Set _).encard :
      ℝ≥0∞) ∂μ).toReal
    let mean := ∑ v ∈ U, (1 - (1 - (p : ℝ)) ^ a v)
    mass = μ.real H * mean ∧ (μ.real H ≠ 0 → mass / μ.real H = mean) := by
  classical
  intro K G A R H U F a μ mass mean
  suffices h : mass = μ.real H * mean by
    exact ⟨h, fun hμ => (div_eq_iff hμ).2 (h.trans (mul_comm _ _))⟩
  dsimp only [mass, mean]
  have hHd (ω : Config (Fin m → Bool)) : ω ∈ H ↔ ω ∩ R ∈ H := by
    change (ω ∩ K.edgeSet) ∩ R = _ ↔ ((ω ∩ R) ∩ K.edgeSet) ∩ R = _
    rw [show ((ω ∩ R) ∩ K.edgeSet) ∩ R = (ω ∩ K.edgeSet) ∩ R by
      ext e; simp only [mem_inter_iff]; tauto]
  have hH := measurableSet_of_determined_finite (Set.toFinite R) hHd
  have hballs (ω : Config (Fin m → Bool)) (hω : ω ∈ H) (j : ℕ) (hj : j ≤ r + 1)
      (v : Fin m → Bool) : (G ω₀).edist o v ≤ j ↔ (G ω).edist o v ≤ j :=
    ball_iff_of_inter_eq (A := A) (Eq.symm hω) o (r := r) (fun _ h => h) j hj v
  let S := fun v => {ω : Config (Fin m → Bool) | (G ω).edist o v = (r + 2 : ℕ)}
  have hS (v : Fin m → Bool) : MeasurableSet (S v) :=
    measurableSet_of_determined_finite (Set.toFinite (K.edgeSet)) fun ω => by
      change (openGraph (ω ∩ K.edgeSet)).edist o v = _ ↔
        (openGraph ((ω ∩ K.edgeSet) ∩ K.edgeSet)).edist o v = _
      rw [Set.inter_assoc, Set.inter_self]
  have hsum : (∫⁻ ω in H, (({v | (G ω).edist o v = (r + 2 : ℕ)} : Set _).encard :
      ℝ≥0∞) ∂μ) = ∑ v, μ (S v ∩ H) := by
    have hcard (ω : Config (Fin m → Bool)) :
        (({v | (G ω).edist o v = (r + 2 : ℕ)} : Set _).encard : ℝ≥0∞) =
          ∑ v, (S v).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      rw [← ENNReal.tsum_set_one]
      calc
        _ = ∑' v, (S v).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
          _root_.tsum_subtype {v | (G ω).edist o v = (r + 2 : ℕ)} (fun _ => (1 : ℝ≥0∞))
        _ = _ := tsum_fintype _
    simp_rw [hcard]
    rw [lintegral_finsetSum]
    · exact Finset.sum_congr rfl fun v _ =>
        (lintegral_indicator_one (μ := μ.restrict H) (hS v)).trans (Measure.restrict_apply (hS v))
    · exact fun v _ => measurable_const.indicator (hS v)
  rw [hsum, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.mul_sum]
  change ∑ v, (μ (S v ∩ H)).toReal =
    ∑ v ∈ Finset.univ.filter _, μ.real H * (1 - (1 - (p : ℝ)) ^ a v)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : ¬ (G ω₀).edist o v ≤ (r + 1 : ℕ)
  · simp only [hv]
    let W := F.filter (fun x => hammingDist x v = 1)
    let D := W.image (fun x => s(x, v))
    have hD : Disjoint R (D : Set (Sym2 (Fin m → Bool))) := by
      refine Set.disjoint_left.2 fun e he heD => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp heD)
      have hxF := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      rcases (mem_touching_iff A x v).mp he with hxA | hvA
      · exact ((edist_eq_succ_iff _ o x r).mp hxF).2 hxA
      · exact hv (le_trans hvA (by exact_mod_cast Nat.le_succ r))
    have hcard : D.card = a v := by
      apply Finset.card_image_of_injective
      intro x y h
      rcases Sym2.eq_iff.mp h with ⟨hxy, _⟩ | ⟨hxv, hvy⟩
      · exact hxy
      · exact hxv.trans hvy
    have heq : S v ∩ H = {ω | ∃ e ∈ D, e ∈ ω} ∩ H := by
      ext ω
      refine and_congr_left fun hω => ?_
      change (G ω).edist o v = _ ↔ ∃ e ∈ D, e ∈ ω
      rw [sphere_succ_iff_frontier _ o v r (fun h => hv ((hballs ω hω _ le_rfl v).mpr h))]
      have hfront (x : Fin m → Bool) : (G ω).edist o x = (r + 1 : ℕ) ↔ x ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, edist_eq_succ_iff]
        exact and_congr (hballs ω hω _ le_rfl x).symm
          (not_congr (hballs ω hω _ (Nat.le_succ r) x).symm)
      have hadj (x : Fin m → Bool) : (G ω).Adj x v ↔
          s(x, v) ∈ ω ∧ hammingDist x v = 1 := cube_adj_iff ω x v
      simp only [hadj, hfront, D, W, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, hx, hopen, hadj⟩
        exact ⟨s(x, v), ⟨x, ⟨hx, hadj⟩, rfl⟩, hopen⟩
      · rintro ⟨_, ⟨x, ⟨hx, hadj⟩, rfl⟩, hopen⟩
        exact ⟨x, hx, hopen, hadj⟩
    rw [heq, ← hcard]
    exact law_exists_open_inter _ hH hHd _ hD
  · simp only [hv, ite_false]
    have heq : S v ∩ H = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro ω ⟨hωv, hω⟩
      exact ((edist_eq_succ_iff (G ω) o v (r + 1)).mp hωv).2
        ((hballs ω hω _ le_rfl v).mp (not_not.mp hv))
    simp [heq]


private theorem cubeWeight_adj {x y : Fin m → Bool} (hxy : hammingDist x y = 1) :
    let weight := fun (u : Fin m → Bool) => (Finset.univ.filter (fun i => u i = true)).card
    weight y % 2 = (weight x + 1) % 2 := by
  intro weight
  obtain ⟨i, rfl⟩ := (hammingDist_one_iff_update x y).mp hxy
  let y := Function.update x i (!x i)
  change (Finset.univ.filter (fun i => y i = true)).card % 2 =
    ((Finset.univ.filter (fun i => x i = true)).card + 1) % 2
  cases hi : x i
  · have he : Finset.univ.filter (fun j => y j = true) =
        insert i (Finset.univ.filter (fun j => x j = true)) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [y, hi]
      · simp [y, hj, Function.update_of_ne]
    have hn : i ∉ Finset.univ.filter (fun j => x j = true) := by simp [hi]
    rw [he, Finset.card_insert_of_notMem hn]
  · have he : Finset.univ.filter (fun j => x j = true) =
        insert i (Finset.univ.filter (fun j => y j = true)) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [y, hi]
      · simp [y, hj, Function.update_of_ne]
    have hn : i ∉ Finset.univ.filter (fun j => y j = true) := by simp [y, hi]
    rw [he, Finset.card_insert_of_notMem hn]
    omega

private theorem cubeWeight_walk {G : SimpleGraph (Fin m → Bool)}
    (hG : ∀ {x y}, G.Adj x y → hammingDist x y = 1)
    {x y : Fin m → Bool} (w : G.Walk x y) :
    let weight := fun (u : Fin m → Bool) => (Finset.univ.filter (fun i => u i = true)).card
    weight y % 2 = (weight x + w.length) % 2 := by
  dsimp only
  induction w with
  | nil => simp
  | @cons u v w huv q ih =>
    rw [SimpleGraph.Walk.length_cons, ih]
    have hp := cubeWeight_adj (hG huv)
    dsimp only at hp
    omega

/-- A sphere in a subgraph of the cube contains no pair adjacent in the whole cube. -/
theorem hammingDist_ne_one_of_same_edist {G : SimpleGraph (Fin m → Bool)}
    (hG : ∀ {x y}, G.Adj x y → hammingDist x y = 1) (o : Fin m → Bool) (r : ℕ)
    {x y : Fin m → Bool} (hx : G.edist o x = r) (hy : G.edist o y = r) :
    hammingDist x y ≠ 1 := by
  obtain ⟨wx, hwx⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [hx]; simp)
  obtain ⟨wy, hwy⟩ := SimpleGraph.exists_walk_of_edist_ne_top (by rw [hy]; simp)
  rw [hx] at hwx
  rw [hy] at hwy
  have hnx : wx.length = r := by exact_mod_cast hwx
  have hny : wy.length = r := by exact_mod_cast hwy
  have hpx := cubeWeight_walk hG wx
  have hpy := cubeWeight_walk hG wy
  dsimp only at hpx hpy
  rw [hnx] at hpx
  rw [hny] at hpy
  have hpar := hpx.trans hpy.symm
  intro hxy
  have hstep := cubeWeight_adj hxy
  dsimp only at hstep
  omega

private theorem sum_card_filter_comm {X Y : Type*} (s : Finset X) (t : Finset Y)
    (Q : X → Y → Prop) [DecidableRel Q] :
    (∑ x ∈ s, (t.filter (Q x)).card) = ∑ y ∈ t, (s.filter (fun x => Q x y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem sum_frontier_neighbour_count (A B : Finset (Fin m → Bool))
    (hAB : A ⊆ B) (hF : ∀ x ∈ B \ A, ∀ y ∈ B \ A, hammingDist x y ≠ 1) :
    let F := B \ A
    let U := Finset.univ \ B
    (∑ v ∈ U, ((F.filter (fun x => hammingDist x v = 1)).card : ℝ)) =
      m * F.card - ∑ x ∈ F, ((A.filter (fun y => hammingDist x y = 1)).card : ℝ) := by
  intro F U
  have hcount (x : Fin m → Bool) (hx : x ∈ F) :
      (U.filter (fun y => hammingDist x y = 1)).card +
        (A.filter (fun y => hammingDist x y = 1)).card = m := by
    have hsub : A.filter (fun y => hammingDist x y = 1) ⊆
        Finset.univ.filter (fun y => hammingDist x y = 1) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    have hdiff : (Finset.univ.filter (fun y => hammingDist x y = 1)) \
        (A.filter (fun y => hammingDist x y = 1)) = U.filter (fun y => hammingDist x y = 1) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, U]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨fun hyB => ?_, hadj⟩
        by_cases hyA : y ∈ A
        · exact hnot ⟨hyA, hadj⟩
        · exact hF x hx y (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩) hadj
      · rintro ⟨hyB, hadj⟩
        exact ⟨hadj, fun hy => hyB (hAB hy.1)⟩
    simpa only [hdiff, hammingDist_one_card] using Finset.card_sdiff_add_card_eq_card hsub
  have hswap := sum_card_filter_comm U F (fun v x => hammingDist x v = 1)
  calc
    _ = ∑ x ∈ F, ((U.filter (fun v => hammingDist x v = 1)).card : ℝ) := by exact_mod_cast hswap
    _ = ∑ x ∈ F, ((m : ℝ) - (A.filter (fun y => hammingDist x y = 1)).card) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have h := hcount x hx
      exact eq_sub_of_add_eq (by exact_mod_cast h)
    _ = _ := by simp [Finset.sum_sub_distrib, mul_comm]

private theorem sum_frontier_collisions (F U : Finset (Fin m → Bool)) :
    let a := fun v => (F.filter (fun x => hammingDist x v = 1)).card
    let P := (F.product F).filter (fun xy => hammingDist xy.1 xy.2 = 2)
    let c := fun xy => (U.filter (fun v => hammingDist xy.1 v = 1 ∧ hammingDist xy.2 v = 1)).card
    (∑ v ∈ U, ((a v : ℝ) * a v - a v)) = ∑ xy ∈ P, (c xy : ℝ) := by
  intro a P c
  have h (v : Fin m → Bool) :
      ((F.filter (fun x => hammingDist x v = 1)).offDiag : Finset _) =
        P.filter (fun xy => hammingDist xy.1 v = 1 ∧ hammingDist xy.2 v = 1) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter, P]
    constructor
    · rintro ⟨⟨hxF, hx⟩, ⟨hyF, hy⟩, hxy⟩
      exact ⟨⟨Finset.mem_product.mpr ⟨hxF, hyF⟩,
        hammingDist_two_of_common_neighbour hxy hx hy⟩, hx, hy⟩
    · rintro ⟨⟨hxyF, hxy⟩, hx, hy⟩
      obtain ⟨hxF, hyF⟩ := Finset.mem_product.mp hxyF
      refine ⟨⟨hxF, hx⟩, ⟨hyF, hy⟩, ?_⟩
      rintro rfl
      simp at hxy
  have ha (v : Fin m → Bool) :
      ((a v : ℝ) * a v - a v) = ((P.filter
        (fun xy => hammingDist xy.1 v = 1 ∧ hammingDist xy.2 v = 1)).card : ℝ) := by
    rw [← h v, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  simp_rw [ha]
  exact_mod_cast sum_card_filter_comm U P
    (fun v xy => hammingDist xy.1 v = 1 ∧ hammingDist xy.2 v = 1)

/-- The second-order union bound, with the linear and collision terms counted at the
frontier. The pairs in the collision sum are ordered. -/
theorem hypercube_frontier_mean_lower_bound (p : unitInterval) (A B : Finset (Fin m → Bool))
    (hAB : A ⊆ B) (hF : ∀ x ∈ B \ A, ∀ y ∈ B \ A, hammingDist x y ≠ 1) :
    let F := B \ A
    let U := Finset.univ \ B
    let a := fun v => (F.filter (fun x => hammingDist x v = 1)).card
    let P := (F.product F).filter (fun xy => hammingDist xy.1 xy.2 = 2)
    let c := fun xy => (U.filter (fun v => hammingDist xy.1 v = 1 ∧ hammingDist xy.2 v = 1)).card
    (m : ℝ) * (p : ℝ) * F.card -
      (p : ℝ) * (∑ x ∈ F, ((A.filter (fun y => hammingDist x y = 1)).card : ℝ)) -
      (p : ℝ) ^ 2 / 2 * (∑ xy ∈ P, (c xy : ℝ)) ≤
      ∑ v ∈ U, (1 - (1 - (p : ℝ)) ^ a v) := by
  intro F U a P c
  have hlinear := sum_frontier_neighbour_count A B hAB hF
  have hcollision := sum_frontier_collisions F U
  calc
    _ = ∑ v ∈ U, ((p : ℝ) * a v - (p : ℝ) ^ 2 / 2 * ((a v : ℝ) * a v - a v)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlinear, hcollision]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v _ => ?_
      have h := one_sub_pow_le p.2.1 p.2.2 (a v)
      linarith only [h, show
        ((a v : ℝ) * (a v - 1) / 2) * (p : ℝ) ^ 2 =
          (p : ℝ) ^ 2 / 2 * ((a v : ℝ) * a v - a v) by ring]


/-- A common predecessor in the inner ball leaves at most one undiscovered common neighbour.
Every other distance-two pair contributes at most two. -/
theorem hypercube_frontier_collision_correction_le (p : unitInterval)
    (B F : Finset (Fin m → Bool)) (Good : (Fin m → Bool) × (Fin m → Bool) → Prop)
    [DecidablePred Good]
    (hGood : ∀ xy, Good xy → ∃ z ∈ B, hammingDist xy.1 z = 1 ∧ hammingDist xy.2 z = 1) :
    let P := (F.product F).filter (fun xy => hammingDist xy.1 xy.2 = 2)
    let c := fun xy => ((Finset.univ \ B).filter
      (fun v => hammingDist xy.1 v = 1 ∧ hammingDist xy.2 v = 1)).card
    (p : ℝ) ^ 2 / 2 * (∑ xy ∈ P, (c xy : ℝ)) ≤
      (p : ℝ) ^ 2 / 2 * (P.filter Good).card +
        (p : ℝ) ^ 2 * (P.filter fun xy => ¬ Good xy).card := by
  intro P c
  have hbound : (∑ xy ∈ P, (c xy : ℝ)) ≤
      ∑ xy ∈ P, ((if Good xy then 1 else 2) : ℝ) := by
    refine Finset.sum_le_sum fun xy hxy => ?_
    have hne : xy.1 ≠ xy.2 := by
      have hd := (Finset.mem_filter.mp hxy).2
      rintro he
      rw [he, hammingDist_self] at hd
      contradiction
    have hb := card_undiscovered_common_neighbours_le B hne
    by_cases hg : Good xy
    · obtain ⟨z, hz, h₁, h₂⟩ := hGood xy hg
      have h : c xy ≤ 1 := hb.2 z hz h₁ h₂
      simp only [hg, ite_true]
      exact_mod_cast h
    · have h : c xy ≤ 2 := hb.1
      simp only [hg, ite_false]
      exact_mod_cast h
  have hs : (∑ xy ∈ P, ((if Good xy then 1 else 2) : ℝ)) =
      ((P.filter Good).card : ℝ) + 2 * (P.filter fun xy => ¬ Good xy).card := by
    rw [← Finset.sum_filter_add_sum_filter_not P Good]
    congr 1
    · calc
        _ = ∑ _ ∈ P.filter Good, (1 : ℝ) := by
          exact Finset.sum_congr rfl fun xy hxy => ite_eq_left (Finset.mem_filter.mp hxy).2
        _ = _ := by simp
    · calc
        _ = ∑ _ ∈ P.filter (fun xy => ¬ Good xy), (2 : ℝ) := by
          exact Finset.sum_congr rfl fun xy hxy => ite_eq_right (Finset.mem_filter.mp hxy).2
        _ = _ := by simp [mul_comm]
  calc
    _ ≤ (p : ℝ) ^ 2 / 2 * ∑ xy ∈ P, ((if Good xy then 1 else 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [hs]; ring


open Classical in
/-- At each history, the conditional mean from `hypercube_frontier_history_mean` is bounded
below by the linear term minus the ordered collision correction. The correction itself is
bounded using the numbers of good and bad pairs in the revealed configuration. -/
theorem hypercube_frontier_history_bounds (p : unitInterval) (o : Fin m → Bool) (r : ℕ)
    (ω₀ : Config (Fin m → Bool)) :
    let K := SimpleGraph.fromRel (fun (x y : Fin m → Bool) => hammingDist x y = 1)
    let G := openGraph (ω₀ ∩ K.edgeSet)
    let A := Finset.univ.filter (fun x => G.edist o x ≤ r)
    let B := Finset.univ.filter (fun x => G.edist o x ≤ (r + 1 : ℕ))
    let F := B \ A
    let U := Finset.univ \ B
    let a := fun v => (F.filter (fun x => hammingDist x v = 1)).card
    let P := (F.product F).filter (fun xy => hammingDist xy.1 xy.2 = 2)
    let c := fun xy => (U.filter (fun v => hammingDist xy.1 v = 1 ∧ hammingDist xy.2 v = 1)).card
    let Good := fun (xy : (Fin m → Bool) × (Fin m → Bool)) =>
      ∃ z : Fin m → Bool, G.edist o z = r ∧ s(xy.1, z) ∈ ω₀ ∧ s(xy.2, z) ∈ ω₀ ∧
        hammingDist xy.1 z = 1 ∧ hammingDist xy.2 z = 1
    let correction := (p : ℝ) ^ 2 / 2 * (∑ xy ∈ P, (c xy : ℝ))
    (m : ℝ) * (p : ℝ) * F.card -
      (p : ℝ) * (∑ x ∈ F, ((A.filter (fun y => hammingDist x y = 1)).card : ℝ)) -
      correction ≤ ∑ v ∈ U, (1 - (1 - (p : ℝ)) ^ a v) ∧
    correction ≤
      (p : ℝ) ^ 2 / 2 * (P.filter Good).card +
        (p : ℝ) ^ 2 * (P.filter fun xy => ¬ Good xy).card := by
  classical
  intro K G A B F U a P c Good correction
  have hAB : A ⊆ B := by
    intro x hx
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans (by exact_mod_cast Nat.le_succ r)
  have hFsphere (x : Fin m → Bool) : x ∈ F ↔ G.edist o x = (r + 1 : ℕ) := by
    simp only [F, A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      edist_eq_succ_iff]
  constructor
  · apply hypercube_frontier_mean_lower_bound p A B hAB
    intro x hx y hy
    exact hammingDist_ne_one_of_same_edist
      (fun {x y} h => ((cube_adj_iff ω₀ x y).mp h).2) o (r + 1)
        ((hFsphere x).mp hx) ((hFsphere y).mp hy)
  · apply hypercube_frontier_collision_correction_le p B F Good
    rintro xy ⟨z, hz, _, _, h₁, h₂⟩
    exact ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hz.le.trans (by exact_mod_cast Nat.le_succ r)⟩, h₁, h₂⟩

end PercLib.Percolation.Bond
