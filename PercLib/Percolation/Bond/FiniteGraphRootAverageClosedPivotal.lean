/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PercLib.Percolation.Bond.FiniteGraphClosedPivotal
public import PercLib.Percolation.Bond.FiniteGraphPivotalOrientations

/-!
# Reindexing closed pivotal sums over oriented graph edges
-/

@[expose] public section

namespace PercLib.Percolation.Bond

variable {V A : Type*} [Fintype V] [AddCommMonoid A]

open Classical in
/-- Grouping the ordered adjacent pairs by their underlying edges partitions their sum. -/
theorem finiteGraph_sum_adjacent_pairs_fiberwise (G : SimpleGraph V) (f : V × V → A) :
    (∑ e ∈ G.edgeFinset, ∑ ab ∈ (Finset.univ : Finset (V × V)).filter
        (fun ab => G.Adj ab.1 ab.2) with s(ab.1, ab.2) = e, f ab) =
      ∑ ab ∈ (Finset.univ : Finset (V × V)).filter (fun ab => G.Adj ab.1 ab.2), f ab := by
  apply Finset.sum_fiberwise_of_maps_to
  intro ab hab
  exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hab).2

open Classical in
/-- The fibre of a graph edge contains precisely its two orientations. -/
theorem finiteGraph_sum_adjacent_pairs_fiber (G : SimpleGraph V) (f : V × V → A)
    {a b : V} (hab : G.Adj a b) :
    (∑ ab ∈ (Finset.univ : Finset (V × V)).filter (fun ab => G.Adj ab.1 ab.2)
        with s(ab.1, ab.2) = s(a, b), f ab) = f (a, b) + f (b, a) := by
  have hfiber : ((Finset.univ : Finset (V × V)).filter (fun ab => G.Adj ab.1 ab.2)).filter
      (fun ab => s(ab.1, ab.2) = s(a, b)) = {(a, b), (b, a)} := by
    ext ab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [@Sym2.mk_eq_mk_iff V ab (a, b)]
    exact ⟨And.right, fun h => ⟨h.elim (fun h => h ▸ hab) (fun h => h ▸ hab.symm), h⟩⟩
  rw [hfiber, Finset.sum_insert, Finset.sum_singleton]
  simp [hab.ne]


open MeasureTheory Set

open Classical in
/-- The root average of the terminal derivatives equals the sum of separated
two-cluster probabilities over ordered adjacent pairs and both terminals. -/
private theorem finiteGraph_rootAverage_sum_deriv (G : SimpleGraph V) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    ((Fintype.card V : ℝ)⁻¹ * ∑ x : V, ∑ y : V,
      (1 - t) * deriv (fun u =>
        (law (homogeneousProfile G (projIcc 0 1 zero_le_one u))).real (conn x y)) t) =
    (Fintype.card V : ℝ)⁻¹ *
      ∑ ab ∈ (Finset.univ : Finset (V × V)).filter (fun ab => G.Adj ab.1 ab.2),
        ∑ x : V, ∑ y : V,
          (law (homogeneousProfile G (projIcc 0 1 zero_le_one t))).real
            (conn ab.1 x ∩ conn ab.2 y ∩ (conn ab.1 ab.2)ᶜ) := by
  let μ := law (homogeneousProfile G (projIcc 0 1 zero_le_one t))
  let Q (ab : V × V) (x y : V) :=
    μ.real (conn ab.1 x ∩ conn ab.2 y ∩ (conn ab.1 ab.2)ᶜ)
  let P (e : Sym2 V) (x y : V) :=
    μ.real {ω | (insert e ω ∈ conn x y ∧ ω \ {e} ∉ conn x y) ∧ e ∉ ω}
  congr 1
  calc
    _ = ∑ x : V, ∑ y : V, ∑ e ∈ G.edgeFinset, P e x y := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hEdges : G.edgeFinset = Finset.univ.filter (· ∈ G.edgeSet) := by
        ext e
        simp
      simpa only [hEdges, P, μ] using finiteGraph_one_sub_mul_deriv_conn G x y ht
    _ = ∑ e ∈ G.edgeFinset, ∑ x : V, ∑ y : V, P e x y := by
      calc
        _ = ∑ x : V, ∑ e ∈ G.edgeFinset, ∑ y : V, P e x y :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      rw [← finiteGraph_sum_adjacent_pairs_fiberwise G (fun ab => ∑ x, ∑ y, Q ab x y)]
      apply Finset.sum_congr rfl
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he
        rw [finiteGraph_sum_adjacent_pairs_fiber G _ hab]
        have hP (x y : V) : P s(a, b) x y = Q (a, b) x y + Q (a, b) y x := by
          have hh := law_closedPivotal_conn_eq_add_orientations G
            (projIcc 0 1 zero_le_one t) x y hab
          simpa [P, Q, μ, Measure.real, ENNReal.toReal_add, measure_ne_top] using
            congrArg ENNReal.toReal hh
        simp only [hP, Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        simp only [Q, conn_symm b a, inter_comm (conn a y) (conn b x)]


open Classical in
/-- The closed-pivotal derivative identity for the mean cluster size of a uniform root. -/
theorem finiteGraph_rootAverage_closedPivotal (G : SimpleGraph V) {t : ℝ}
    (ht : t ∈ Ioo 0 1) :
    (1 - t) * deriv (fun u => (Fintype.card V : ℝ)⁻¹ *
      ∑ x : V, ∑ y : V,
        (law (homogeneousProfile G (projIcc 0 1 zero_le_one u))).real (conn x y)) t =
    (Fintype.card V : ℝ)⁻¹ *
      ∑ ab ∈ (Finset.univ : Finset (V × V)).filter (fun ab => G.Adj ab.1 ab.2),
        ∑ x : V, ∑ y : V,
          (law (homogeneousProfile G (projIcc 0 1 zero_le_one t))).real
            (conn ab.1 x ∩ conn ab.2 y ∩ (conn ab.1 ab.2)ᶜ) := by
  let f (x y : V) (u : ℝ) :=
    (law (homogeneousProfile G (projIcc 0 1 zero_le_one u))).real (conn x y)
  have hd (x y : V) : HasDerivAt (f x y) (deriv (f x y) t) t := by
    let q (e : Sym2 V) (u : ℝ) := if e ∈ G.edgeSet then u else 0
    let dq (e : Sym2 V) : ℝ := if e ∈ G.edgeSet then 1 else 0
    have hq (e : Sym2 V) : HasDerivAt (q e) (dq e) t := by
      by_cases he : e ∈ G.edgeSet
      · simpa [q, dq, he] using hasDerivAt_id' t
      · simpa [q, dq, he] using hasDerivAt_const t (0 : ℝ)
    have hp (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (e : Sym2 V) :
        (homogeneousProfile G (projIcc 0 1 zero_le_one u) e : ℝ) = q e u := by
      by_cases he : e ∈ G.edgeSet
      · simp [q, he, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
      · simp [q, he]
    have h := (PercLib.Probability.FiniteProfile.russo_event_polynomial_and_probability
      q dq t hq (fun u => homogeneousProfile G (projIcc 0 1 zero_le_one u))
      (Ioo 0 1) (hp t ht) hp (A := conn x y) (fun _ _ h => conn_mono h)).2
    exact (h.hasDerivAt (isOpen_Ioo.mem_nhds ht)).differentiableAt.hasDerivAt
  have hsum : HasDerivAt (fun u => ∑ x : V, ∑ y : V, f x y u)
      (∑ x : V, ∑ y : V, deriv (f x y) t) t :=
    HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => hd x y
  change (1 - t) * deriv (fun u => (Fintype.card V : ℝ)⁻¹ *
    ∑ x : V, ∑ y : V, f x y u) t = _
  rw [(hsum.const_mul (Fintype.card V : ℝ)⁻¹).deriv]
  simpa only [← Finset.mul_sum, mul_left_comm] using finiteGraph_rootAverage_sum_deriv G ht

end PercLib.Percolation.Bond
