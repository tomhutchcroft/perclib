/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.Basic
public import PercLib.Probability.Cylinder
public import PercLib.Probability.DisjointOccurrence

/-! # Independent continuations can share a path edge

## Main results

* `path_edge_mem_of_conn` identifies the edge used by every connection to the terminal leaf.
* `independent_continuation_shared_edge` gives the positive continuation probability and
  the zero ordinary disjoint-occurrence probability.
-/

@[expose] public section

open Set SimpleGraph MeasureTheory PercLib.Probability
open scoped ENNReal

namespace PercLib.Percolation.Bond

/-- In the path `1–0–2`, any connection to `2` from a different vertex uses the bond
`{0,2}`. The configuration may contain either, both, or neither of the path edges. -/
theorem path_edge_mem_of_conn {ω : Config (Fin 3)}
    (hω : ω ⊆ {s(0, 1), s(0, 2)}) {u : Fin 3} (hu : u ≠ 2)
    (hc : ω ∈ conn u 2) : s(0, 2) ∈ ω := by
  have hr : (openGraph ω).Reachable u 2 := hc
  obtain ⟨p⟩ := hr.symm
  cases p with
  | nil => exact (hu rfl).elim
  | @cons _ v _ hv _ =>
    have he := ((openGraph_adj_iff ω _ _).1 hv).1
    have hxy : s((2 : Fin 3), v) ≠ s(0, 1) := by
      fin_cases v <;> decide
    have heq := (hω he).resolve_left hxy
    exact heq ▸ he

/-- The two physical witnesses cannot be disjoint, even if both path edges are open. -/
theorem not_mem_disjointOccurrence_path {ω : Config (Fin 3)}
    (hω : ω ⊆ {s(0, 1), s(0, 2)}) :
    ω ∉ disjointOccurrence (conn 0 2) (conn 1 2) := by
  have h₀ : IsUpperSet (conn (0 : Fin 3) 2) := fun _ _ h => conn_mono h
  have h₁ : IsUpperSet (conn (1 : Fin 3) 2) := fun _ _ h => conn_mono h
  intro h
  obtain ⟨F, G, _, _, hd, hF, hG, hcF, hcG⟩ :=
    (mem_disjointOccurrence_iff_open h₀ h₁ ω).mp h
  exact Set.disjoint_left.1 hd (path_edge_mem_of_conn (hF.trans hω) (by decide) hcF)
    (path_edge_mem_of_conn (hG.trans hω) (by decide) hcG)

/-- The fixed exploration observes the certain edge `{0,1}` and stops at vertex `1`.
The two continuation configurations keep that edge and use distinct Bernoulli coordinates
for the edge `{0,2}`. In the original law that edge has only one coordinate. -/
theorem independent_continuation_shared_edge (q : unitInterval)
    (hq : 0 < (q : ℝ)) (_hq₁ : (q : ℝ) < 1) :
    let C := fun (w : Set (Fin 2)) (i : Fin 2) =>
      {e : Sym2 (Fin 3) | e = s(0, 1) ∨ i ∈ w ∧ e = s(0, 2)}
    let p := fun e : Sym2 (Fin 3) => if e = s(0, 1) then (1 : unitInterval)
      else if e = s(0, 2) then q else 0
    let qE := (unitInterval.toNNReal q : ℝ≥0∞)
    prodBernoulli (fun _ : Fin 2 => q) {w | C w 0 ∈ conn 0 2 ∧ C w 1 ∈ conn 1 2} = qE ^ 2 ∧
      0 < qE ^ 2 ∧ law p (disjointOccurrence (conn 0 2) (conn 1 2)) = 0 := by
  classical
  intro C p qE
  have hne : (s(0, 2) : Sym2 (Fin 3)) ≠ s(0, 1) := by decide
  have hc (w : Set (Fin 2)) (i : Fin 2) : C w i ⊆ {s(0, 1), s(0, 2)} := by
    intro e he
    rcases he with he | ⟨_, he⟩
    · exact Or.inl he
    · exact Or.inr he
  have hbit (w : Set (Fin 2)) (i : Fin 2) (u : Fin 3) (hu : u = 0 ∨ u = 1) :
      C w i ∈ conn u 2 ↔ i ∈ w := by
    constructor
    · intro h
      have hu₂ : u ≠ 2 := by rcases hu with rfl | rfl <;> decide
      by_contra hi
      have hem := path_edge_mem_of_conn (hc w i) hu₂ h
      simp [C, hi, hne] at hem
    · intro hi
      have ha : C w i ∈ conn 0 2 := mem_conn_of_mem (by decide) (by simp [C, hi])
      rcases hu with rfl | rfl
      · exact ha
      · have hb : C w i ∈ conn 1 0 := by
          rw [conn_symm]
          exact mem_conn_of_mem (by decide) (by simp [C])
        exact conn_trans hb ha
  refine ⟨?_, ?_, ?_⟩
  · have heq : {w | C w 0 ∈ conn 0 2 ∧ C w 1 ∈ conn 1 2} =
        {w | (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ⊆ w} := by
      ext w
      simp [hbit w 0 0 (Or.inl rfl), hbit w 1 1 (Or.inr rfl), Set.insert_subset_iff]
    rw [heq, prodBernoulli_subset]
    simp [qE, pow_two]
  · rw [pos_iff_ne_zero]
    apply pow_ne_zero
    intro h0
    have h0' : unitInterval.toNNReal q = 0 := ENNReal.coe_eq_zero.1 h0
    have hq0 : (q : ℝ) = 0 := congrArg (fun x : NNReal => (x : ℝ)) h0'
    exact hq.ne' hq0
  · have hnull (e : {e : Sym2 (Fin 3) // e ∉ ({s(0, 1), s(0, 2)} : Set _)}) :
        law p {w | e.val ∈ w} = 0 := by
      have he₀ : e.val ≠ s(0, 1) := fun he => e.prop (Or.inl he)
      have he₁ : e.val ≠ s(0, 2) := fun he => e.prop (Or.inr he)
      rw [law, prodBernoulli_setOf_mem]
      simp [p, he₀, he₁]
    refine measure_mono_null (t := ⋃ e : {e : Sym2 (Fin 3) // e ∉
        ({s(0, 1), s(0, 2)} : Set _)}, {w | e.val ∈ w}) ?_ (measure_iUnion_null hnull)
    intro w hw
    by_contra hn
    have hsub : w ⊆ ({s(0, 1), s(0, 2)} : Set (Sym2 (Fin 3))) := by
      intro e he
      by_contra he'
      exact hn (mem_iUnion.mpr ⟨⟨e, he'⟩, he⟩)
    exact not_mem_disjointOccurrence_path hsub hw

end PercLib.Percolation.Bond
