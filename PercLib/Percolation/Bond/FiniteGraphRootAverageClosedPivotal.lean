/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite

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

end PercLib.Percolation.Bond
