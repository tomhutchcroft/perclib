/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Subcubic trees with leaf ports

Attach one port to each vertex of a finite path.
-/

open SimpleGraph Set
open scoped BigOperators

namespace PercLib.Combinatorics

private theorem degree_pathGraph_le_two {k : ℕ} (i : Fin k) :
    (pathGraph k).degree i ≤ 2 := by
  rw [← ncard_neighborSet, ← ncard_image_of_injective _ Fin.val_injective]
  have hsub : Fin.val '' (pathGraph k).neighborSet i ⊆ {(i : ℕ) - 1, (i : ℕ) + 1} := by
    rintro _ ⟨j, hj, rfl⟩
    rcases pathGraph_adj.mp hj with h | h
    · exact Or.inr h.symm
    · exact Or.inl (by omega)
  exact (ncard_le_ncard hsub).trans_eq (ncard_pair (by omega))

public section

/-- A path with one pendant port at every spine vertex gives a finite subcubic tree.
The port degrees are one, and the spine adjacency is the usual adjacency of the
path graph in the order on `Fin k`. For `k = 1` the single port edge is the whole tree. -/
theorem exists_subcubic_leaf_port_tree {k : ℕ} (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin k ⊕ Fin k),
      G.IsTree ∧
      (∀ v, (G.neighborSet v).ncard ≤ 3) ∧
      (∀ i, (G.neighborSet (Sum.inr i)).ncard = 1) ∧
      (∀ i j, G.Adj (Sum.inl i) (Sum.inl j) ↔ (pathGraph k).Adj i j) ∧
      (∀ i v, G.Adj (Sum.inr i) v ↔ v = Sum.inl i) := by
  classical
  let G : SimpleGraph (Fin k ⊕ Fin k) :=
    { Adj := fun x y => match x, y with
        | .inl i, .inl j => (pathGraph k).Adj i j
        | .inl i, .inr j => i = j
        | .inr i, .inl j => i = j
        | .inr _, .inr _ => False
      symm := ⟨by rintro (i | i) (j | j) h <;> first | exact h.symm | exact h⟩
      loopless := ⟨by rintro (i | i) <;> simp⟩ }
  have hport (i : Fin k) (v : Fin k ⊕ Fin k) :
      G.Adj (Sum.inr i) v ↔ v = Sum.inl i := by
    rcases v with j | j
    · change i = j ↔ Sum.inl j = Sum.inl i
      simp [eq_comm]
    · simp [G]
  have hright (i : Fin k) : (G.neighborSet (Sum.inr i)).ncard = 1 := by
    rw [show G.neighborSet (Sum.inr i) = {Sum.inl i} by
      ext v
      exact hport i v, ncard_singleton]
  have hleft (i : Fin k) :
      (G.neighborSet (Sum.inl i)).ncard = (pathGraph k).degree i + 1 := by
    have hset : G.neighborSet (Sum.inl i) =
        Sum.inl '' (pathGraph k).neighborSet i ∪ {Sum.inr i} := by
      ext v
      rcases v with j | j
      · change (pathGraph k).Adj i j ↔ _
        simp [mem_neighborSet]
      · change i = j ↔ _
        simp [eq_comm]
    rw [hset, ncard_union_eq, ncard_image_of_injective _ Sum.inl_injective,
      ncard_neighborSet, ncard_singleton]
    simp
  have hPathTree := isTree_pathGraph.mpr (by omega : k ≠ 0)
  have hconn : G.Connected := by
    let f : pathGraph k →g G := ⟨Sum.inl, fun h => h⟩
    let p : Fin k ⊕ Fin k → Fin k := Sum.elim id id
    have hreach (v : Fin k ⊕ Fin k) : G.Reachable v (Sum.inl (p v)) := by
      rcases v with i | i
      · exact Reachable.rfl
      · exact ((hport i _).mpr rfl).reachable
    rw [connected_iff]
    constructor
    · intro u v
      exact (hreach u).trans
        (((hPathTree.connected (p u) (p v)).map f).trans (hreach v).symm)
    · exact ⟨Sum.inl ⟨0, by omega⟩⟩
  have htree : G.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hleftDegree (i : Fin k) :
        G.degree (Sum.inl i) = (pathGraph k).degree i + 1 := by
      simpa only [ncard_neighborSet] using hleft i
    have hrightDegree (i : Fin k) : G.degree (Sum.inr i) = 1 := by
      simpa only [ncard_neighborSet] using hright i
    -- The spine gains one incidence and the port contributes one at each index.
    have hsum := sum_degrees_eq_twice_card_edges G
    have hsumPath := sum_degrees_eq_twice_card_edges (pathGraph k)
    have hePath := hPathTree.card_edgeFinset
    simp only [Fintype.sum_sum_type, hleftDegree, hrightDegree, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one] at hsum
    rw [Fintype.card_fin] at hePath
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨G, htree, ?_, hright, fun _ _ => Iff.rfl, hport⟩
  rintro (i | i)
  · rw [hleft]
    exact Nat.add_le_add_right (degree_pathGraph_le_two i) 1
  · rw [hright]
    decide

end

end PercLib.Combinatorics
