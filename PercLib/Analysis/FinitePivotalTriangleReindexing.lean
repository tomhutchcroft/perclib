/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Reindexing the finite pivotal triangle sum

## Main results

* `oriented_edge_triangle_sum_eq_of_perm` preserves the sum under a label
  permutation that preserves the oriented-edge set and the kernel.
* `oriented_edge_triangle_sum_eq_of_transitive_perms` gives constancy when
  such permutations can carry any base vertex to any other.
-/

@[expose] public section

namespace PercLib.Analysis

open scoped BigOperators

/-- A kernel-preserving permutation of the labels induces a reindexing of the
oriented edges and the intermediate vertices in the pivotal triangle sum. -/
theorem oriented_edge_triangle_sum_eq_of_perm {V : Type*} [Fintype V]
    (E : Finset (V × V)) (T : V → V → ℝ) (σ : Equiv.Perm V)
    (hE : ∀ u v, (u, v) ∈ E ↔ (σ u, σ v) ∈ E)
    (hT : ∀ a b, T (σ a) (σ b) = T a b) (y : V) :
    (∑ e ∈ E, ∑ w : V, T (σ y) e.1 * T e.2 w * T w (σ y)) =
      ∑ e ∈ E, ∑ w : V, T y e.1 * T e.2 w * T w y := by
  symm
  refine Finset.sum_equiv (Equiv.prodCongr σ σ) (fun e ↦ hE e.1 e.2) ?_
  intro e _
  refine Fintype.sum_equiv σ _ _ fun w ↦ ?_
  change T y e.1 * T e.2 w * T w y =
    T (σ y) (σ e.1) * T (σ e.2) (σ w) * T (σ w) (σ y)
  rw [hT y e.1, hT e.2 w, hT w y]

/-- If compatible label permutations send every base vertex to every other one,
the oriented-edge pivotal triangle sum is constant. -/
theorem oriented_edge_triangle_sum_eq_of_transitive_perms
    {V : Type*} [Fintype V] (E : Finset (V × V)) (T : V → V → ℝ)
    (htrans : ∀ y z : V, ∃ σ : Equiv.Perm V,
      σ y = z ∧ (∀ u v, (u, v) ∈ E ↔ (σ u, σ v) ∈ E) ∧
      (∀ a b, T (σ a) (σ b) = T a b))
    (y z : V) :
    (∑ e ∈ E, ∑ w : V, T y e.1 * T e.2 w * T w y) =
      ∑ e ∈ E, ∑ w : V, T z e.1 * T e.2 w * T w z := by
  obtain ⟨σ, hσ, hE, hT⟩ := htrans y z
  simpa only [hσ] using (oriented_edge_triangle_sum_eq_of_perm E T σ hE hT y).symm

end PercLib.Analysis
