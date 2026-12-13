/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # The finite oriented-edge triangle average

## Main results

* `sum_oriented_edge_triangle_eq_sum` rearranges the three finite sums in the
  last pivotal loss, keeping the first kernel argument at the head of the edge.
* `oriented_edge_triangle_le_of_constant` and
  `weighted_oriented_edge_triangle_le_of_constant` give the pointwise and
  nonnegative weighted bounds when the vertex sum is constant.
-/

@[expose] public section

namespace PercLib.Analysis

open scoped BigOperators

/-- Sum the contribution based at `y` over all base vertices to obtain the triangle
sum from the head of each edge to its tail. -/
theorem sum_oriented_edge_triangle_eq_sum {V : Type*} [Fintype V]
    (E : Finset (V × V)) (T : V → V → ℝ) :
    (∑ y : V, ∑ e ∈ E, ∑ w : V, T y e.1 * T e.2 w * T w y) =
      ∑ e ∈ E, ∑ w : V, ∑ y : V, T e.2 w * T w y * T y e.1 := by
  calc
    _ = ∑ e ∈ E, ∑ y : V, ∑ w : V, T y e.1 * T e.2 w * T w y :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun e _ ↦ ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦
        Finset.sum_congr rfl fun y _ ↦ mul_rotate (T y e.1) (T e.2 w) (T w y)

/-- The constant vertex contribution is bounded by the per-edge triangle bound
times the number of oriented edges per vertex. -/
theorem oriented_edge_triangle_le_of_constant {V : Type*} [Fintype V] [Nonempty V]
    (E : Finset (V × V)) (T : V → V → ℝ) {m : ℕ} {η : ℝ}
    (_hE : ∀ e ∈ E, e.1 ≠ e.2) (hcard : E.card = m * Fintype.card V) :
    let F : V → ℝ := fun y ↦ ∑ e ∈ E, ∑ w : V, T y e.1 * T e.2 w * T w y
    let K : V × V → ℝ := fun e ↦ ∑ w : V, ∑ y : V, T e.2 w * T w y * T y e.1
    (∀ y z, F y = F z) → (∀ e ∈ E, K e ≤ η) → ∀ y, F y ≤ (m : ℝ) * η := by
  intro F K hconst htriangle y
  have htotal : (∑ x : V, F x) = (Fintype.card V : ℝ) * F y := by
    calc
      _ = ∑ _ : V, F y := Finset.sum_congr rfl fun x _ ↦ hconst x y
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hpos
  calc
    (Fintype.card V : ℝ) * F y = ∑ x : V, F x := htotal.symm
    _ = ∑ e ∈ E, K e := sum_oriented_edge_triangle_eq_sum E T
    _ ≤ ∑ _ ∈ E, η := Finset.sum_le_sum htriangle
    _ = (Fintype.card V : ℝ) * ((m : ℝ) * η) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_mul]
      ac_rfl

/-- A nonnegative weight preserves the pointwise oriented-edge triangle bound
after summing over the base vertex. -/
theorem weighted_oriented_edge_triangle_le_of_constant
    {V : Type*} [Fintype V] [Nonempty V] (E : Finset (V × V))
    (T : V → V → ℝ) (W : V → ℝ) {m : ℕ} {η : ℝ}
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (hcard : E.card = m * Fintype.card V)
    (hW : ∀ y, 0 ≤ W y) :
    let F : V → ℝ := fun y ↦ ∑ e ∈ E, ∑ w : V, T y e.1 * T e.2 w * T w y
    let K : V × V → ℝ := fun e ↦ ∑ w : V, ∑ y : V, T e.2 w * T w y * T y e.1
    (∀ y z, F y = F z) → (∀ e ∈ E, K e ≤ η) →
      (∑ y : V, W y * F y) ≤ (m : ℝ) * η * ∑ y : V, W y := by
  intro F K hconst htriangle
  have hpoint := oriented_edge_triangle_le_of_constant E T hE hcard hconst htriangle
  calc
    _ ≤ ∑ y : V, (m : ℝ) * η * W y := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [mul_comm (W y)]
      exact mul_le_mul_of_nonneg_right (hpoint y) (hW y)
    _ = _ := (Finset.mul_sum ..).symm

end PercLib.Analysis
