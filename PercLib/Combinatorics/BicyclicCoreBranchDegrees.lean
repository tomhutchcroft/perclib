/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Branch degrees of a finite bicyclic core

When the edge count exceeds the vertex count by one and every vertex has
degree at least two, the degree-sum identity leaves two units of excess.
These units occur either at one vertex or at two distinct vertices.
-/

@[expose] public section

open Finset

namespace PercLib.Combinatorics

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree excess above two has total two when the edge count is one
more than the vertex count and the minimum degree is at least two. -/
theorem bicyclic_core_degree_excess_sum
    (hedge : G.edgeFinset.card = Fintype.card V + 1)
    (hmin : ∀ x, 2 ≤ G.degree x) :
    (∑ x, (G.degree x - 2)) = 2 := by
  have hsum : (∑ x, (G.degree x - 2 + 2)) = ∑ x, G.degree x :=
    sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hmin x)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    G.sum_degrees_eq_twice_card_edges, hedge] at hsum
  change (∑ x, (G.degree x - 2)) + Fintype.card V * 2 = 2 * (Fintype.card V + 1) at hsum
  omega

/-- The two units of degree excess give one degree-four vertex or two
distinct degree-three vertices. All other vertices have degree two. -/
theorem bicyclic_core_branch_degrees
    (hedge : G.edgeFinset.card = Fintype.card V + 1)
    (hmin : ∀ x, 2 ≤ G.degree x) :
    (∃ x, G.degree x = 4 ∧ ∀ z, z ≠ x → G.degree z = 2) ∨
      ∃ x y, x ≠ y ∧ G.degree x = 3 ∧ G.degree y = 3 ∧
        ∀ z, z ≠ x → z ≠ y → G.degree z = 2 := by
  classical
  have hsum := bicyclic_core_degree_excess_sum G hedge hmin
  have hmax (x : V) : G.degree x ≤ 4 := by
    have hle : G.degree x - 2 ≤ ∑ z : V, (G.degree z - 2) :=
      single_le_sum (f := fun z ↦ G.degree z - 2) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
    omega
  by_cases hfour : ∃ x, G.degree x = 4
  · obtain ⟨x, hx⟩ := hfour
    refine Or.inl ⟨x, hx, fun z hz ↦ ?_⟩
    have hsplit := sum_erase_add (s := (univ : Finset V))
      (fun v ↦ G.degree v - 2) (mem_univ x)
    rw [hsum, hx] at hsplit
    have hle : G.degree z - 2 ≤ ∑ v ∈ (univ : Finset V).erase x, (G.degree v - 2) :=
      single_le_sum (f := fun v ↦ G.degree v - 2) (fun _ _ ↦ Nat.zero_le _)
        (mem_erase.mpr ⟨hz, mem_univ z⟩)
    have hminz := hmin z
    omega
  · let B := (univ : Finset V).filter (fun x ↦ G.degree x = 3)
    have hexcess (x : V) : G.degree x - 2 = if G.degree x = 3 then 1 else 0 := by
      have hne : G.degree x ≠ 4 := fun hx ↦ hfour ⟨x, hx⟩
      have hminx := hmin x
      have hmaxx := hmax x
      split <;> omega
    have hcard : B.card = 2 := by
      calc
        B.card = ∑ x : V, (if G.degree x = 3 then (1 : ℕ) else 0) := by simp [B]
        _ = ∑ x : V, (G.degree x - 2) := sum_congr rfl fun x _ ↦ (hexcess x).symm
        _ = 2 := hsum
    obtain ⟨x, y, hxy, hB⟩ := card_eq_two.mp hcard
    have hmem (v : V) : v ∈ B ↔ G.degree v = 3 := by simp [B]
    have hx : G.degree x = 3 := (hmem x).mp (by simp [hB])
    have hy : G.degree y = 3 := (hmem y).mp (by simp [hB])
    refine Or.inr ⟨x, y, hxy, hx, hy, fun z hzx hzy ↦ ?_⟩
    have hne₃ : G.degree z ≠ 3 := fun hz ↦ by
      have hb := (hmem z).mpr hz
      simp [hB, hzx, hzy] at hb
    have hne₄ : G.degree z ≠ 4 := fun hz ↦ hfour ⟨z, hz⟩
    have hminz := hmin z
    have hmaxz := hmax z
    omega

end PercLib.Combinatorics
