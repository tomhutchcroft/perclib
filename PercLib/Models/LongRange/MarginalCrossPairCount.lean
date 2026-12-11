/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import PercLib.Models.LongRange.DegreeCorner
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Counting pairs in scaled lattice windows

Bounded Euclidean windows place their scaled lattice points inside integer boxes
whose side lengths grow at most linearly in the scale.
-/

@[expose] public section

open Filter Set

namespace PercLib.Models.LongRange

/-- Bounded windows in Euclidean dimension `d` have at most order `R ^ (2 * d)`
ordered cross pairs on the lattice as the real scale `R` tends to infinity. -/
theorem eventually_card_product_scaled_lattice_le {d : ℕ} (_hd : 1 ≤ d)
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (U W : ℝ → Finset (Fin d → ℤ))
    (hU : ∀ R > 0, ∀ z ∈ U R,
      (WithLp.toLp 2 (fun i => (z i : ℝ) / R) : EuclideanSpace ℝ (Fin d)) ∈ A)
    (hW : ∀ R > 0, ∀ z ∈ W R,
      (WithLp.toLp 2 (fun i => (z i : ℝ) / R) : EuclideanSpace ℝ (Fin d)) ∈ B) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ R in atTop, (((U R).product (W R)).card : ℝ) ≤ M * R ^ (2 * d) := by
  obtain ⟨C, hC⟩ := (hA.union hB).exists_norm_le
  let K := max C 1
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨(2 * K + 3) ^ (2 * d), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hside : 2 * (⌈K * R⌉₊ : ℝ) + 1 ≤ (2 * K + 3) * R := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hK0 hR0.le)
    nlinarith
  have hcount (V : Finset (Fin d → ℤ)) (hV : ∀ z ∈ V,
      (WithLp.toLp 2 (fun i => (z i : ℝ) / R) : EuclideanSpace ℝ (Fin d)) ∈ A ∪ B) :
      (V.card : ℝ) ≤ ((2 * K + 3) * R) ^ d := by
    have hbox : V ⊆ boxFinset d ⌈K * R⌉₊ := by
      intro z hz
      rw [mem_boxFinset]
      apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2
      intro i
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => (z j : ℝ) / R)
      have hi : ‖(z i : ℝ) / R‖ ≤ K :=
        (PiLp.norm_apply_le x i).trans ((hC x (hV z hz)).trans (le_max_left _ _))
      rw [norm_div, Real.norm_of_nonneg hR0.le, Int.norm_cast_real] at hi
      exact ((div_le_iff₀ hR0).1 hi).trans (Nat.le_ceil _)
    calc
      (V.card : ℝ) ≤ ((boxFinset d ⌈K * R⌉₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hbox
      _ = (2 * (⌈K * R⌉₊ : ℝ) + 1) ^ d := by
        simp [card_boxFinset]
      _ ≤ ((2 * K + 3) * R) ^ d := pow_le_pow_left₀ (by positivity) hside d
  have hleft := hcount (U R) (fun z hz => Or.inl (hU R hR0 z hz))
  have hright := hcount (W R) (fun z hz => Or.inr (hW R hR0 z hz))
  rw [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
  calc
    _ ≤ ((2 * K + 3) * R) ^ d * ((2 * K + 3) * R) ^ d :=
      mul_le_mul hleft hright (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add, ← two_mul, mul_pow]

end PercLib.Models.LongRange
