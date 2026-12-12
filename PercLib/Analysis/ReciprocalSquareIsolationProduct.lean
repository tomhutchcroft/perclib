/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The reciprocal-square isolation product

For reciprocal-square opening probabilities starting at `1 / 2^2`, each
failure probability splits into two ratios of consecutive integers.

## Main results

* `reciprocalSquareIsolation_prod_range` evaluates the finite products.
* `tendsto_reciprocalSquareIsolation_prod_range` gives the limit `1 / 2`.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace PercLib.Analysis

/-- The first `m` reciprocal-square failure factors form two telescoping products. -/
theorem reciprocalSquareIsolation_prod_range (m : ℕ) :
    (∏ j ∈ Finset.range m, (1 - 1 / ((j : ℝ) + 2) ^ 2)) =
      ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
  let f : ℕ → ℝˣ := fun j => Units.mk0 ((j : ℝ) + 1) (by positivity)
  let g : ℕ → ℝˣ := fun j => Units.mk0 ((j : ℝ) + 2) (by positivity)
  have hleft : (∏ j ∈ Finset.range m, ((j : ℝ) + 1) / ((j : ℝ) + 2)) =
      1 / ((m : ℝ) + 1) := by
    have h := congrArg (fun u : ℝˣ => (u : ℝ)) (Finset.prod_range_div' f m)
    norm_num [f, Nat.cast_add, add_assoc] at h ⊢
    exact h
  have hright : (∏ j ∈ Finset.range m, ((j : ℝ) + 3) / ((j : ℝ) + 2)) =
      ((m : ℝ) + 2) / 2 := by
    have h := congrArg (fun u : ℝˣ => (u : ℝ)) (Finset.prod_range_div g m)
    norm_num [g, Nat.cast_add, add_assoc] at h ⊢
    exact h
  calc
    (∏ j ∈ Finset.range m, (1 - 1 / ((j : ℝ) + 2) ^ 2)) =
        ∏ j ∈ Finset.range m,
          (((j : ℝ) + 1) / ((j : ℝ) + 2)) * (((j : ℝ) + 3) / ((j : ℝ) + 2)) := by
      apply Finset.prod_congr rfl
      intro j _
      have hj : (j : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hj]
      ring
    _ = ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
      rw [Finset.prod_mul_distrib, hleft, hright, div_mul_div_comm, one_mul, mul_comm]

example : (∏ j ∈ Finset.range 0, (1 - 1 / ((j : ℝ) + 2) ^ 2)) = 1 := by simp

/-- Along the natural exhaustion the reciprocal-square failure products tend to one half. -/
theorem tendsto_reciprocalSquareIsolation_prod_range :
    Tendsto (fun m : ℕ => ∏ j ∈ Finset.range m, (1 - 1 / ((j : ℝ) + 2) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ))
  rw [mul_zero, add_zero] at h
  refine h.congr fun m => ?_
  rw [reciprocalSquareIsolation_prod_range]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm]
  ring

end PercLib.Analysis
