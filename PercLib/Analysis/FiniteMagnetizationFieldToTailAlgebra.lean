/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # A finite field estimate and the root-cluster tail

## Main results

* `log_one_div_one_sub_one_div_le` bounds the logarithmic field term at field `1 / k`.
* `finite_magnetization_tail_le_of_field_bound` combines this estimate with the
  marking comparison to bound the root tail.
-/

@[expose] public section

namespace PercLib.Analysis

/-- At field `1 / k` with `k ≥ 2`, the logarithmic comparison is at most `2 / k`. -/
theorem log_one_div_one_sub_one_div_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log (1 / (1 - 1 / (k : ℝ))) ≤ 2 / (k : ℝ) := by
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  let t : ℝ := 1 / (k : ℝ)
  have ht₀ : 0 ≤ t := div_nonneg zero_le_one hk₀.le
  have ht : t ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hk₂
  have hd : 0 < 1 - t := by linarith
  change Real.log (1 / (1 - t)) ≤ 2 / (k : ℝ)
  calc
    Real.log (1 / (1 - t)) ≤ 1 / (1 - t) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hd)
    _ = t / (1 - t) := by
      field_simp
      ring
    _ ≤ t / (1 / 2) := div_le_div_of_nonneg_left ht₀ (by norm_num) (by linarith)
    _ = 2 / (k : ℝ) := by dsimp [t]; ring

/-- The finite field bound and the marking comparison give the numerical root-tail bound. -/
theorem finite_magnetization_tail_le_of_field_bound {k : ℕ} (hk : 2 ≤ k)
    {κ M Q : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) (_hQ : 0 ≤ Q) (hQ₁ : Q ≤ 1)
    (hmark : (1 - Real.exp (-1)) * Q ≤ M)
    (hfield : M ^ 2 ≤ (2 / κ) * Real.log (1 / (1 - 1 / (k : ℝ)))) :
    Q ≤ min 1 (2 / ((1 - Real.exp (-1)) * Real.sqrt (κ * (k : ℝ)))) := by
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hκk : 0 < κ * (k : ℝ) := mul_pos hκ hk₀
  have hsquare : M ^ 2 ≤ 4 / (κ * (k : ℝ)) := calc
    M ^ 2 ≤ (2 / κ) * Real.log (1 / (1 - 1 / (k : ℝ))) := hfield
    _ ≤ (2 / κ) * (2 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (log_one_div_one_sub_one_div_le hk) (by positivity)
    _ = 4 / (κ * (k : ℝ)) := by rw [div_mul_div_comm]; norm_num
  have hsqrt : M ≤ 2 / Real.sqrt (κ * (k : ℝ)) := calc
    M ≤ Real.sqrt (4 / (κ * (k : ℝ))) := (Real.le_sqrt hM (by positivity)).2 hsquare
    _ = 2 / Real.sqrt (κ * (k : ℝ)) := by
      rw [Real.sqrt_div' _ hκk.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hmarkpos : 0 < 1 - Real.exp (-1) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    norm_num
  refine le_min hQ₁ ?_
  rw [mul_comm (1 - Real.exp (-1)), ← div_div]
  exact (le_div_iff₀' hmarkpos).2 (hmark.trans hsqrt)

end PercLib.Analysis
