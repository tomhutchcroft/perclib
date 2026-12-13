/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

/-! # The polynomial magnetization coefficient for the four-vertex example

The prescribed rational data give a polynomial coefficient whose normalized
magnetization term exceeds one. Taking the positive part before squaring
instead gives a nonpositive coefficient at the same data.
-/

@[expose] public section

namespace PercLib.Analysis

/-- Evaluate the polynomial and positive-part coefficients for the specified
four-vertex data, and compare the polynomial term with the magnetization. -/
theorem k4_magnetization_polynomial_counterexample :
    let m : ℕ := 3
    let p : ℝ := 1 / 2
    let η : ℝ := 549 / 64
    let M : ℝ := 437 / 512
    let χγ : ℝ := 21 / 64
    let κ := fun x : ℝ ↦ (m : ℝ) * p *
      ((m.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (m - 2) * (x ^ 2 - η) - p - η)
    let κpoly := κ (1 - η)
    let κpos := κ (max (1 - η) 0)
    κpoly = 908385 / 65536 ∧
      κpoly * M ^ 2 * χγ / M = 8336249145 / 2147483648 ∧
      1 < κpoly * M ^ 2 * χγ / M ∧
      M < κpoly * M ^ 2 * χγ ∧
      κpos ≤ 0 := by
  intro m p η M χγ κ κpoly κpos
  have hchoose : m.choose 2 = 3 := by decide
  have hpoly : κpoly = 908385 / 65536 := by
    norm_num [κpoly, κ, hchoose, m, p, η]
  have hratio : κpoly * M ^ 2 * χγ / M = 8336249145 / 2147483648 := by
    rw [hpoly]
    norm_num [M, χγ]
  have hstrict : 1 < κpoly * M ^ 2 * χγ / M := by
    rw [hratio]
    norm_num
  have hM : 0 < M := by norm_num [M]
  have hcomparison : M < κpoly * M ^ 2 * χγ := by
    simpa only [one_mul] using (lt_div_iff₀ hM).mp hstrict
  have hcut : max (1 - η) 0 = 0 := max_eq_right (by norm_num [η])
  refine ⟨hpoly, hratio, hstrict, hcomparison, ?_⟩
  change κ (max (1 - η) 0) ≤ 0
  rw [hcut]
  norm_num [κ, hchoose, m, p, η]

end PercLib.Analysis
