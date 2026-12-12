/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity

/-!
# Binomial coefficients for regular-tree root progeny

The adjacent binomial recurrence gives the coefficient simplification in the
regular-tree root total progeny law.

## Main results

* `regularTreeRoot_choose_mul` is the natural-number coefficient identity.
* `regularTreeRoot_choose_div` is its real ratio form, with denominators
  formed in the natural numbers.
-/

@[expose] public section

namespace PercLib.Probability

/-- Move from the coefficient at `k - 2` to the one at `k - 1`. -/
theorem regularTreeRoot_choose_mul (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ((n - 1) * k + 2) * (n * k).choose (k - 2) =
      (k - 1) * (n * k).choose (k - 1) := by
  have hprod : (n - 1) * k + k = n * k := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
  have hden : n * k - (k - 2) = (n - 1) * k + 2 := by omega
  have hindex : k - 2 + 1 = k - 1 := by omega
  have hadj := (Nat.choose_succ_right_eq (n * k) (k - 2)).symm
  rw [hindex, hden] at hadj
  simpa only [Nat.mul_comm] using hadj

/-- The adjacent coefficients give the same root-law prefactor after division. -/
theorem regularTreeRoot_choose_div (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ((n * k).choose (k - 2) : ℝ) / ((k - 1 : ℕ) : ℝ) =
      ((n * k).choose (k - 1) : ℝ) / (((n - 1) * k + 2 : ℕ) : ℝ) := by
  have hleft : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < k - 1 by omega)
  have hright : (0 : ℝ) < (((n - 1) * k + 2 : ℕ) : ℝ) := by positivity
  apply (div_eq_div_iff hleft.ne' hright.ne').2
  exact_mod_cast (show (n * k).choose (k - 2) * ((n - 1) * k + 2) =
    (n * k).choose (k - 1) * (k - 1) by
      simpa only [Nat.mul_comm] using regularTreeRoot_choose_mul n k hn hk)

example (n : ℕ) (hn : 1 ≤ n) : (2 * n).choose 1 = 2 * n := by
  have hden : (n - 1) * 2 + 2 = n * 2 := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
  have h := (regularTreeRoot_choose_mul n 2 hn (by decide)).symm
  rw [show (2 : ℕ) - 2 = 0 by decide, show (2 : ℕ) - 1 = 1 by decide,
    Nat.choose_zero_right, Nat.one_mul, Nat.mul_one, hden] at h
  simpa only [Nat.mul_comm n 2] using h

end PercLib.Probability
