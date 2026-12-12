/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The regular-tree root coefficient at size three

The two shapes of a three-vertex cluster give a sum of two counts, according
to whether the root is its middle vertex or an endpoint.

## Main results

* `regularTreeRoot_sizeThree_cast` evaluates the sum over the reals.
* `regularTreeRoot_sizeThree_mul` identifies the sum with the binomial
  coefficient in the root size law after clearing its denominator.
-/

@[expose] public section

namespace PercLib.Combinatorics

/-- The two shape counts have real sum `(3 / 2) * r * (r - 1)`. -/
theorem regularTreeRoot_sizeThree_cast (r : ℕ) (hr : 2 ≤ r) :
    ((r.choose 2 + r * (r - 1) : ℕ) : ℝ) = (3 / 2) * r * ((r : ℝ) - 1) := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two ℝ,
    Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
  ring

/-- Clearing the size-three root formula's denominator gives the shape count. -/
theorem regularTreeRoot_sizeThree_mul (r : ℕ) (hr : 2 ≤ r) :
    (3 * r - 4) * (r.choose 2 + r * (r - 1)) = r * (3 * r - 3).choose 2 := by
  have h : (((3 * r - 4) * (r.choose 2 + r * (r - 1)) : ℕ) : ℝ) =
      ((r * (3 * r - 3).choose 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, regularTreeRoot_sizeThree_cast r hr,
      Nat.cast_choose_two ℝ, Nat.cast_sub (show 4 ≤ 3 * r by omega),
      Nat.cast_sub (show 3 ≤ 3 * r by omega)]
    push_cast
    ring
  exact_mod_cast h

example : (3 : ℕ).choose 2 + 3 * (3 - 1) = 9 := by
  norm_num [Nat.choose_two_right]

end PercLib.Combinatorics
