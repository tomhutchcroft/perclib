/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Signed green-free deletion on short paths

The one-edge example gives a strictly negative loss in the interior of
the parameter range. On the two-edge path, the gap between the proposed
upper bound and the deletion loss factors into nonnegative terms.
-/

@[expose] public section

namespace PercLib.Analysis

/-- The full one-edge probability minus the probability after deleting the other endpoint. -/
theorem green_free_deletion_one_edge_loss (p γ : ℝ) :
    (1 - γ) * (1 - p * γ) - (1 - γ) = -p * γ * (1 - γ) := by
  ring

/-- The one-edge deletion loss is negative for a positive bond probability and
a mark probability strictly between zero and one. -/
theorem green_free_deletion_one_edge_loss_neg {p γ : ℝ}
    (hp : 0 < p) (hγ : 0 < γ) (hγ₁ : γ < 1) :
    (1 - γ) * (1 - p * γ) - (1 - γ) < 0 := by
  rw [green_free_deletion_one_edge_loss]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hγ)
    (sub_pos.mpr hγ₁)

/-- Deleting the middle vertex leaves zero connection probability.
The upper-bound term minus the full connection probability factors as stated. -/
theorem green_free_deletion_two_edge_gap (p q γ : ℝ) :
    p * (1 - γ) ^ 2 * (1 - q * γ) * q - p * q * (1 - γ) ^ 3 =
      p * q * γ * (1 - q) * (1 - γ) ^ 2 := by
  ring

/-- The two-edge upper-bound term dominates the deletion loss for probability inputs. -/
theorem green_free_deletion_two_edge_gap_nonneg {p q γ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hγ : 0 ≤ γ) :
    0 ≤ p * (1 - γ) ^ 2 * (1 - q * γ) * q - p * q * (1 - γ) ^ 3 := by
  rw [green_free_deletion_two_edge_gap]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp hq) hγ) (sub_nonneg.mpr hq₁))
    (sq_nonneg _)

end PercLib.Analysis
