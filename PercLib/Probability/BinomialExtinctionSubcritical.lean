/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Strict bounds at a binomial fixed point

The geometric sum at a nontrivial fixed point lies strictly between its
length times the last summand and its length times the first summand.
-/

@[expose] public section

open scoped BigOperators

namespace PercLib.Probability

/-- At a nontrivial binomial fixed point, the tilted derivative is strictly
below one and the unconditioned forward mean is strictly above one. -/
theorem binomialExtinctionTilt_subcritical {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hfix : q = (1 - p + p * q) ^ n) :
    (n : ℝ) * p * (1 - p + p * q) ^ (n - 1) < 1 ∧ 1 < (n : ℝ) * p := by
  let w := 1 - p + p * q
  have hw0 : 0 < w := add_pos_of_pos_of_nonneg (sub_pos.mpr hp1) (mul_nonneg hp0.le hq0)
  have hwsub : 1 - w = p * (1 - q) := by dsimp [w]; ring
  have hw1 : w < 1 := by
    have hgap : 0 < 1 - w := hwsub.symm ▸ mul_pos hp0 (sub_pos.mpr hq1)
    exact sub_pos.mp hgap
  have hfix' : w ^ n = q := hfix.symm
  have hgeom : (∑ i ∈ Finset.range n, w ^ i) * p = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hq1.ne')
    rw [mul_assoc, ← hwsub, geom_sum_mul_neg, hfix', one_mul]
  have hlower : (n : ℝ) * w ^ (n - 1) < ∑ i ∈ Finset.range n, w ^ i := by
    have hlt : (∑ _ ∈ Finset.range n, w ^ (n - 1)) < ∑ i ∈ Finset.range n, w ^ i := by
      apply Finset.sum_lt_sum
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        exact pow_le_pow_of_le_one hw0.le hw1.le (by omega)
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [pow_zero]
        exact pow_lt_one₀ hw0.le hw1 (by omega)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hlt
  have hupper : (∑ i ∈ Finset.range n, w ^ i) < (n : ℝ) := by
    have hlt : (∑ i ∈ Finset.range n, w ^ i) < ∑ _ ∈ Finset.range n, (1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact pow_le_one₀ hw0.le hw1.le
      · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa only [pow_one] using hw1⟩
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hlt
  constructor
  · calc
      (n : ℝ) * p * w ^ (n - 1) = ((n : ℝ) * w ^ (n - 1)) * p := mul_right_comm _ _ _
      _ < (∑ i ∈ Finset.range n, w ^ i) * p := mul_lt_mul_of_pos_right hlower hp0
      _ = 1 := hgeom
  · rw [← hgeom]
    exact mul_lt_mul_of_pos_right hupper hp0

end PercLib.Probability
