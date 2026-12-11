/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential
import PercLib.Models.NormalizedSmallIntensity

/-!
# Linearisation of the mean number of open bonds

The error from replacing a bond probability by its intensity is bounded by
one half of the squared intensity. The same bound sums over finite families.
-/

open scoped BigOperators

namespace PercLib.Models.LongRange

public section

/-- For a finite family of nonnegative intensities, replacing the bond probabilities
by their linear approximations overestimates their sum by at most a quadratic error. -/
theorem marginal_bond_probability_error {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ β * (∑ i ∈ s, w i) - ∑ i ∈ s, (1 - Real.exp (-(β * w i))) ∧
      β * (∑ i ∈ s, w i) - ∑ i ∈ s, (1 - Real.exp (-(β * w i))) ≤
        (β ^ 2 / 2) * ∑ i ∈ s, w i ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    linarith [Real.add_one_le_exp (-(β * w i))]
  · refine Finset.sum_le_sum fun i hi => ?_
    have h := NormalizedSmallIntensity.mul_one_sub_half_le_one_sub_exp_neg
      (mul_nonneg hβ (hw i hi))
    nlinarith only [h]

end

end PercLib.Models.LongRange
