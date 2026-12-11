/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Squared cross intensities at the marginal scale

The cardinality bound and the pointwise weight bound give a vanishing
bound on the sum of squared cross intensities and bond probabilities.
-/

open scoped BigOperators

namespace PercLib.Models.LongRange

public section

/-- A family of at most `M * R ^ (2 * d)` weights, each bounded by
`K * (R ^ (2 * d))⁻¹`, has a squared sum bounded at the reciprocal scale. -/
theorem sum_sq_marginal_cross_intensity_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (d : ℕ) {R M K : ℝ} (hR : 0 < R)
    (hc : (s.card : ℝ) ≤ M * R ^ (2 * d))
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ K * (R ^ (2 * d))⁻¹) :
    (∑ i ∈ s, w i ^ 2) ≤ M * K ^ 2 * (R ^ (2 * d))⁻¹ := by
  have hpow : R ^ (2 * d) ≠ 0 := pow_ne_zero _ hR.ne'
  calc
    (∑ i ∈ s, w i ^ 2) ≤ ∑ _ ∈ s, (K * (R ^ (2 * d))⁻¹) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact pow_le_pow_left₀ (hw i hi).1 (hw i hi).2 _
    _ = (s.card : ℝ) * (K * (R ^ (2 * d))⁻¹) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M * R ^ (2 * d)) * (K * (R ^ (2 * d))⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = M * K ^ 2 * (R ^ (2 * d))⁻¹ := by
      field_simp

/-- At nonnegative intensity `β`, the squared bond probabilities obey the
same marginal-scale bound with the additional factor `β ^ 2`. -/
theorem sum_sq_marginal_bond_probability_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (d : ℕ) {R M K β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hc : (s.card : ℝ) ≤ M * R ^ (2 * d))
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ K * (R ^ (2 * d))⁻¹) :
    (∑ i ∈ s, (1 - Real.exp (-(β * w i))) ^ 2) ≤
      β ^ 2 * (M * K ^ 2 * (R ^ (2 * d))⁻¹) := by
  calc
    (∑ i ∈ s, (1 - Real.exp (-(β * w i))) ^ 2) ≤ ∑ i ∈ s, (β * w i) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have ht : 0 ≤ β * w i := mul_nonneg hβ (hw i hi).1
      apply pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
      linarith [Real.add_one_le_exp (-(β * w i))]
    _ = β ^ 2 * ∑ i ∈ s, w i ^ 2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_marginal_cross_intensity_le s w d hR hc hw)
      (sq_nonneg β)

end

end PercLib.Models.LongRange
