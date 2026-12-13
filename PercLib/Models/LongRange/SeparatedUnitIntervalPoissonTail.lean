/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.SeparatedUnitIntervalKernelIntegral
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# The Poisson upper tail for separated unit intervals

The Poisson probability of a positive count is the complement of the mass at
zero. Evaluating the inverse-square integral gives the power of the gap ratio.

## Main results

* `poisson_real_Ici_one_separated_unit_intervals` evaluates the tail for every positive gap.
* `poisson_real_Ici_one_separated_unit_intervals_one` gives the factor `(3 / 4)^t`
  at unit gap, with specializations to the product intensity and to zero intensity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PercLib.Models.LongRange

private theorem poisson_real_Ici_one (rate : ℝ≥0) :
    (poissonMeasure rate).real (Set.Ici (1 : ℕ)) = 1 - Real.exp (-(rate : ℝ)) := by
  have hcomp : Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ := by
    ext n
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  rw [hcomp, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    TauCeti.Probability.poissonMeasure_real_singleton_zero]

/-- For every positive gap and nonnegative intensity, the integral gives a
nonnegative Poisson rate and the positive-count probability is the stated
power complement. -/
theorem poisson_real_Ici_one_separated_unit_intervals (g t : ℝ)
    (hg : 0 < g) (ht : 0 ≤ t) :
    let rate := t * (∫ u in (0 : ℝ)..1, ∫ v in 1 + g..2 + g, ((v - u) ^ 2)⁻¹)
    0 ≤ rate ∧
      (poissonMeasure rate.toNNReal).real (Set.Ici (1 : ℕ)) =
        1 - (g * (g + 2) / (1 + g) ^ 2) ^ t := by
  intro rate
  have hrate : rate = t * Real.log ((1 + g) ^ 2 / (g * (g + 2))) := by
    dsimp only [rate]
    rw [PercLib.Analysis.integral_inv_sq_separated_unit_intervals g hg]
  have hden : 0 < g * (g + 2) := by positivity
  have hratio : 1 ≤ (1 + g) ^ 2 / (g * (g + 2)) :=
    (le_div_iff₀ hden).2 (by nlinarith)
  have hnonneg : 0 ≤ rate := by
    rw [hrate]
    exact mul_nonneg ht (Real.log_nonneg hratio)
  have hbase : 0 < g * (g + 2) / (1 + g) ^ 2 := by positivity
  have hlog : Real.log (g * (g + 2) / (1 + g) ^ 2) =
      -Real.log ((1 + g) ^ 2 / (g * (g + 2))) := by
    calc
      _ = Real.log (((1 + g) ^ 2 / (g * (g + 2)))⁻¹) := by rw [inv_div]
      _ = _ := Real.log_inv _
  refine ⟨hnonneg, ?_⟩
  rw [poisson_real_Ici_one, Real.coe_toNNReal rate hnonneg, hrate, Real.rpow_def_of_pos hbase, hlog]
  congr 2
  ring

/-- At unit gap, the integrated kernel is `log (4 / 3)` and the positive-count
probability is `1 - (3 / 4)^t`. -/
theorem poisson_real_Ici_one_separated_unit_intervals_one (t : ℝ) (ht : 0 ≤ t) :
    (poissonMeasure (Real.toNNReal (t * Real.log (4 / 3)))).real (Set.Ici (1 : ℕ)) =
      1 - (3 / 4 : ℝ) ^ t := by
  have h := (poisson_real_Ici_one_separated_unit_intervals 1 t (by norm_num) ht).2
  norm_num at h
  simpa only [PercLib.Analysis.integral_inv_sq_separated_unit_intervals_one] using h

/-- The unit-gap formula in the product intensity convention `t = β * c`. -/
theorem poisson_real_Ici_one_separated_unit_intervals_intensity (β c : ℝ)
    (hβ : 0 ≤ β) (hc : 0 ≤ c) :
    (poissonMeasure (Real.toNNReal (β * c * Real.log (4 / 3)))).real (Set.Ici (1 : ℕ)) =
      1 - (3 / 4 : ℝ) ^ (β * c) :=
  poisson_real_Ici_one_separated_unit_intervals_one (β * c) (mul_nonneg hβ hc)

/-- At zero intensity the unit-gap Poisson law has zero positive-count mass. -/
theorem poisson_real_Ici_one_separated_unit_intervals_zero :
    (poissonMeasure 0).real (Set.Ici (1 : ℕ)) = 0 := by
  simpa only [zero_mul, Real.toNNReal_zero, Real.rpow_zero, sub_self] using
    poisson_real_Ici_one_separated_unit_intervals_one 0 le_rfl

end PercLib.Models.LongRange
