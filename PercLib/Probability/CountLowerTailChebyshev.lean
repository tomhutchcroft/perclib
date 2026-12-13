/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Probability.Moments.Variance

/-! # Lower-tail Chebyshev bounds

For a square-integrable real random variable, the event that it lies below a threshold
strictly smaller than its mean is contained in an absolute-deviation event. If the variance
is at most the positive mean, the resulting bound is at most four divided by the mean
for thresholds at most half the mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PercLib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- A lower-tail Chebyshev bound at a threshold strictly below the mean. -/
theorem measureReal_lt_le_variance_div_sq (hX : MemLp X 2 μ) (r : ℝ)
    (hr : r < ∫ ω, X ω ∂μ) :
    let m := ∫ ω, X ω ∂μ
    μ.real {ω | X ω < r} ≤ variance X μ / (m - r) ^ 2 := by
  intro m
  have hgap : 0 < m - r := sub_pos.mpr hr
  have hsub : {ω | X ω < r} ⊆ {ω | m - r ≤ |X ω - m|} := by
    intro ω hω
    change X ω < r at hω
    change m - r ≤ |X ω - m|
    have hneg := neg_le_abs (X ω - m)
    linarith only [hω, hneg]
  calc
    μ.real {ω | X ω < r} ≤ μ.real {ω | m - r ≤ |X ω - m|} := measureReal_mono hsub
    _ ≤ variance X μ / (m - r) ^ 2 := by
      have hnn : 0 ≤ variance X μ / (m - r) ^ 2 :=
        div_nonneg (variance_nonneg X μ) (sq_nonneg _)
      simpa only [Measure.real, ENNReal.toReal_ofReal hnn] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (meas_ge_le_variance_div_sq hX (c := m - r) hgap)

/-- If the variance is at most the positive mean, the probability of falling below a
threshold at most half the mean is at most four divided by the mean. -/
theorem measureReal_lt_le_four_div_mean (hX : MemLp X 2 μ) (r : ℝ)
    (hm : 0 < ∫ ω, X ω ∂μ) (hvar : variance X μ ≤ ∫ ω, X ω ∂μ)
    (hr : 2 * r ≤ ∫ ω, X ω ∂μ) :
    let m := ∫ ω, X ω ∂μ
    μ.real {ω | X ω < r} ≤ 4 / m := by
  intro m
  have hmp : 0 < m := hm
  have hhalfpos : 0 < m / 2 := by positivity
  have hhalf : m / 2 ≤ m - r := by
    change 2 * r ≤ m at hr
    linarith only [hr]
  have hgap : 0 < m - r := hhalfpos.trans_le hhalf
  have hsquare : (m / 2) ^ 2 ≤ (m - r) ^ 2 :=
    (sq_le_sq₀ hhalfpos.le hgap.le).2 hhalf
  calc
    μ.real {ω | X ω < r} ≤ variance X μ / (m - r) ^ 2 :=
      measureReal_lt_le_variance_div_sq hX r (sub_pos.mp hgap)
    _ ≤ m / (m - r) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ ≤ m / (m / 2) ^ 2 := div_le_div_of_nonneg_left hmp.le (pow_pos hhalfpos 2) hsquare
    _ = 4 / m := by
      field_simp [hmp.ne']
      ring

end PercLib.Probability
