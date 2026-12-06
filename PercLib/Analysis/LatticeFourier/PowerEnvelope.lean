/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Basic

/-! # Fourier envelopes for lattice convolution powers

Fourier inversion bounds every coefficient of a convolution power by one normalized
integral over the radian fundamental box.

## Main results

* `norm_latticeConvolutionPow_le_radian_integral` gives the general inversion bound.
-/

@[expose] public section

open MeasureTheory

namespace PercLib.Analysis

/-- Fourier inversion bounds every convolution-power coefficient by the same normalized
integral over the radian fundamental box. -/
theorem norm_latticeConvolutionPow_le_radian_integral {d : ℕ}
    {f : (Fin d → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖) (n : ℕ) (x : Fin d → ℤ) :
    ‖latticeConvolutionPow f n x‖ ≤
      ((2 * Real.pi) ^ d)⁻¹ *
        (∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          ‖latticeFourierRadians f k‖ ^ n) := by
  rw [latticeFourierRadians_inversion (latticeFourier_convolutionPow hf n).1 x,
    Fintype.card_fin, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with k
  rw [latticeFourierRadians_convolutionPow hf n, norm_mul, norm_pow]
  have hre : (∑ i, (k i : ℂ) * (x i : ℂ)) =
      ((∑ i, k i * (x i : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hre, neg_mul, ← mul_neg, ← Complex.ofReal_neg, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

end PercLib.Analysis
