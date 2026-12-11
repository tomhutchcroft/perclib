/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuous truncation of the marginal displacement kernel

A positive lower cutoff on the distance gives a continuous kernel on all
pairs of Euclidean points and preserves the inverse power on separated pairs.
-/

namespace PercLib.Models.LongRange

public section

/-- The inverse power of the distance truncated below at a positive scale
is continuous on the full product, including the diagonal. -/
theorem continuous_separated_kernel_truncation (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      1 / (max δ ‖p.1 - p.2‖) ^ (2 * d)) := by
  have hnorm : Continuous
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  exact continuous_const.div ((continuous_const.max hnorm).pow _) fun p =>
    pow_ne_zero _ (hδ.trans_le (le_max_left _ _)).ne'

/-- At distances at least the cutoff, the truncated kernel equals the
original inverse power of the distance. -/
theorem separated_kernel_truncation_eq {d : ℕ} {δ : ℝ} {u v : EuclideanSpace ℝ (Fin d)}
    (h : δ ≤ ‖u - v‖) :
    1 / (max δ ‖u - v‖) ^ (2 * d) = 1 / ‖u - v‖ ^ (2 * d) := by
  rw [max_eq_right h]

end

end PercLib.Models.LongRange
