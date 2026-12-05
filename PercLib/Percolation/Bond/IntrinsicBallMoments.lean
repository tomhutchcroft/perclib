/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.IntrinsicBalls
public import PercLib.Percolation.Bond.IntrinsicGeometry.Defs

/-!
# Intrinsic-ball second moments

## Main results

* `lintegral_encard_intrinsicBall_sq` expresses the second moment as a sum of joint
  ball-membership probabilities, allowing infinite volume.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PercLib.Percolation.Bond

/-- The square of ball volume counts ordered pairs of vertices in the ball. -/
theorem lintegral_encard_intrinsicBall_sq {V : Type*} [Countable V]
    (μ : Measure (Config V)) (o : V) (r : ℕ) :
    (∫⁻ ω, ((intrinsicBall ω o r).encard : ℝ≥0∞) ^ 2 ∂μ) =
      ∑' x, ∑' y, μ {ω | x ∈ intrinsicBall ω o r ∧ y ∈ intrinsicBall ω o r} := by
  let event (x : V) : Set (Config V) := {ω | x ∈ intrinsicBall ω o r}
  have hm (x : V) : MeasurableSet (event x) := measurableSet_edist_le o x r
  calc
    _ = ∫⁻ ω, ∑' x, ∑' y, (event x ∩ event y).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
      apply lintegral_congr
      intro ω
      change (({x | (openGraph ω).edist o x ≤ r} : Set V).encard : ℝ≥0∞) ^ 2 = _
      rw [encard_ball_eq_tsum, pow_two, ← ENNReal.tsum_mul_right]
      congr 1
      ext x
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      by_cases hx : ω ∈ event x <;> by_cases hy : ω ∈ event y <;>
        simp only [event, intrinsicBall, Set.mem_ofPred_eq] at hx hy ⊢ <;>
        simp [hx, hy]
    _ = _ := by
      rw [lintegral_tsum fun x =>
        (Measurable.tsum fun y => measurable_const.indicator ((hm x).inter (hm y))).aemeasurable]
      refine tsum_congr fun x => ?_
      rw [lintegral_tsum fun y =>
        (measurable_const.indicator ((hm x).inter (hm y))).aemeasurable]
      exact tsum_congr fun y => lintegral_indicator_one ((hm x).inter (hm y))

end PercLib.Percolation.Bond
