/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.BranchingRandomWalkMoment

/-! # Independent branching-walk collisions

## Main results

* `lintegral_tsum_mul_prod` evaluates the expected product of two occupation fields
  under the product law, summed over a countable state space.
* `lintegral_collisions_brwMeasure_prod` evaluates critical branching-walk collision
  multiplicity as the product of the two Green functions summed over sites.
* `lintegral_collisions_brwMeasure_prod_same` gives the sum of squares for a common root.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PercLib.Probability

/-- Tonelli and product integration for two nonnegative occupation fields with countably
many sites. The sum and each marginal integral take values in `ℝ≥0∞`. -/
theorem lintegral_tsum_mul_prod {α β S : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable S] (μ : Measure α) (ν : Measure β) [SFinite ν]
    (L : S → α → ℝ≥0∞) (R : S → β → ℝ≥0∞)
    (hL : ∀ y, Measurable (L y)) (hR : ∀ y, Measurable (R y)) :
    (∫⁻ u : α × β, ∑' y, L y u.1 * R y u.2 ∂μ.prod ν) =
      ∑' y, (∫⁻ a, L y a ∂μ) * (∫⁻ b, R y b ∂ν) := by
  have hm (y : S) : Measurable (fun u : α × β => L y u.1 * R y u.2) :=
    ((hL y).comp measurable_fst).mul ((hR y).comp measurable_snd)
  rw [lintegral_tsum (fun y => (hm y).aemeasurable)]
  exact tsum_congr fun y => lintegral_prod_mul (hL y).aemeasurable (hR y).aemeasurable

namespace BranchingRandomWalk

private theorem measurable_total_occupation {S : Type*} [DecidableEq S] (y : S) :
    Measurable (fun ω : ℕ → Config S => ∑' n, ((ω n).count y : ℝ≥0∞)) :=
  Measurable.tsum fun n =>
    (Measurable.of_discrete (f := fun c : Config S => (c.count y : ℝ≥0∞))).comp
      (measurable_pi_apply n)

variable {S : Type*} [Countable S] [DecidableEq S] [MeasurableSpace S]
  [DiscreteMeasurableSpace S]
variable {ξ : Measure ℕ} [IsProbabilityMeasure ξ] {P : Kernel S S} [IsMarkovKernel P]

/-- For two independent critical branching walks, count every pair of visits to a common site,
including repeat visits and generation zero. Its expected multiplicity is the spatial sum of
the products of the two Green functions. The identity is in the extended nonnegative reals. -/
theorem lintegral_collisions_brwMeasure_prod (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x z : S) :
    (∫⁻ u : (ℕ → Config S) × (ℕ → Config S), ∑' y : S,
      (∑' n, ((u.1 n).count y : ℝ≥0∞)) * (∑' n, ((u.2 n).count y : ℝ≥0∞))
      ∂(brwMeasure ξ P x).prod (brwMeasure ξ P z)) =
      ∑' y, (∑' n, (P ^ n) x {y}) * (∑' n, (P ^ n) z {y}) := by
  rw [lintegral_tsum_mul_prod _ _ _ _ measurable_total_occupation measurable_total_occupation]
  simp_rw [lintegral_occupation_brwMeasure_of_mean_eq_one hm]

/-- For independent critical branching walks from the same root, the expected collision
multiplicity is the sum of squares of the Green function. -/
theorem lintegral_collisions_brwMeasure_prod_same (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) :
    (∫⁻ u : (ℕ → Config S) × (ℕ → Config S), ∑' y : S,
      (∑' n, ((u.1 n).count y : ℝ≥0∞)) * (∑' n, ((u.2 n).count y : ℝ≥0∞))
      ∂(brwMeasure ξ P x).prod (brwMeasure ξ P x)) =
      ∑' y, (∑' n, (P ^ n) x {y}) ^ 2 := by
  simpa only [sq] using lintegral_collisions_brwMeasure_prod (P := P) hm x x

end BranchingRandomWalk
end PercLib.Probability
