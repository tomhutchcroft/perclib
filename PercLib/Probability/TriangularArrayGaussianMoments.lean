/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Lindeberg
public import TauCeti.Probability.Distributions.GeneralizedNormal.Relations

/-! # Gaussian limits for independent triangular arrays

## Main results

* `tendstoInDistribution_sum_of_fourthMoment` derives the Gaussian weak limit from
  the fourth-moment Lyapunov condition.
* `integral_abs_rpow_standardGaussian` evaluates the absolute moments of the limit.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory Topology

namespace PercLib.Probability

/-- For independent centered triangular arrays with unit row variance, a vanishing sum of
fourth moments implies convergence of the row sums to the standard Gaussian. Each row may
live on a different probability space. -/
theorem tendstoInDistribution_sum_of_fourthMoment
    {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → ι n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hL2 : ∀ n i, MemLp (X n i) 2 (P n)) (hL4 : ∀ n i, MemLp (X n i) 4 (P n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P n = 0)
    (hvar : ∀ n, (∑ i, ∫ ω, X n i ω ^ 2 ∂P n) = 1)
    (hfour : Tendsto (fun n => ∑ i, ∫ ω, |X n i ω| ^ 4 ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ i, X n i ω) atTop
      (fun x : ℝ => x) P (gaussianReal 0 1) := by
  refine (HasLaw.id (μ := gaussianReal 0 1)).tendstoInDistribution_sum_of_lindeberg
    hindep hL2 hmean ?_ ?_
  · apply Eventually.of_forall
    intro n
    convert hvar n using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact variance_of_integral_eq_zero (hL2 n i).aestronglyMeasurable.aemeasurable (hmean n i)
  · intro ε hε
    let c : ℝ := (ε ^ 2)⁻¹
    have h₀ (n : ℕ) :
        0 ≤ ∑ i, ∫ ω, {ω | ε ≤ |X n i ω|}.indicator (fun ω => X n i ω ^ 2) ω ∂P n :=
      Finset.sum_nonneg fun i _ => integral_nonneg (indicator_nonneg fun ω _ => sq_nonneg _)
    have hle (n : ℕ) :
        (∑ i, ∫ ω, {ω | ε ≤ |X n i ω|}.indicator (fun ω => X n i ω ^ 2) ω ∂P n) ≤
          c * (∑ i, ∫ ω, |X n i ω| ^ 4 ∂P n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : Integrable (fun ω => X n i ω ^ 2) (P n) := by
        have h := (hL2 n i).integrable_norm_pow' (p := 2)
        simpa only [Real.norm_eq_abs, sq_abs] using h
      have h4 : Integrable (fun ω => |X n i ω| ^ 4) (P n) := by
        simpa only [Real.norm_eq_abs] using (hL4 n i).integrable_norm_pow' (p := 4)
      have hset : NullMeasurableSet {ω | ε ≤ |X n i ω|} (P n) :=
        nullMeasurableSet_le aemeasurable_const
          (continuous_abs.measurable.comp_aemeasurable (hL2 n i).aestronglyMeasurable.aemeasurable)
      rw [← integral_const_mul]
      apply integral_mono (h2.indicator₀ hset) (h4.const_mul c)
      intro ω
      by_cases hh : ε ≤ |X n i ω|
      · rw [Set.indicator_of_mem hh]
        change X n i ω ^ 2 ≤ c * |X n i ω| ^ 4
        rw [show c * |X n i ω| ^ 4 = |X n i ω| ^ 4 / ε ^ 2 by
          simp only [c, div_eq_mul_inv, mul_comm]]
        apply (le_div_iff₀ (sq_pos_of_pos hε)).2
        have hsq := pow_le_pow_left₀ hε.le hh 2
        have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg |X n i ω|)
        calc
          _ ≤ |X n i ω| ^ 2 * |X n i ω| ^ 2 := by simpa only [sq_abs] using hmul
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hh]
        change 0 ≤ c * |X n i ω| ^ 4
        dsimp [c]
        positivity
    exact squeeze_zero h₀ hle (by simpa only [mul_zero] using hfour.const_mul c)

/-- The absolute moment of the standard Gaussian at any real order above minus one. -/
theorem integral_abs_rpow_standardGaussian (r : ℝ) (hr : -1 < r) :
    ∫ x, |x| ^ r ∂gaussianReal 0 1 =
      2 ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hvar : ((Real.sqrt 2 ^ 2 / 2).toNNReal) = 1 := by
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have hg := TauCeti.Probability.generalizedNormalMeasure_two hs 0
  rw [hvar] at hg
  rw [← hg]
  have hi := TauCeti.Probability.integral_rpow_abs_sub_generalizedNormalMeasure
    hs two_pos hr 0
  simp only [sub_zero] at hi
  rw [hi, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  ring_nf

end PercLib.Probability
