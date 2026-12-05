/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Probability.Moments.Variance

/-!
# Cramér–Rao on a finite sample space

The score represents the derivative of expectation. Centering the statistic and applying
Cauchy–Schwarz gives the information inequality. Applying the same inequality on each fibre
gives monotonicity of Fisher information under a statistic.

## Main results

* `deriv_sum_pmf_mul_eq_sum_score`: the score represents the derivative of expectation.
* `sum_pmf_mul_score_eq_zero`: the score of a normalized family has mean zero.
* `sq_deriv_expectation_le_variance_mul_fisher`: the finite-sum Cramér–Rao inequality.
* `sq_deriv_expectation_le_measure_variance_mul_fisher`: Cramér–Rao with Mathlib variance.
* `deriv_sum_fibre_div_eq_sum_score`: the image score is the mean score on its fibre.
* `sum_fibre_fisher_le`: Fisher information decreases under a statistic.

## References

* H. Cramér, *Mathematical Methods of Statistics*, Princeton University Press, 1946, §32.3.
* C. R. Rao, *Information and the accuracy attainable in the estimation of statistical
  parameters*, Bull. Calcutta Math. Soc. 37 (1945), 81–91.
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, second edition, Springer, 1998,
  §2.5, Theorem 5.10 (The Information Inequality).
-/

public section

open Finset MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [Fintype Ω]

/-- The derivative of an expectation is the expectation of the statistic times the score. -/
theorem deriv_sum_pmf_mul_eq_sum_score (p : ℝ → Ω → ℝ) (θ₀ : ℝ)
    (hpos : ∀ ω, 0 < p θ₀ ω)
    (hdiff : ∀ ω, DifferentiableAt ℝ (fun θ => p θ ω) θ₀) (X : Ω → ℝ) :
    deriv (fun θ => ∑ ω, p θ ω * X ω) θ₀ =
      ∑ ω, p θ₀ ω * (X ω * (deriv (fun θ => p θ ω) θ₀ / p θ₀ ω)) := by
  rw [(HasDerivAt.fun_sum fun ω _ => (hdiff ω).hasDerivAt.mul_const (X ω)).deriv]
  apply sum_congr rfl
  intro ω _
  field_simp [(hpos ω).ne']

/-- A normalized family has mean-zero score. -/
theorem sum_pmf_mul_score_eq_zero (p : ℝ → Ω → ℝ) (θ₀ : ℝ)
    (hpos : ∀ ω, 0 < p θ₀ ω) (hsum : ∀ θ, ∑ ω, p θ ω = 1)
    (hdiff : ∀ ω, DifferentiableAt ℝ (fun θ => p θ ω) θ₀) :
    ∑ ω, p θ₀ ω * (deriv (fun θ => p θ ω) θ₀ / p θ₀ ω) = 0 := by
  have h := deriv_sum_pmf_mul_eq_sum_score p θ₀ hpos hdiff (fun _ => 1)
  simp only [mul_one, one_mul] at h
  rw [show (fun θ => ∑ ω, p θ ω) = fun _ => 1 from funext hsum, deriv_const] at h
  exact h.symm

/-- The finite-family Cramér–Rao inequality. -/
theorem sq_deriv_expectation_le_variance_mul_fisher (p : ℝ → Ω → ℝ) (θ₀ : ℝ)
    (hpos : ∀ ω, 0 < p θ₀ ω) (hsum : ∀ θ, ∑ ω, p θ ω = 1)
    (hdiff : ∀ ω, DifferentiableAt ℝ (fun θ => p θ ω) θ₀) (X : Ω → ℝ) :
    (deriv (fun θ => ∑ ω, p θ ω * X ω) θ₀) ^ 2
      ≤ (∑ ω, p θ₀ ω * (X ω - ∑ ω', p θ₀ ω' * X ω') ^ 2)
        * ∑ ω, (deriv (fun θ => p θ ω) θ₀) ^ 2 / p θ₀ ω := by
  let m := ∑ ω, p θ₀ ω * X ω
  let D (ω : Ω) := deriv (fun θ => p θ ω) θ₀
  have hD : ∑ ω, D ω = 0 := by
    have h := (HasDerivAt.fun_sum fun ω (_ : ω ∈ (univ : Finset Ω)) =>
      (hdiff ω).hasDerivAt).deriv
    rw [show (fun θ => ∑ ω, p θ ω) = fun _ => 1 from funext hsum, deriv_const] at h
    exact h.symm
  have hcenter : deriv (fun θ => ∑ ω, p θ ω * X ω) θ₀ =
      ∑ ω, (X ω - m) * D ω := by
    rw [(HasDerivAt.fun_sum fun ω _ => (hdiff ω).hasDerivAt.mul_const (X ω)).deriv]
    change (∑ ω, D ω * X ω) = _
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hD, mul_zero, sub_zero]
    exact sum_congr rfl fun ω _ => mul_comm _ _
  rw [hcenter]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
  · exact fun ω _ => mul_nonneg (hpos ω).le (sq_nonneg _)
  · exact fun ω _ => div_nonneg (sq_nonneg _) (hpos ω).le
  · intro ω _
    dsimp [D, m]
    apply le_of_eq
    field_simp [(hpos ω).ne']

/-- Cramér–Rao for the variance under the finite sum of weighted Dirac measures. -/
theorem sq_deriv_expectation_le_measure_variance_mul_fisher
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ℝ → Ω → ℝ) (θ₀ : ℝ)
    (hpos : ∀ ω, 0 < p θ₀ ω) (hsum : ∀ θ, ∑ ω, p θ ω = 1)
    (hdiff : ∀ ω, DifferentiableAt ℝ (fun θ => p θ ω) θ₀) (X : Ω → ℝ) :
    (deriv (fun θ => ∑ ω, p θ ω * X ω) θ₀) ^ 2
      ≤ variance X (∑ ω, ENNReal.ofReal (p θ₀ ω) • Measure.dirac ω)
        * ∑ ω, (deriv (fun θ => p θ ω) θ₀) ^ 2 / p θ₀ ω := by
  let μ : Measure Ω := ∑ ω, ENNReal.ofReal (p θ₀ ω) • Measure.dirac ω
  have hint (g : Ω → ℝ) : (∫ ω, g ω ∂μ) = ∑ ω, p θ₀ ω * g ω := by
    change (∫ ω, g ω ∂(∑ ω, ENNReal.ofReal (p θ₀ ω) • Measure.dirac ω)) = _
    rw [integral_finsetSum_measure]
    · apply sum_congr rfl
      intro ω _
      simp [integral_dirac, ENNReal.toReal_ofReal (hpos ω).le]
    · exact fun ω _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change _ ≤ variance X μ * _
  rw [variance_eq_integral (measurable_of_countable X).aemeasurable, hint, hint]
  exact sq_deriv_expectation_le_variance_mul_fisher p θ₀ hpos hsum hdiff X

variable {Y : Type*} [DecidableEq Y]

/-- On each positive-mass fibre, the image score is the conditional mean of the original score. -/
theorem deriv_sum_fibre_div_eq_sum_score (p : ℝ → Ω → ℝ) (θ₀ : ℝ)
    (hpos : ∀ ω, 0 < p θ₀ ω)
    (hdiff : ∀ ω, DifferentiableAt ℝ (fun θ => p θ ω) θ₀) (f : Ω → Y) (y : Y) :
    deriv (fun θ => ∑ ω ∈ univ.filter (fun ω => f ω = y), p θ ω) θ₀ /
        (∑ ω ∈ univ.filter (fun ω => f ω = y), p θ₀ ω) =
      (∑ ω ∈ univ.filter (fun ω => f ω = y),
        p θ₀ ω * (deriv (fun θ => p θ ω) θ₀ / p θ₀ ω)) /
        (∑ ω ∈ univ.filter (fun ω => f ω = y), p θ₀ ω) := by
  rw [(HasDerivAt.fun_sum fun ω _ => (hdiff ω).hasDerivAt).deriv]
  congr 1
  exact sum_congr rfl fun ω _ => (mul_div_cancel₀ _ (hpos ω).ne').symm

/-- Fisher information decreases under a statistic. Zero-mass fibres contribute zero. -/
theorem sum_fibre_fisher_le [Fintype Y] (p : ℝ → Ω → ℝ) (θ₀ : ℝ)
    (hpos : ∀ ω, 0 < p θ₀ ω)
    (hdiff : ∀ ω, DifferentiableAt ℝ (fun θ => p θ ω) θ₀) (f : Ω → Y) :
    (∑ y ∈ univ.filter (fun y => 0 < ∑ ω ∈ univ.filter (fun ω => f ω = y), p θ₀ ω),
        (deriv (fun θ => ∑ ω ∈ univ.filter (fun ω => f ω = y), p θ ω) θ₀) ^ 2 /
        (∑ ω ∈ univ.filter (fun ω => f ω = y), p θ₀ ω))
      ≤ ∑ ω, (deriv (fun θ => p θ ω) θ₀) ^ 2 / p θ₀ ω := by
  let D (ω : Ω) := deriv (fun θ => p θ ω) θ₀
  calc
    _ ≤ ∑ y, ∑ ω ∈ univ.filter (fun ω => f ω = y), D ω ^ 2 / p θ₀ ω := by
      rw [sum_filter]
      apply sum_le_sum
      intro y _
      split_ifs
      · rw [(HasDerivAt.fun_sum fun ω _ => (hdiff ω).hasDerivAt).deriv]
        exact sq_sum_div_le_sum_sq_div _ D fun ω _ => hpos ω
      · exact sum_nonneg fun ω _ => div_nonneg (sq_nonneg _) (hpos ω).le
    _ = _ := sum_fiberwise univ f (fun ω => D ω ^ 2 / p θ₀ ω)

end ProbabilityTheory
