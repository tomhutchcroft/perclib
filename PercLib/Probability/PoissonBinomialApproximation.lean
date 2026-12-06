/-
Copyright (c) 2026 The PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.SmallRate
public import TauCeti.Probability.Distributions.Poisson.Sum
public import Mathlib.Topology.MetricSpace.Basic

/-! # Poisson approximation for finite Bernoulli sums

## Main results

* `tendsto_measureReal_uniform_of_bound`: a uniform eventwise probability bound tending to zero
  gives convergence uniformly over all measurable events.
* `tendsto_poissonBinomial_error_bound`: convergence of the means and vanishing squared
  probabilities make the eventwise error bound tend to zero.
-/

public section

open Filter MeasureTheory
open scoped Topology

/-- If every eventwise probability difference is bounded by a sequence tending to zero, the
differences tend uniformly to zero over all events. -/
theorem tendsto_measureReal_uniform_of_bound {μ ν : ℕ → Measure ℕ} {b : ℕ → ℝ}
    (hbound : ∀ n A, |(μ n).real A - (ν n).real A| ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ A, |(μ n).real A - (ν n).real A| < ε := by
  intro ε hε
  filter_upwards [hb.eventually (Metric.ball_mem_nhds 0 hε)] with n hn A
  have hn := Metric.mem_ball.mp hn
  have hn' : b n < ε := by
    rw [dist_eq_norm, Real.norm_eq_abs, sub_zero] at hn
    exact (abs_lt.mp hn).2
  exact (hbound n A).trans_lt hn'

/-- The error term in the Poisson-binomial approximation tends to zero when the means converge
and the sums of squared probabilities vanish. -/
theorem tendsto_poissonBinomial_error_bound {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (p : ∀ n, ι n → unitInterval) {r : ℝ}
    (hmean : Tendsto (fun n => ∑ i, (p n i : ℝ)) atTop (𝓝 r))
    (hsquare : Tendsto (fun n => ∑ i, (p n i : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => |(∑ i, (p n i : ℝ)) - r| + ∑ i, (p n i : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hdiff : Tendsto (fun n => (∑ i, (p n i : ℝ)) - r) atTop (𝓝 0) := by
    simpa using hmean.sub_const r
  have habs : Tendsto (fun n => |(∑ i, (p n i : ℝ)) - r|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      continuous_abs.continuousAt.tendsto.comp hdiff
  simpa using habs.add hsquare

