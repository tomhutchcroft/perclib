/-
Copyright (c) 2026 The PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import TauCeti.Probability.Distributions.Bernoulli.Basic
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
open scoped ProbabilityTheory Topology unitInterval

private theorem measureReal_inter_Iio_two {μ : Measure ℕ} [SigmaFinite μ] (A : Set ℕ)
    [DecidablePred (· ∈ A)] :
    μ.real (A ∩ Set.Iio 2) =
      (if 0 ∈ A then μ.real {0} else 0) + (if 1 ∈ A then μ.real {1} else 0) := by
  classical
  let s := ({0, 1} : Finset ℕ).filter (fun n => n ∈ A)
  have hs : A ∩ Set.Iio 2 = (s : Set ℕ) := by
    ext n
    simp only [s, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, hn⟩
      exact ⟨by omega, hA⟩
    · rintro ⟨h, hA⟩
      rcases h with rfl | rfl <;> simp_all
  calc
    μ.real (A ∩ Set.Iio 2) = μ.real (s : Set ℕ) := by rw [hs]
    _ = ∑ n ∈ s, μ.real {n} := (sum_measureReal_singleton s).symm
    _ = (if 0 ∈ A then μ.real {0} else 0) +
        (if 1 ∈ A then μ.real {1} else 0) := by
      by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;>
        simp [s, h0, h1, Finset.filter_insert, Finset.filter_singleton,
          Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty]

private theorem measureReal_inter_Iio_two_add_inter_Ici_two {μ : Measure ℕ}
    [IsFiniteMeasure μ] (A : Set ℕ) :
    μ.real A = μ.real (A ∩ Set.Iio 2) + μ.real (A ∩ Set.Ici 2) := by
  classical
  have hA : A = (A ∩ Set.Iio 2) ∪ (A ∩ Set.Ici 2) := by
    ext n
    by_cases ha : n ∈ A
    · by_cases hn : n < 2
      · simp [ha, hn]
      · have hn' : 2 ≤ n := Nat.le_of_not_lt hn
        simp [ha, hn, hn']
    · simp [ha]
  have hd : Disjoint (A ∩ Set.Iio 2) (A ∩ Set.Ici 2) := by
    rw [Set.disjoint_left]
    intro n h₁ h₂
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici] at h₁ h₂
    omega
  calc
    μ.real A = μ.real ((A ∩ Set.Iio 2) ∪ (A ∩ Set.Ici 2)) :=
      congrArg (fun s : Set ℕ => μ.real s) hA
    _ = μ.real (A ∩ Set.Iio 2) + μ.real (A ∩ Set.Ici 2) :=
      measureReal_union hd MeasurableSet.of_discrete

/-- A single Bernoulli trial differs from a Poisson count of the same mean by at most the
square of its success probability on every event. -/
theorem abs_measureReal_sub_bernoulli_poisson_le (p : unitInterval) (A : Set ℕ) :
    |(ProbabilityTheory.bernoulliMeasure 1 0 p).real A -
        (ProbabilityTheory.poissonMeasure (unitInterval.toNNReal p)).real A| ≤ (p : ℝ) ^ 2 := by
  classical
  let B : Measure ℕ := ProbabilityTheory.bernoulliMeasure 1 0 p
  let P : Measure ℕ := ProbabilityTheory.poissonMeasure (unitInterval.toNNReal p)
  have hBfinite : IsFiniteMeasure B := by
    dsimp [B]
    infer_instance
  have hPfinite : IsFiniteMeasure P := by
    dsimp [P]
    infer_instance
  have hBsig : SigmaFinite B := by
    dsimp [B]
    infer_instance
  have hPsig : SigmaFinite P := by
    dsimp [P]
    infer_instance
  let r : ℝ := (p : ℝ)
  have hr0 : 0 ≤ r := p.2.1
  have hr1 : r ≤ 1 := p.2.2
  have hB0 : B.real {0} = 1 - r := by
    simp [B, r]
  have hB1 : B.real {1} = r := by
    simp [B, r]
  have hBt : B.real (Set.Ici 2) = 0 := by
    simp [B]
  have hBformula : B.real A =
      (if 0 ∈ A then B.real {0} else 0) + (if 1 ∈ A then B.real {1} else 0) := by
    calc
      B.real A = B.real (A ∩ Set.Iio 2) + B.real (A ∩ Set.Ici 2) :=
        @measureReal_inter_Iio_two_add_inter_Ici_two B hBfinite A
      _ = (if 0 ∈ A then B.real {0} else 0) +
          (if 1 ∈ A then B.real {1} else 0) := by
        rw [@measureReal_inter_Iio_two B hBsig A (by infer_instance)]
        have hBtailtop : B (Set.Ici 2) ≠ ⊤ :=
          measure_ne_top_of_subset (Set.subset_univ _) (ne_of_lt hBfinite.measure_univ_lt_top)
        have htail : B.real (A ∩ Set.Ici 2) = 0 :=
          measureReal_mono_null Set.inter_subset_right hBt hBtailtop
        rw [htail]
        simp
  have hP0 : P.real {0} = Real.exp (-r) := by
    simpa [P, r, unitInterval.coe_toNNReal] using
      TauCeti.Probability.poissonMeasure_real_singleton_zero (unitInterval.toNNReal p)
  have hP1err : |P.real {1} - r| ≤ r ^ 2 := by
    simpa [P, r, unitInterval.coe_toNNReal] using
      TauCeti.Probability.abs_poissonMeasure_real_singleton_one_sub_le
        (unitInterval.toNNReal p)
  have htail : P.real (Set.Ici 2) ≤ r ^ 2 / 2 := by
    simpa [P, r, unitInterval.coe_toNNReal] using
      TauCeti.Probability.poissonMeasure_real_Ici_two_le (unitInterval.toNNReal p)
  have htotal : P.real {0} + P.real {1} + P.real (Set.Ici 2) = 1 := by
    have hmass : P.real Set.univ = 1 := by simp [P]
    have hsplit := @measureReal_inter_Iio_two_add_inter_Ici_two P hPfinite Set.univ
    have hsmall := @measureReal_inter_Iio_two P hPsig Set.univ (by infer_instance)
    have hsmall' : P.real (Set.Iio 2) = P.real {0} + P.real {1} := by
      simpa using hsmall
    calc
      P.real {0} + P.real {1} + P.real (Set.Ici 2) =
          P.real (Set.Iio 2) + P.real (Set.Ici 2) := by rw [hsmall']
      _ = P.real Set.univ := by simpa using hsplit.symm
      _ = 1 := hmass
  have hP0lower : 1 - r ≤ P.real {0} := by
    rw [hP0]
    exact Real.one_sub_le_exp_neg r
  have hTay : |P.real {0} - (1 - r)| ≤ r ^ 2 := by
    rw [hP0]
    have ht := Real.norm_exp_sub_one_sub_id_le (x := -r) (by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
      exact hr1)
    have heq : Real.exp (-r) - 1 - (-r) = Real.exp (-r) - (1 - r) := by ring
    simpa [Real.norm_eq_abs, abs_of_nonneg hr0, abs_neg, heq] using ht
  have hP1upper : P.real {1} ≤ r := by
    have hexp : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr0)
    rw [show P.real {1} = Real.exp (-r) * r by
      simpa [P, r, unitInterval.coe_toNNReal] using
        ProbabilityTheory.poissonMeasure_real_singleton (unitInterval.toNNReal p) 1]
    nlinarith [mul_nonneg (Real.exp_nonneg (-r)) hr0]
  have hPformula : P.real A =
      (if 0 ∈ A then P.real {0} else 0) + (if 1 ∈ A then P.real {1} else 0) +
        P.real (A ∩ Set.Ici 2) := by
    calc
      P.real A = P.real (A ∩ Set.Iio 2) + P.real (A ∩ Set.Ici 2) :=
        @measureReal_inter_Iio_two_add_inter_Ici_two P hPfinite A
      _ = (if 0 ∈ A then P.real {0} else 0) +
          (if 1 ∈ A then P.real {1} else 0) + P.real (A ∩ Set.Ici 2) := by
        rw [@measureReal_inter_Iio_two P hPsig A (by infer_instance)]
  have htailA0 : 0 ≤ P.real (A ∩ Set.Ici 2) := measureReal_nonneg
  have htailAle : P.real (A ∩ Set.Ici 2) ≤ P.real (Set.Ici 2) :=
    measureReal_mono Set.inter_subset_right
      (measure_ne_top_of_subset (Set.subset_univ _) (ne_of_lt hPfinite.measure_univ_lt_top))
  rw [hBformula, hPformula]
  by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;>
    simp only [h0, h1, ite_true, ite_false, hB0, hB1, hP0]
  · rw [abs_le]
    constructor <;> nlinarith [htotal, htailAle, htail, hr0]
  · rw [abs_le]
    constructor
    · have hP1lo : r - r ^ 2 ≤ P.real {1} := by
        have := (abs_le.mp hP1err).1
        linarith
      nlinarith [htotal, hP1lo, htailAle, htailA0, hr0]
    · nlinarith [hP0lower, htailA0]
  · rw [abs_le]
    constructor
    · nlinarith [hTay, htotal, htailAle, htailA0, hr0]
    · have hP1hi : P.real {1} - r ≤ r ^ 2 := by
        have := (abs_le.mp hP1err).2
        linarith
      have hP1lo : r - r ^ 2 ≤ P.real {1} := by
        have := (abs_le.mp hP1err).1
        linarith
      nlinarith [hP1lo, htailA0, hr0]
  · rw [abs_le]
    constructor
    · nlinarith [htailA0]
    · nlinarith [htailAle, htail, hr0]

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

