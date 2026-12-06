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
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Topology.MetricSpace.Basic

/-! # Poisson approximation for finite Bernoulli sums

## Main results

* `tendsto_measureReal_uniform_of_bound`: a uniform eventwise probability bound tending to zero
  gives convergence uniformly over all measurable events.
* `abs_measureReal_sub_poisson_le`: Poisson laws with nearby means are close uniformly over events.
* `abs_measureReal_sub_poissonBinomial_le`: a finite Poisson-binomial law is close to the Poisson
  law with the same mean, with error bounded by the sum of squared probabilities.
* `tendsto_poissonBinomial_error_bound`: convergence of the means and vanishing squared
  probabilities make the eventwise error bound tend to zero.
* `tendsto_measureReal_poissonBinomial_uniform`: the Poisson-binomial row laws converge uniformly
  over all count events to a Poisson law when the means converge and squared probabilities vanish.
-/

public section

open Filter MeasureTheory
open scoped ProbabilityTheory Topology NNReal unitInterval

private theorem abs_measureReal_conv_sub_le {μ ν κ : Measure ℕ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    {c : ℝ} (hc : ∀ B, |μ.real B - ν.real B| ≤ c) (A : Set ℕ) :
    |(μ ∗ κ).real A - (ν ∗ κ).real A| ≤ c := by
  classical
  let fμ : ℕ → ℝ := fun x => μ.real {y | x + y ∈ A}
  let fν : ℕ → ℝ := fun x => ν.real {y | x + y ∈ A}
  have hμ0 (x : ℕ) : 0 ≤ fμ x := measureReal_nonneg
  have hν0 (x : ℕ) : 0 ≤ fν x := measureReal_nonneg
  have hμ1 (x : ℕ) : fμ x ≤ 1 := by
    dsimp [fμ]
    calc
      μ.real {y | x + y ∈ A} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hν1 (x : ℕ) : fν x ≤ 1 := by
    dsimp [fν]
    calc
      ν.real {y | x + y ∈ A} ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hfμ : Integrable fμ κ := by
    refine Integrable.of_bound AEStronglyMeasurable.of_discrete 1 ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hμ0 x)]
    exact hμ1 x
  have hfν : Integrable fν κ := by
    refine Integrable.of_bound AEStronglyMeasurable.of_discrete 1 ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hν0 x)]
    exact hν1 x
  have hconvInt (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
      Integrable (A.indicator (fun _ : ℕ => (1 : ℝ))) (κ ∗ ρ) := by
    refine Integrable.of_bound AEStronglyMeasurable.of_discrete 1 ?_
    filter_upwards [] with x
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  have hμrepr : (μ ∗ κ).real A = ∫ x, fμ x ∂κ := by
    calc
      (μ ∗ κ).real A = (κ ∗ μ).real A := by rw [Measure.conv_comm μ κ]
      _ = ∫ z, A.indicator (fun _ : ℕ => (1 : ℝ)) z ∂(κ ∗ μ) :=
        (integral_indicator_one (μ := κ ∗ μ) MeasurableSet.of_discrete).symm
      _ = ∫ x, ∫ y, A.indicator (fun _ : ℕ => (1 : ℝ)) (x + y) ∂μ ∂κ :=
        integral_conv (hconvInt μ)
      _ = ∫ x, fμ x ∂κ := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hfun : (fun y : ℕ => A.indicator (fun _ => (1 : ℝ)) (x + y)) =
            ({y : ℕ | x + y ∈ A} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
          funext y
          simp [Set.indicator]
        calc
          ∫ y, A.indicator (fun _ => (1 : ℝ)) (x + y) ∂μ =
              ∫ y, ({y : ℕ | x + y ∈ A} : Set ℕ).indicator (fun _ => (1 : ℝ)) y ∂μ := by
            exact congrArg (fun g : ℕ → ℝ => ∫ y, g y ∂μ) hfun
          _ = μ.real {y : ℕ | x + y ∈ A} :=
            integral_indicator_one (μ := μ) MeasurableSet.of_discrete
          _ = fμ x := rfl
  have hνrepr : (ν ∗ κ).real A = ∫ x, fν x ∂κ := by
    calc
      (ν ∗ κ).real A = (κ ∗ ν).real A := by rw [Measure.conv_comm ν κ]
      _ = ∫ z, A.indicator (fun _ : ℕ => (1 : ℝ)) z ∂(κ ∗ ν) :=
        (integral_indicator_one (μ := κ ∗ ν) MeasurableSet.of_discrete).symm
      _ = ∫ x, ∫ y, A.indicator (fun _ : ℕ => (1 : ℝ)) (x + y) ∂ν ∂κ :=
        integral_conv (hconvInt ν)
      _ = ∫ x, fν x ∂κ := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hfun : (fun y : ℕ => A.indicator (fun _ => (1 : ℝ)) (x + y)) =
            ({y : ℕ | x + y ∈ A} : Set ℕ).indicator (fun _ => (1 : ℝ)) := by
          funext y
          simp [Set.indicator]
        calc
          ∫ y, A.indicator (fun _ => (1 : ℝ)) (x + y) ∂ν =
              ∫ y, ({y : ℕ | x + y ∈ A} : Set ℕ).indicator (fun _ => (1 : ℝ)) y ∂ν := by
            exact congrArg (fun g : ℕ → ℝ => ∫ y, g y ∂ν) hfun
          _ = ν.real {y : ℕ | x + y ∈ A} :=
            integral_indicator_one (μ := ν) MeasurableSet.of_discrete
          _ = fν x := rfl
  have hsub : Integrable (fun x => fμ x - fν x) κ := hfμ.sub hfν
  have hsubAbs : Integrable (fun x => |fμ x - fν x|) κ := by
    simpa [Real.norm_eq_abs] using hsub.norm
  have hpoint (x : ℕ) : |fμ x - fν x| ≤ c := by
    simpa [fμ, fν] using hc {y | x + y ∈ A}
  rw [hμrepr, hνrepr, ← integral_sub hfμ hfν]
  calc
    |∫ x, (fμ x - fν x) ∂κ| ≤ ∫ x, |fμ x - fν x| ∂κ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, c ∂κ := integral_mono_ae hsubAbs (integrable_const c) (Eventually.of_forall hpoint)
    _ = c := by simp

private theorem abs_measureReal_dirac_zero_sub_poisson_le (r : ℝ≥0) (A : Set ℕ) :
    |(Measure.dirac 0).real A - (ProbabilityTheory.poissonMeasure r).real A| ≤ (r : ℝ) := by
  classical
  have htail : (ProbabilityTheory.poissonMeasure r).real {n : ℕ | 0 < n} ≤ (r : ℝ) := by
    have hcomp : ({n : ℕ | 0 < n} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      omega
    rw [hcomp, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      TauCeti.Probability.poissonMeasure_real_singleton_zero]
    have hexp := Real.add_one_le_exp (-(r : ℝ))
    nlinarith [hexp]
  by_cases h0 : 0 ∈ A
  · have hD : (Measure.dirac 0).real A = 1 := by simp [h0]
    have hsub : Aᶜ ⊆ ({n : ℕ | 0 < n} : Set ℕ) := by
      intro n hn
      simp only [Set.mem_compl_iff] at hn
      simp only [Set.mem_ofPred_eq]
      by_contra hpos
      have hn0 : n = 0 := by omega
      subst n
      exact hn h0
    have hP : (ProbabilityTheory.poissonMeasure r).real Aᶜ ≤ r := by
      calc
        (ProbabilityTheory.poissonMeasure r).real Aᶜ ≤
            (ProbabilityTheory.poissonMeasure r).real {n : ℕ | 0 < n} := measureReal_mono hsub
        _ ≤ r := htail
    rw [abs_le]
    constructor
    · rw [hD, ← probReal_compl_eq_one_sub
        (μ := ProbabilityTheory.poissonMeasure r) MeasurableSet.of_discrete]
      have hP0 : 0 ≤ (ProbabilityTheory.poissonMeasure r).real Aᶜ := measureReal_nonneg
      nlinarith [r.coe_nonneg, hP0]
    · rw [hD, ← probReal_compl_eq_one_sub
        (μ := ProbabilityTheory.poissonMeasure r) MeasurableSet.of_discrete]
      exact hP
  · have hsub : A ⊆ ({n : ℕ | 0 < n} : Set ℕ) := by
      intro n hn
      simp only [Set.mem_ofPred_eq]
      by_contra hpos
      have hn0 : n = 0 := by omega
      subst n
      exact h0 hn
    have hP : (ProbabilityTheory.poissonMeasure r).real A ≤ r := by
      calc
        (ProbabilityTheory.poissonMeasure r).real A ≤
            (ProbabilityTheory.poissonMeasure r).real {n : ℕ | 0 < n} := measureReal_mono hsub
        _ ≤ r := htail
    have hD : (Measure.dirac 0).real A = 0 := by simp [h0]
    rw [abs_le]
    constructor
    · rw [hD]
      have hA : 0 ≤ (ProbabilityTheory.poissonMeasure r).real A := measureReal_nonneg
      linarith [hP, hA, r.coe_nonneg]
    · rw [hD]
      have hA : 0 ≤ (ProbabilityTheory.poissonMeasure r).real A := measureReal_nonneg
      linarith [hA, r.coe_nonneg]

private theorem abs_measureReal_sub_poisson_le_of_le (r s : ℝ≥0) (h : r ≤ s)
    (A : Set ℕ) :
    |(ProbabilityTheory.poissonMeasure r).real A -
        (ProbabilityTheory.poissonMeasure s).real A| ≤ (s : ℝ) - (r : ℝ) := by
  let δ : ℝ≥0 := s - r
  have hsum : r + δ = s := by simp [δ, add_tsub_cancel_of_le h]
  have hbase : ∀ B,
      |(Measure.dirac 0).real B - (ProbabilityTheory.poissonMeasure δ).real B| ≤ (δ : ℝ) :=
    abs_measureReal_dirac_zero_sub_poisson_le δ
  have hcontract := abs_measureReal_conv_sub_le (μ := Measure.dirac 0)
    (ν := ProbabilityTheory.poissonMeasure δ) (κ := ProbabilityTheory.poissonMeasure r) hbase A
  have hdirac : Measure.dirac 0 ∗ ProbabilityTheory.poissonMeasure r =
      ProbabilityTheory.poissonMeasure r := by simp
  have hpoisson : ProbabilityTheory.poissonMeasure δ ∗ ProbabilityTheory.poissonMeasure r =
      ProbabilityTheory.poissonMeasure s := by
    rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure, add_comm, hsum]
  rw [hdirac, hpoisson] at hcontract
  have hsumR : (r : ℝ) + (δ : ℝ) = (s : ℝ) := by exact_mod_cast hsum
  have hdeltaR : (δ : ℝ) = (s : ℝ) - (r : ℝ) := by linarith [hsumR]
  rw [hdeltaR] at hcontract
  exact hcontract

/-- Two Poisson count laws differ on every event by at most the absolute difference of their
rates. -/
theorem abs_measureReal_sub_poisson_le (r s : ℝ≥0) (A : Set ℕ) :
    |(ProbabilityTheory.poissonMeasure r).real A -
        (ProbabilityTheory.poissonMeasure s).real A| ≤ |(r : ℝ) - (s : ℝ)| := by
  by_cases h : r ≤ s
  · calc
      |(ProbabilityTheory.poissonMeasure r).real A -
          (ProbabilityTheory.poissonMeasure s).real A| ≤ (s : ℝ) - (r : ℝ) :=
        abs_measureReal_sub_poisson_le_of_le r s h A
      _ = |(r : ℝ) - (s : ℝ)| := by
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
        ring
  · have h' : s ≤ r := le_of_not_ge h
    have hrate : |(r : ℝ) - (s : ℝ)| = (r : ℝ) - (s : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))
    have hmeas :
        |(ProbabilityTheory.poissonMeasure r).real A -
            (ProbabilityTheory.poissonMeasure s).real A| =
          |(ProbabilityTheory.poissonMeasure s).real A -
            (ProbabilityTheory.poissonMeasure r).real A| := by
      rw [show (ProbabilityTheory.poissonMeasure r).real A -
          (ProbabilityTheory.poissonMeasure s).real A = -
          ((ProbabilityTheory.poissonMeasure s).real A -
            (ProbabilityTheory.poissonMeasure r).real A) by ring, abs_neg]
    calc
      |(ProbabilityTheory.poissonMeasure r).real A -
          (ProbabilityTheory.poissonMeasure s).real A| =
          |(ProbabilityTheory.poissonMeasure s).real A -
            (ProbabilityTheory.poissonMeasure r).real A| := hmeas
      _ ≤ (r : ℝ) - (s : ℝ) := abs_measureReal_sub_poisson_le_of_le s r h' A
      _ = |(r : ℝ) - (s : ℝ)| := hrate.symm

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

private theorem poissonBinomial_event_bound_aux :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] (p : ι → unitInterval),
      Fintype.card ι = n → ∀ A : Set ℕ,
        |(TauCeti.Probability.poissonBinomialMeasure p).real A -
            (ProbabilityTheory.poissonMeasure
              (∑ i, unitInterval.toNNReal (p i))).real A| ≤
          ∑ i, (p i : ℝ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro ι _ p hcard A
      classical
      by_cases hn0 : n = 0
      · have hcard0 : Fintype.card ι = 0 := hcard.trans hn0
        have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
        have hPB := @TauCeti.Probability.poissonBinomialMeasure_of_isEmpty ι _ hempty p
        have hmean : ∑ i : ι, unitInterval.toNNReal (p i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          exact (hempty.false i).elim
        have hsquare : ∑ i : ι, (p i : ℝ) ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          exact (hempty.false i).elim
        rw [hPB, hmean, TauCeti.Probability.poissonMeasure_zero, hsquare]
        simp
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        let j : ι := Classical.choice
          (Fintype.card_pos_iff.mp (by rw [hcard]; exact hnpos))
        let ι' := {i : ι // i ≠ j}
        let p' : ι' → unitInterval := fun i => p i
        have hsingle : Fintype.card {i : ι // i = j} = 1 := by simp
        have hcompl := Fintype.card_subtype_compl (fun i : ι => i = j)
        rw [hsingle] at hcompl
        have hcard' : Fintype.card ι' + 1 = Fintype.card ι := by
          change Fintype.card {i : ι // ¬ i = j} + 1 = Fintype.card ι
          rw [hcompl]
          have hcardpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
          omega
        have hlt : Fintype.card ι' < n := by omega
        have hold := ih (Fintype.card ι') hlt (p := p') rfl
        have hsumErase (f : ι → ℝ≥0) :
            (∑ i : ι', f i) + f j = ∑ i : ι, f i := by
          have hsub : (∑ i ∈ Finset.univ.erase j, f i) = ∑ i : ι', f i := by
            exact Finset.sum_subtype (Finset.univ.erase j) (by intro i; simp) f
          have herase := Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
          rw [hsub] at herase
          exact herase
        have hmean :
            (∑ i : ι', unitInterval.toNNReal (p i)) + unitInterval.toNNReal (p j) =
              ∑ i : ι, unitInterval.toNNReal (p i) :=
          hsumErase (fun i => unitInterval.toNNReal (p i))
        have hsquare :
            (∑ i : ι', (p i : ℝ) ^ 2) + (p j : ℝ) ^ 2 =
              ∑ i : ι, (p i : ℝ) ^ 2 := by
          have hsub : (∑ i ∈ Finset.univ.erase j, (p i : ℝ) ^ 2) =
              ∑ i : ι', (p i : ℝ) ^ 2 := by
            exact Finset.sum_subtype (Finset.univ.erase j) (by intro i; simp)
              (fun i => (p i : ℝ) ^ 2)
          have herase := Finset.sum_erase_add Finset.univ (fun i => (p i : ℝ) ^ 2)
            (Finset.mem_univ j)
          rw [hsub] at herase
          exact herase
        let r : ℝ≥0 := ∑ i : ι', unitInterval.toNNReal (p i)
        let q : ℝ≥0 := unitInterval.toNNReal (p j)
        let B : Measure ℕ := ProbabilityTheory.bernoulliMeasure 1 0 (p j)
        have hrec : TauCeti.Probability.poissonBinomialMeasure p =
            TauCeti.Probability.poissonBinomialMeasure p' ∗ B := by
          simpa [p', B] using
            TauCeti.Probability.poissonBinomialMeasure_eq_conv_bernoulliMeasure j p
        have hfirst := abs_measureReal_conv_sub_le
          (μ := TauCeti.Probability.poissonBinomialMeasure p')
          (ν := ProbabilityTheory.poissonMeasure r) (κ := B) hold A
        have hbase : ∀ C : Set ℕ,
            |B.real C - (ProbabilityTheory.poissonMeasure q).real C| ≤ (p j : ℝ) ^ 2 := by
          intro C
          simpa [B, q] using abs_measureReal_sub_bernoulli_poisson_le (p j) C
        have hsecond := abs_measureReal_conv_sub_le
          (μ := B) (ν := ProbabilityTheory.poissonMeasure q)
          (κ := ProbabilityTheory.poissonMeasure r) hbase A
        have hsecond' :
            |(ProbabilityTheory.poissonMeasure r ∗ B).real A -
                (ProbabilityTheory.poissonMeasure r ∗ ProbabilityTheory.poissonMeasure q).real A| ≤
              (p j : ℝ) ^ 2 := by
          rw [Measure.conv_comm (ProbabilityTheory.poissonMeasure r) B,
            Measure.conv_comm (ProbabilityTheory.poissonMeasure r)
              (ProbabilityTheory.poissonMeasure q)]
          exact hsecond
        have hpoisson :
            ProbabilityTheory.poissonMeasure r ∗ ProbabilityTheory.poissonMeasure q =
              ProbabilityTheory.poissonMeasure
                (∑ i : ι, unitInterval.toNNReal (p i)) := by
          rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure, hmean]
        calc
          |(TauCeti.Probability.poissonBinomialMeasure p).real A -
              (ProbabilityTheory.poissonMeasure
                (∑ i : ι, unitInterval.toNNReal (p i))).real A| =
              |(TauCeti.Probability.poissonBinomialMeasure p' ∗ B).real A -
                (ProbabilityTheory.poissonMeasure r ∗
                  ProbabilityTheory.poissonMeasure q).real A| := by
            rw [hrec, ← hpoisson]
          _ ≤ (∑ i : ι', (p i : ℝ) ^ 2) + (p j : ℝ) ^ 2 :=
            (abs_sub_le _ _ _).trans (add_le_add hfirst hsecond')
          _ = ∑ i : ι, (p i : ℝ) ^ 2 := hsquare

/-- A finite sum of independent Bernoulli trials differs from the Poisson law with the same mean
by at most the sum of their squared success probabilities, on every event. -/
theorem abs_measureReal_sub_poissonBinomial_le {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (A : Set ℕ) :
    |(TauCeti.Probability.poissonBinomialMeasure p).real A -
        (ProbabilityTheory.poissonMeasure
          (∑ i, unitInterval.toNNReal (p i))).real A| ≤ ∑ i, (p i : ℝ) ^ 2 := by
  classical
  exact poissonBinomial_event_bound_aux (Fintype.card ι) p rfl A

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

/-- If the means of finite Poisson-binomial rows converge and their squared parameters vanish,
then their laws converge uniformly over all count events to the Poisson law at the limiting mean.
The eventwise error is the sum of the rate error and the squared-parameter sum. -/
theorem tendsto_measureReal_poissonBinomial_uniform {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (p : ∀ n, ι n → unitInterval) {r : ℝ≥0}
    (hmean : Tendsto (fun n => ∑ i, (p n i : ℝ)) atTop (𝓝 (r : ℝ)))
    (hsquare : Tendsto (fun n => ∑ i, (p n i : ℝ) ^ 2) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set ℕ,
      |(TauCeti.Probability.poissonBinomialMeasure (p n)).real A -
        (ProbabilityTheory.poissonMeasure r).real A| < ε := by
  let rate : ℕ → ℝ≥0 := fun n => ∑ i, unitInterval.toNNReal (p n i)
  have hrate (n : ℕ) : (rate n : ℝ) = ∑ i, (p n i : ℝ) := by
    simp [rate]
  have herror :
      Tendsto (fun n => |(∑ i, (p n i : ℝ)) - (r : ℝ)| +
        ∑ i, (p n i : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_poissonBinomial_error_bound p hmean hsquare
  have hbound (n : ℕ) (A : Set ℕ) :
      |(TauCeti.Probability.poissonBinomialMeasure (p n)).real A -
        (ProbabilityTheory.poissonMeasure r).real A| ≤
          |(∑ i, (p n i : ℝ)) - (r : ℝ)| + ∑ i, (p n i : ℝ) ^ 2 := by
    calc
      |(TauCeti.Probability.poissonBinomialMeasure (p n)).real A -
          (ProbabilityTheory.poissonMeasure r).real A|
          ≤ |(TauCeti.Probability.poissonBinomialMeasure (p n)).real A -
              (ProbabilityTheory.poissonMeasure (rate n)).real A| +
            |(ProbabilityTheory.poissonMeasure (rate n)).real A -
              (ProbabilityTheory.poissonMeasure r).real A| := abs_sub_le _ _ _
      _ ≤ (∑ i, (p n i : ℝ) ^ 2) + |(rate n : ℝ) - (r : ℝ)| :=
        add_le_add (abs_measureReal_sub_poissonBinomial_le (p n) A)
          (abs_measureReal_sub_poisson_le (rate n) r A)
      _ = |(∑ i, (p n i : ℝ)) - (r : ℝ)| + ∑ i, (p n i : ℝ) ^ 2 := by
        rw [hrate n, add_comm]
  exact tendsto_measureReal_uniform_of_bound hbound herror
