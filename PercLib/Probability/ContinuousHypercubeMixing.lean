/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.SpecialFunctions.Exp.Limits
public import TauCeti.Probability.Distributions.Poisson.Basic

/-! # Continuous-time hypercube transition probabilities

## Main results

* `poissonMeasure_real_even` and `poissonMeasure_real_not_even` compute the
  even and odd probabilities of a Poisson clock.
* `measureReal_hypercube_parity` computes the transition kernel from the
  independent clock counts and the Hamming distance.
* `measureReal_hypercube_transition` specializes the result to total jump rate one.
* `measureReal_hypercube_parity_le_diagonal` gives the maximum.
* `hypercube_uniform_upper_iff` and `sInf_hypercube_uniform_upper` give the exact threshold.
* `tendsto_hypercube_upper_time_ratio_const` and
  `tendsto_hypercube_upper_time_ratio_inv_log` give the two mixing-time asymptotics.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.Probability

/-- The probability that a Poisson clock of mean `rate` has rung an even number of times. -/
theorem poissonMeasure_real_even (rate : ℝ≥0) :
    (poissonMeasure rate).real {n : ℕ | Even n} = (1 + Real.exp (-2 * (rate : ℝ))) / 2 := by
  let μ := poissonMeasure rate
  have hp : Integrable (fun n : ℕ => (-1 : ℝ) ^ n) μ := by
    refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun n => ?_)
    simp
  have hsign : (∫ n : ℕ, (-1 : ℝ) ^ n ∂μ) = Real.exp (-2 * (rate : ℝ)) := by
    have h := TauCeti.Probability.pgf_poissonMeasure rate (-1)
    rw [TauCeti.Probability.pgf_def] at h
    simpa only [id_eq, show (rate : ℝ) * (-1 - 1) = -2 * rate by ring] using h
  have hfun : {n : ℕ | Even n}.indicator (1 : ℕ → ℝ) =
      fun n => (1 + (-1 : ℝ) ^ n) / 2 := by
    funext n
    rcases n.even_or_odd with hn | hn
    · rw [indicator_of_mem (show n ∈ {k : ℕ | Even k} from hn), hn.neg_one_pow]
      norm_num
    · rw [indicator_of_notMem (show n ∉ {k : ℕ | Even k} from Nat.not_even_iff_odd.2 hn),
        hn.neg_one_pow]
      norm_num
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := {n : ℕ | Even n})), hfun,
    integral_div,
    integral_add (integrable_const 1) hp, integral_const, probReal_univ, smul_eq_mul,
    one_mul, hsign]

/-- The probability of an odd number of Poisson clock rings, including when the mean is zero. -/
theorem poissonMeasure_real_not_even (rate : ℝ≥0) :
    (poissonMeasure rate).real {n : ℕ | ¬ Even n} = (1 - Real.exp (-2 * (rate : ℝ))) / 2 := by
  change (poissonMeasure rate).real ({n : ℕ | Even n}ᶜ) = _
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, poissonMeasure_real_even]
  ring

/-- The clock counts that send `x` to `y` have even parity at matching coordinates and
odd parity at differing coordinates. Under independent identically distributed Poisson
counts the probability is the product of the corresponding parity probabilities. -/
theorem measureReal_hypercube_parity {d : ℕ} (rate : ℝ≥0) (x y : Fin d → Bool) :
    (Measure.pi fun _ : Fin d => poissonMeasure rate).real
        {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} =
      (1 / 2 : ℝ) ^ d *
        (1 + Real.exp (-2 * (rate : ℝ))) ^ (d - hammingDist x y) *
        (1 - Real.exp (-2 * (rate : ℝ))) ^ hammingDist x y := by
  classical
  let ρ := Real.exp (-2 * (rate : ℝ))
  let A (i : Fin d) : Set ℕ := {n | Even n ↔ x i = y i}
  have hA : {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} = univ.pi A := by
    ext n
    simp [A, Set.mem_pi]
  have hfactor (i : Fin d) : (poissonMeasure rate).real (A i) =
      (1 / 2 : ℝ) * (if x i = y i then 1 + ρ else 1 - ρ) := by
    by_cases h : x i = y i
    · rw [show A i = {n : ℕ | Even n} by ext n; simp [A, h], ite_eq_left h,
        poissonMeasure_real_even]
      ring
    · rw [show A i = {n : ℕ | ¬ Even n} by ext n; simp [A, h], ite_eq_right h,
        poissonMeasure_real_not_even]
      ring
  have hc :
      (Finset.univ.filter fun i : Fin d => x i = y i).card = d - hammingDist x y := by
    have ht := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun i : Fin d => x i = y i)
    simp only [Finset.card_univ, Fintype.card_fin] at ht
    change _ + hammingDist x y = d at ht
    omega
  rw [hA, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ i, (poissonMeasure rate).real (A i)) = _
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const, hc]
  change (1 / 2 : ℝ) ^ d *
    ((1 + ρ) ^ (d - hammingDist x y) * (1 - ρ) ^ hammingDist x y) = _
  ring

/-- The time-`t` transition law for the hypercube with total jump rate one.
Each coordinate has a Poisson count of mean `t/d`; the parity determines whether
that coordinate flips. -/
theorem measureReal_hypercube_transition {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (x y : Fin d → Bool) :
    (Measure.pi fun _ : Fin d => poissonMeasure (t / d).toNNReal).real
        {n : Fin d → ℕ | (fun i => if Even (n i) then x i else !(x i)) = y} =
      (1 / 2 : ℝ) ^ d *
        (1 + Real.exp (-2 * t / (d : ℝ))) ^ (d - hammingDist x y) *
        (1 - Real.exp (-2 * t / (d : ℝ))) ^ hammingDist x y := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have heq : {n : Fin d → ℕ | (fun i => if Even (n i) then x i else !(x i)) = y} =
      {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} := by
    ext n
    change ((fun i => if Even (n i) then x i else !(x i)) = y) ↔ _
    rw [funext_iff]
    apply forall_congr'
    intro i
    by_cases h : Even (n i) <;> cases x i <;> cases y i <;> simp [h]
  rw [heq, measureReal_hypercube_parity, Real.coe_toNNReal _ (by positivity), mul_div_assoc]

/-- At any clock intensity the maximum transition probability is attained on the diagonal. -/
theorem measureReal_hypercube_parity_le_diagonal {d : ℕ} (rate : ℝ≥0) (x y : Fin d → Bool) :
    (Measure.pi fun _ : Fin d => poissonMeasure rate).real
        {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} ≤
      (1 / 2 : ℝ) ^ d * (1 + Real.exp (-2 * (rate : ℝ))) ^ d := by
  rw [measureReal_hypercube_parity]
  let ρ := Real.exp (-2 * (rate : ℝ))
  let h := hammingDist x y
  have hρ₀ : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ₁ : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith [show 0 ≤ (rate : ℝ) from rate.prop])
  have hh : h ≤ d := by
    simpa only [h, Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := y))
  change (1 / 2 : ℝ) ^ d * (1 + ρ) ^ (d - h) * (1 - ρ) ^ h ≤
    (1 / 2 : ℝ) ^ d * (1 + ρ) ^ d
  calc
    _ ≤ (1 / 2 : ℝ) ^ d * (1 + ρ) ^ (d - h) * (1 + ρ) ^ h := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (sub_nonneg.mpr hρ₁) (by linarith) h
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hh]

/-- On the diagonal the kernel equals the claimed maximum. -/
theorem measureReal_hypercube_parity_diagonal {d : ℕ} (rate : ℝ≥0) (x : Fin d → Bool) :
    (Measure.pi fun _ : Fin d => poissonMeasure rate).real
        {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = x i} =
      (1 / 2 : ℝ) ^ d * (1 + Real.exp (-2 * (rate : ℝ))) ^ d := by
  rw [measureReal_hypercube_parity]
  simp [hammingDist_self]

private theorem root_one_add_pow {d : ℕ} (hd : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) :
    ((1 + ξ) ^ (1 / (d : ℝ))) ^ d = 1 + ξ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 1 + ξ)]
  rw [div_mul_cancel₀ _ hdR.ne', Real.rpow_one]

/-- The independent clock counts of mean `t/d` satisfy the uniform upper-kernel criterion
exactly at and above the stated time, for every positive dimension and time `t ≥ 0`. -/
theorem hypercube_uniform_upper_iff {d : ℕ} (hd : 0 < d) {t ξ : ℝ}
    (ht : 0 ≤ t) (hξ : 0 < ξ) :
    (∀ x y : Fin d → Bool,
      (Measure.pi fun _ : Fin d => poissonMeasure (t / d).toNNReal).real
          {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} ≤
        (1 + ξ) * (1 / 2 : ℝ) ^ d) ↔
      -(d : ℝ) / 2 * Real.log ((1 + ξ) ^ (1 / (d : ℝ)) - 1) ≤ t := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hrate : ((t / (d : ℝ)).toNNReal : ℝ) = t / d := Real.coe_toNNReal _ (by positivity)
  let u := (1 + ξ) ^ (1 / (d : ℝ))
  let ρ := Real.exp (-2 * (t / (d : ℝ)))
  have hpos : 0 < (1 / 2 : ℝ) ^ d := by positivity
  have hu : 1 < u := Real.one_lt_rpow (by linarith) (by positivity)
  have hp : u ^ d = 1 + ξ := root_one_add_pow hd hξ
  have hmax : (∀ x y : Fin d → Bool,
      (Measure.pi fun _ : Fin d => poissonMeasure (t / d).toNNReal).real
          {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} ≤
        (1 + ξ) * (1 / 2 : ℝ) ^ d) ↔ (1 + ρ) ^ d ≤ 1 + ξ := by
    constructor
    · intro h
      let x : Fin d → Bool := fun _ => false
      have hh := h x x
      rw [measureReal_hypercube_parity_diagonal, hrate] at hh
      rw [mul_comm (1 + ξ)] at hh
      exact le_of_mul_le_mul_left hh hpos
    · intro h x y
      refine (measureReal_hypercube_parity_le_diagonal _ x y).trans ?_
      rw [hrate, mul_comm (1 + ξ)]
      exact mul_le_mul_of_nonneg_left h hpos.le
  have hpow : (1 + ρ) ^ d ≤ 1 + ξ ↔ 1 + ρ ≤ u := by
    rw [← hp, pow_le_pow_iff_left₀ (by dsimp [ρ]; positivity) (zero_le_one.trans hu.le)
      (Nat.ne_of_gt hd)]
  rw [hmax, hpow]
  have hlog : ρ ≤ u - 1 ↔ -2 * (t / (d : ℝ)) ≤ Real.log (u - 1) :=
    (Real.le_log_iff_exp_le (sub_pos.mpr hu)).symm
  change 1 + ρ ≤ u ↔ -(d : ℝ) / 2 * Real.log (u - 1) ≤ t
  rw [show 1 + ρ ≤ u ↔ ρ ≤ u - 1 from ⟨fun h => by linarith, fun h => by linarith⟩, hlog]
  constructor <;> intro h
  · have h' := mul_le_mul_of_nonneg_right h hdR.le
    have hc : -2 * (t / (d : ℝ)) * d = -2 * t := by field_simp
    rw [hc] at h'
    nlinarith only [h']
  · have h' : -2 * t ≤ Real.log (u - 1) * d := by nlinarith only [h]
    have hh : -2 * (t / (d : ℝ)) * d = -2 * t := by field_simp
    exact le_of_mul_le_mul_right (hh.le.trans h') hdR

/-- The first nonnegative time satisfying the uniform upper-kernel criterion. -/
theorem sInf_hypercube_uniform_upper {d : ℕ} (hd : 0 < d) {ξ : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) :
    sInf {t : ℝ | 0 ≤ t ∧ ∀ x y : Fin d → Bool,
      (Measure.pi fun _ : Fin d => poissonMeasure (t / d).toNNReal).real
          {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} ≤
        (1 + ξ) * (1 / 2 : ℝ) ^ d} =
      -(d : ℝ) / 2 * Real.log ((1 + ξ) ^ (1 / (d : ℝ)) - 1) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let u := (1 + ξ) ^ (1 / (d : ℝ))
  let τ := -(d : ℝ) / 2 * Real.log (u - 1)
  have hu : 1 < u := Real.one_lt_rpow (by linarith) (by positivity)
  have hp : u ^ d = 1 + ξ := root_one_add_pow hd hξ
  have hu₂ : u ≤ 2 := by
    have hle := pow_le_pow_right₀ hu.le (show 1 ≤ d by omega)
    rw [pow_one, hp] at hle
    linarith
  have hτ : 0 ≤ τ := mul_nonneg_of_nonpos_of_nonpos (by linarith)
    (Real.log_nonpos (sub_nonneg.mpr hu.le) (by linarith))
  have heq : {t : ℝ | 0 ≤ t ∧ ∀ x y : Fin d → Bool,
      (Measure.pi fun _ : Fin d => poissonMeasure (t / d).toNNReal).real
          {n : Fin d → ℕ | ∀ i, Even (n i) ↔ x i = y i} ≤
        (1 + ξ) * (1 / 2 : ℝ) ^ d} = Ici τ := by
    ext t
    change (0 ≤ t ∧ _) ↔ τ ≤ t
    constructor
    · rintro ⟨ht, h⟩
      exact (hypercube_uniform_upper_iff hd ht hξ).1 h
    · intro h
      have ht := hτ.trans h
      exact ⟨ht, (hypercube_uniform_upper_iff hd ht hξ).2 h⟩
  rw [heq, csInf_Ici]

private theorem tendsto_hypercube_upper_time_ratio {ξ : ℕ → ℝ} {b : ℝ}
    (hpos : ∀ᶠ d in atTop, 0 < ξ d)
    (hb : Tendsto (fun d => Real.log (1 + ξ d)) atTop (𝓝 b))
    (hlog : Tendsto (fun d => Real.log (Real.log (1 + ξ d)) / Real.log (d : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun d : ℕ =>
      (-(d : ℝ) / 2 * Real.log ((1 + ξ d) ^ (1 / (d : ℝ)) - 1)) /
        ((d : ℝ) / 2 * Real.log (d : ℝ))) atTop (𝓝 1) := by
  let v (d : ℕ) := Real.log (1 + ξ d) / (d : ℝ)
  let q (d : ℕ) := (Real.exp (v d) - 1) / v d
  have hd : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogd : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hd
  have hvpos : ∀ᶠ d in atTop, 0 < v d := by
    filter_upwards [hpos, hd.eventually_gt_atTop 0] with d hξ hd₀
    exact div_pos (Real.log_pos (by linarith)) hd₀
  have hv : Tendsto v atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb.div_atTop hd, hvpos.mono fun d hvd => by
      simpa using hvd.ne'⟩
  have hq : Tendsto q atTop (𝓝 1) := by
    simpa only [q, one_mul, Function.comp_def] using (Real.tendsto_exp_mul_sub_one_div 1).comp hv
  have hqlog : Tendsto (fun d => Real.log (q d)) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      ((Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp hq)
  have hlim : Tendsto (fun d => (1 : ℝ) -
      Real.log (Real.log (1 + ξ d)) / Real.log (d : ℝ) -
      Real.log (q d) / Real.log (d : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (hlog.const_sub 1).sub (hqlog.div_atTop hlogd)
  refine hlim.congr' ?_
  filter_upwards [hpos, hvpos, hd.eventually_gt_atTop 1] with d hξ hvd hd₁
  have hd₀ : 0 < (d : ℝ) := zero_lt_one.trans hd₁
  have hb₀ : 0 < Real.log (1 + ξ d) := Real.log_pos (by linarith)
  have hqp : 0 < q d :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hvd)) hvd
  have hroot : (1 + ξ d) ^ (1 / (d : ℝ)) = Real.exp (v d) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + ξ d)]
    congr 1
    dsimp [v]
    ring
  have hmul : q d * v d = Real.exp (v d) - 1 := div_mul_cancel₀ _ hvd.ne'
  rw [hroot, ← hmul, Real.log_mul hqp.ne' hvd.ne']
  rw [show Real.log (v d) = Real.log (Real.log (1 + ξ d)) - Real.log (d : ℝ) by
    exact Real.log_div hb₀.ne' hd₀.ne']
  field_simp [hd₀.ne', (Real.log_pos hd₁).ne']
  ring

/-- For fixed tolerance in `(0,1)`, the ratio of the exact threshold to
`(d/2) log d` tends to one. -/
theorem tendsto_hypercube_upper_time_ratio_const {ξ : ℝ} (hξ : 0 < ξ) (_hξ₁ : ξ < 1) :
    Tendsto (fun d : ℕ =>
      (-(d : ℝ) / 2 * Real.log ((1 + ξ) ^ (1 / (d : ℝ)) - 1)) /
        ((d : ℝ) / 2 * Real.log (d : ℝ))) atTop (𝓝 1) :=
  tendsto_hypercube_upper_time_ratio (Eventually.of_forall fun _ => hξ) tendsto_const_nhds
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
      (Real.log (Real.log (1 + ξ))))

/-- The reciprocal logarithmic tolerance is in the range of the exact infimum theorem
for all sufficiently large dimensions. -/
theorem eventually_inv_log_mem_Ioo :
    ∀ᶠ d : ℕ in atTop, 1 / Real.log (d : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_gt_atTop 1] with d hd
  have h₀ : 0 < Real.log (d : ℝ) := zero_lt_one.trans hd
  exact ⟨one_div_pos.mpr h₀, (div_lt_iff₀ h₀).mpr (by simpa using hd)⟩

/-- The same asymptotic holds when the tolerance is `1/log d`, which lies in
`(0,1)` eventually. -/
theorem tendsto_hypercube_upper_time_ratio_inv_log :
    Tendsto (fun d : ℕ =>
      (-(d : ℝ) / 2 * Real.log ((1 + 1 / Real.log (d : ℝ)) ^ (1 / (d : ℝ)) - 1)) /
        ((d : ℝ) / 2 * Real.log (d : ℝ))) atTop (𝓝 1) := by
  let l (d : ℕ) := Real.log (d : ℝ)
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hξ : Tendsto (fun d => 1 / l d) atTop (𝓝 0) := hl.const_div_atTop 1
  have hb : Tendsto (fun d => Real.log (1 + 1 / l d)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun d => (1 : ℝ) + 1 / l d) atTop (𝓝 1) := by
      simpa only [add_zero] using hξ.const_add 1
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h₁
  refine tendsto_hypercube_upper_time_ratio (b := 0) ?_ hb ?_
  · exact (hl.eventually_gt_atTop 0).mono fun d hd => one_div_pos.mpr hd
  have hq : Tendsto (fun d => l d * Real.log (1 + 1 / l d)) atTop (𝓝 1) :=
    (Real.tendsto_mul_log_one_add_div_atTop 1).comp hl
  have hqlog : Tendsto (fun d => Real.log (l d * Real.log (1 + 1 / l d))) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  have hlLog : Tendsto (fun d => Real.log (l d) / l d) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  refine (by simpa only [sub_zero] using (hqlog.div_atTop hl).sub hlLog :
    Tendsto (fun d => Real.log (l d * Real.log (1 + 1 / l d)) / l d -
      Real.log (l d) / l d) atTop (𝓝 0)).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with d hd
  have hp : 0 < Real.log (1 + 1 / l d) := Real.log_pos (by linarith [one_div_pos.mpr hd])
  rw [Real.log_mul hd.ne' hp.ne']
  ring

end PercLib.Probability
