/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.ConvexOrder
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Independence.Integration
public import TauCeti.Probability.CentralLimitTheorem.Lindeberg
public import TauCeti.Probability.Distributions.GeneralizedNormal.Relations

/-! # Gaussian limits for independent triangular arrays

## Main results

* `tendstoInDistribution_sum_of_fourthMoment` derives the Gaussian weak limit from
  the fourth-moment Lyapunov condition.
* `integral_abs_rpow_standardGaussian` evaluates the absolute moments of the limit.
* `unifIntegrableAlong_abs_rpow_of_integral_abs_rpow_le` uses a bounded higher moment
  to obtain uniform integrability at a lower order.
* `unifIntegrableAlong_abs_rpow_of_convexOrder` transfers this bound in convex order.
* `integral_add_pow_eq_of_indepFun_of_centered` expands the moment after adding one
  independent centered summand.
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

/-- Uniform control of an absolute moment of order `s` gives uniform integrability
at every order strictly between zero and `s`, for an arbitrary family of probability laws. -/
theorem unifIntegrableAlong_abs_rpow_of_integral_abs_rpow_le {ι : Type*}
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] {r s B : ℝ}
    (hr : 0 < r) (hrs : r < s)
    (hint : ∀ i, Integrable (fun x => |x| ^ s) (ν i))
    (hbound : ∀ i, (∫ x, |x| ^ s ∂ν i) ≤ B) :
    UnifIntegrableAlong (fun x : ℝ => |x| ^ r) ν := by
  have hc : Continuous (fun x : ℝ => |x| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hnonneg (x : ℝ) : 0 ≤ |x| ^ r := Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨fun i => ?_, fun ε hε => ?_⟩
  · refine ((integrable_const 1).add (hint i)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hnonneg x), Pi.add_apply]
    by_cases hx : 1 ≤ |x|
    · linarith [Real.rpow_le_rpow_of_exponent_le hx hrs.le]
    · have hle : |x| ^ r ≤ 1 := Real.rpow_le_one (abs_nonneg _) (le_of_not_ge hx) hr.le
      linarith [Real.rpow_nonneg (abs_nonneg x) s]
  have hlim : Tendsto (fun K : ℝ => K ^ (r - s) * B) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using (tendsto_rpow_neg_atTop (sub_pos.mpr hrs)).mul_const B
  obtain ⟨K, hK, hsmall⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually (Iio_mem_nhds hε))).exists
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hm : MeasurableSet {x : ℝ | K ^ r < abs (|x| ^ r)} :=
    measurableSet_lt measurable_const hc.abs.measurable
  refine ⟨K ^ r, fun i => ?_⟩
  rw [← integral_indicator hm]
  calc
    _ ≤ ∫ x, K ^ (r - s) * |x| ^ s ∂ν i := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
        ((hint i).const_mul _) (Eventually.of_forall fun x => ?_)
      · exact indicator_nonneg (fun _ _ => abs_nonneg _) x
      · by_cases hx : x ∈ {x : ℝ | K ^ r < abs (|x| ^ r)}
        · rw [indicator_of_mem hx, abs_of_nonneg (hnonneg x)]
          have hxK : K ≤ |x| := by
            by_contra! hn
            exact (not_lt_of_ge (Real.rpow_le_rpow (abs_nonneg x) hn.le hr.le))
              (by simpa only [mem_ofPred_eq, abs_of_nonneg (hnonneg x)] using hx)
          calc
            |x| ^ r = |x| ^ (r - s) * |x| ^ s := by
              rw [← Real.rpow_add (hKpos.trans_le hxK)]
              ring_nf
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hKpos hxK (sub_nonpos.mpr hrs.le))
              (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [indicator_of_notMem hx]
          positivity
    _ = K ^ (r - s) * (∫ x, |x| ^ s ∂ν i) := integral_const_mul _ _
    _ ≤ K ^ (r - s) * B := mul_le_mul_of_nonneg_left (hbound i) (by positivity)
    _ ≤ ε := hsmall.le

/-- A uniform absolute moment bound of order `s ≥ 1` transfers down in convex order.
In particular it gives uniform integrability at every smaller positive order, including
those below one. -/
theorem unifIntegrableAlong_abs_rpow_of_convexOrder {ι : Type*}
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hcx : ∀ i, ConvexOrder (μ i) (ν i)) {r s B : ℝ}
    (hr : 0 < r) (hrs : r < s) (hs : 1 ≤ s)
    (hint : ∀ i, Integrable (fun x => |x| ^ s) (ν i))
    (hbound : ∀ i, (∫ x, |x| ^ s ∂ν i) ≤ B) :
    UnifIntegrableAlong (fun x : ℝ => |x| ^ r) μ := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => |x| ^ s) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hnorm := (convexOn_univ_norm (E := ℝ)).2 (mem_univ x) (mem_univ y) ha hb hab
    have hpow := (convexOn_rpow hs).2 (abs_nonneg x) (abs_nonneg y) ha hb hab
    simp only [Real.norm_eq_abs, smul_eq_mul] at hnorm hpow ⊢
    exact (Real.rpow_le_rpow (abs_nonneg _) hnorm (zero_le_one.trans hs)).trans hpow
  exact unifIntegrableAlong_abs_rpow_of_integral_abs_rpow_le μ hr hrs
    (fun i => (hcx i).integrable_of_integrable hc (hint i))
    (fun i => ((hcx i).integral_le hc (hint i)).trans (hbound i))

/-- Under weak convergence and a uniform bound on a higher absolute moment, the lower
absolute moment converges. -/
theorem tendsto_integral_abs_rpow_of_integral_abs_rpow_le
    {ν : ℕ → ProbabilityMeasure ℝ} {ν₀ : ProbabilityMeasure ℝ}
    (hν : Tendsto ν atTop (𝓝 ν₀)) {r s B : ℝ} (hr : 0 < r) (hrs : r < s)
    (hint : ∀ i, Integrable (fun x => |x| ^ s) (ν i : Measure ℝ))
    (hbound : ∀ i, (∫ x, |x| ^ s ∂(ν i : Measure ℝ)) ≤ B) :
    Tendsto (fun i => ∫ x, |x| ^ r ∂(ν i : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ r ∂(ν₀ : Measure ℝ))) := by
  have hc : Continuous (fun x : ℝ => |x| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  exact tendsto_integral_of_unifIntegrableAlong hν hc hc (A := 0) (B := 1)
    (fun x => by simp) (unifIntegrableAlong_abs_rpow_of_integral_abs_rpow_le
      (fun i => (ν i : Measure ℝ)) hr hrs hint hbound)

/-- Adding an independent centered summand changes a moment of order `m + 2` only through
terms of degree at least two in that summand. All expectations in the expansion exist. -/
theorem integral_add_pow_eq_of_indepFun_of_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W S : Ω → ℝ} (m : ℕ)
    (hindep : IndepFun W S P)
    (hW : ∀ k ≤ m + 2, Integrable (fun ω => W ω ^ k) P)
    (hS : ∀ k ≤ m + 2, Integrable (fun ω => S ω ^ k) P)
    (hcenter : ∫ ω, W ω ∂P = 0) :
    ∫ ω, (W ω + S ω) ^ (m + 2) ∂P =
      (∫ ω, S ω ^ (m + 2) ∂P) +
        ∑ j ∈ Finset.range (m + 1), ((m + 2).choose (j + 2) : ℝ) *
          (∫ ω, W ω ^ (j + 2) ∂P) * (∫ ω, S ω ^ (m - j) ∂P) := by
  let n := m + 2
  have hind (k l : ℕ) :
      IndepFun (fun ω => W ω ^ k) (fun ω => S ω ^ l) P :=
    hindep.comp (by fun_prop : Measurable (fun x : ℝ => x ^ k))
      (by fun_prop : Measurable (fun x : ℝ => x ^ l))
  have hterm (k : ℕ) (hk : k ≤ n) :
      (∫ ω, W ω ^ k * S ω ^ (n - k) * (n.choose k : ℝ) ∂P) =
        (∫ ω, W ω ^ k ∂P) * (∫ ω, S ω ^ (n - k) ∂P) * n.choose k := by
    rw [integral_mul_const, (hind k (n - k)).integral_fun_mul_eq_mul_integral
      (hW k hk).aestronglyMeasurable (hS (n - k) (Nat.sub_le _ _)).aestronglyMeasurable]
  have hexpand :
      (∫ ω, (W ω + S ω) ^ n ∂P) =
        ∑ k ∈ Finset.range (n + 1),
          (∫ ω, W ω ^ k ∂P) * (∫ ω, S ω ^ (n - k) ∂P) * n.choose k := by
    simp_rw [add_pow (W _) (S _) n]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k hk => hterm k (by simpa using hk)
    · intro k hk
      have hkn : k ≤ n := by simpa using hk
      exact ((hind k (n - k)).integrable_mul (hW k hkn)
        (hS (n - k) (Nat.sub_le _ _))).mul_const _
  rw [hexpand, show n + 1 = (m + 1 + 1) + 1 by rfl,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add, pow_one, hcenter, zero_mul,
    add_zero]
  rw [add_comm]
  apply congrArg ((∫ ω, S ω ^ (m + 2) ∂P) + ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n - (j + 1 + 1) = m - j by dsimp [n]; omega]
  ring

end PercLib.Probability
