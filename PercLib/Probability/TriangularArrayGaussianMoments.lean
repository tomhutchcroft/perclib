/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.ConvexOrder
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Independence.CharacteristicFunction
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
* `exists_uniform_even_moment_finsetSum` bounds every fixed even moment of the row sums
  using the sums of the individual absolute moments.
* `triangular_array_gaussian_moments` gives weak convergence and convergence of the
  signed integer and positive real absolute moments.
* `convex_order_gaussian_moments` gives the corresponding conclusions below those row
  sums in convex order.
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

private theorem convexOn_abs_rpow {s : ℝ} (hs : 1 ≤ s) :
    ConvexOn ℝ univ (fun x : ℝ => |x| ^ s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hnorm := (convexOn_univ_norm (E := ℝ)).2 (mem_univ x) (mem_univ y) ha hb hab
  have hpow := (convexOn_rpow hs).2 (abs_nonneg x) (abs_nonneg y) ha hb hab
  simp only [Real.norm_eq_abs, smul_eq_mul] at hnorm hpow ⊢
  exact (Real.rpow_le_rpow (abs_nonneg _) hnorm (zero_le_one.trans hs)).trans hpow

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
  have hc := convexOn_abs_rpow hs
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

/-- For centered independent rows, uniform bounds on the row sums of individual absolute
moments of orders at least two give uniform bounds on every even moment of all row subsums. -/
theorem exists_uniform_even_moment_finsetSum
    {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → ι n → Ω n → ℝ) (hindep : ∀ n, iIndepFun (X n) (P n))
    (hLp : ∀ n i (k : ℕ), MemLp (X n i) k (P n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P n = 0) (C : ℕ → ℝ)
    (hC : ∀ n k, 2 ≤ k → (∑ i, ∫ ω, |X n i ω| ^ k ∂P n) ≤ C k) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (s : Finset (ι n)),
      (∫ ω, |∑ i ∈ s, X n i ω| ^ (2 * m) ∂P n) ≤ B := by
  classical
  have hLsum (n : ℕ) (s : Finset (ι n)) (k : ℕ) :
      MemLp (fun ω => ∑ i ∈ s, X n i ω) k (P n) :=
    memLp_finsetSum s (fun i _ => hLp n i k)
  have hpow {n : ℕ} {Y : Ω n → ℝ} {k : ℕ} (hY : MemLp Y k (P n)) :
      Integrable (fun ω => Y ω ^ k) (P n) := by
    have habs : Integrable (fun ω => |Y ω| ^ k) (P n) := by
      simpa only [Real.norm_eq_abs] using hY.integrable_norm_pow'
    exact habs.mono' (hY.aestronglyMeasurable.pow _) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow])
  induction m with
  | zero => exact ⟨1, zero_le_one, fun n s => by simp⟩
  | succ m ih =>
    obtain ⟨B, hB, hBM⟩ := ih
    let d := 2 * m
    let K : ℝ := (1 + B) * 2 ^ (d + 2)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    let w (n : ℕ) (i : ι n) := ∑ j ∈ Finset.range (d + 1), ∫ ω, |X n i ω| ^ (j + 2) ∂P n
    have hw (n : ℕ) (i : ι n) : 0 ≤ w n i :=
      Finset.sum_nonneg fun j _ => integral_nonneg fun ω => by positivity
    have hlower (n : ℕ) (s : Finset (ι n)) {j : ℕ} (hj : j ≤ d) :
        |∫ ω, (∑ i ∈ s, X n i ω) ^ j ∂P n| ≤ 1 + B := by
      let S (ω : Ω n) := ∑ i ∈ s, X n i ω
      have hI (k : ℕ) : Integrable (fun ω => |S ω| ^ k) (P n) := by
        simpa only [Real.norm_eq_abs] using (hLsum n s k).integrable_norm_pow'
      calc
        _ ≤ ∫ ω, |S ω| ^ j ∂P n := by
          simpa only [S, abs_pow] using (abs_integral_le_integral_abs (f := fun ω => S ω ^ j))
        _ ≤ ∫ ω, 1 + |S ω| ^ d ∂P n := by
          refine integral_mono (hI j) ((integrable_const 1).add (hI d)) fun ω => ?_
          by_cases hh : 1 ≤ |S ω|
          · linarith [pow_le_pow_right₀ hh hj]
          · linarith [pow_le_one₀ (abs_nonneg (S ω)) (le_of_not_ge hh) (n := j),
              pow_nonneg (abs_nonneg (S ω)) d]
        _ = 1 + ∫ ω, |S ω| ^ d ∂P n := by rw [integral_add (integrable_const 1) (hI d)]; simp
        _ ≤ _ := add_le_add le_rfl (hBM n s)
    have hpartial (n : ℕ) (s : Finset (ι n)) :
        (∫ ω, |∑ i ∈ s, X n i ω| ^ (d + 2) ∂P n) ≤ K * ∑ i ∈ s, w n i := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ihs =>
        let S (ω : Ω n) := ∑ l ∈ s, X n l ω
        have hind : IndepFun (X n i) S (P n) := by
          have hSfun : S = ∑ l ∈ s, X n l := by
            funext ω
            exact (Finset.sum_apply ω s (X n)).symm
          rw [hSfun]
          exact ((hindep n).indepFun_finsetSum_of_notMem₀
            (fun l => (hLp n l 2).aestronglyMeasurable.aemeasurable) hi).symm
        have h_abs (a : ℝ) : |a| ^ (d + 2) = a ^ (d + 2) := by
          rw [show d + 2 = 2 * (m + 1) by dsimp [d]; omega, pow_mul, pow_mul, sq_abs]
        simp_rw [Finset.sum_insert hi, h_abs] at ihs ⊢
        rw [integral_add_pow_eq_of_indepFun_of_centered d hind
            (fun k _ => hpow (hLp n i k)) (fun k _ => hpow (hLsum n s k)) (hmean n i),
          mul_add]
        rw [add_comm (K * w n i)]
        refine add_le_add ihs ?_
        rw [show w n i = _ by rfl, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hchoose : ((d + 2).choose (j + 2) : ℝ) ≤ 2 ^ (d + 2) := by
          exact_mod_cast Nat.choose_le_two_pow (d + 2) (j + 2)
        have hW : |∫ ω, X n i ω ^ (j + 2) ∂P n| ≤ ∫ ω, |X n i ω| ^ (j + 2) ∂P n := by
          simpa only [abs_pow] using
            (abs_integral_le_integral_abs (f := fun ω => X n i ω ^ (j + 2)))
        have hS := hlower n s (Nat.sub_le d j)
        calc
          _ ≤ ((d + 2).choose (j + 2) : ℝ) * |∫ ω, X n i ω ^ (j + 2) ∂P n| *
              |∫ ω, S ω ^ (d - j) ∂P n| := by
            simpa only [abs_mul, abs_of_nonneg (by positivity :
              0 ≤ ((d + 2).choose (j + 2) : ℝ))] using
              (le_abs_self (((d + 2).choose (j + 2) : ℝ) *
                (∫ ω, X n i ω ^ (j + 2) ∂P n) * (∫ ω, S ω ^ (d - j) ∂P n)))
          _ ≤ (2 ^ (d + 2) * (∫ ω, |X n i ω| ^ (j + 2) ∂P n)) * (1 + B) :=
            mul_le_mul (mul_le_mul hchoose hW (abs_nonneg _) (by positivity))
              hS (abs_nonneg _) (by positivity)
          _ = _ := by dsimp [K]; ring
    let D : ℝ := ∑ j ∈ Finset.range (d + 1), max 0 (C (j + 2))
    have hD (n : ℕ) : ∑ i, w n i ≤ D := by
      simp only [w, D]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => (hC n (j + 2) (by omega)).trans (le_max_right _ _)
    refine ⟨K * D, mul_nonneg hK (Finset.sum_nonneg fun j _ => le_max_left _ _), ?_⟩
    intro n s
    exact (hpartial n s).trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw n i)).trans
        (hD n)) hK)

/-- Weak convergence and convergence of all fixed moments for independent centered triangular
arrays. The row laws are supplied explicitly so the moment bounds can also be used in convex
order comparisons. -/
theorem triangular_array_gaussian_moments
    {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → ι n → Ω n → ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = (P n).map (fun ω => ∑ i, X n i ω))
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hLp : ∀ n i (k : ℕ), MemLp (X n i) k (P n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂P n = 0)
    (hvar : ∀ n, (∑ i, ∫ ω, X n i ω ^ 2 ∂P n) = 1)
    (hhigh : ∀ k : ℕ, 3 ≤ k →
      Tendsto (fun n => ∑ i, ∫ ω, |X n i ω| ^ k ∂P n) atTop (𝓝 0)) :
    (Tendsto ν atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩)) ∧
    (∀ k : ℕ, ∃ B : ℝ, ∀ n, Integrable (fun x => |x| ^ (2 * k : ℕ)) (ν n : Measure ℝ) ∧
      (∫ x, |x| ^ (2 * k : ℕ) ∂(ν n : Measure ℝ)) ≤ B) ∧
    (∀ k : ℕ, 0 < k → Tendsto (fun n => ∫ x, x ^ k ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ x, x ^ k ∂gaussianReal 0 1))) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun n => ∫ x, |x| ^ r ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1))) := by
  have hweak := tendstoInDistribution_sum_of_fourthMoment P X hindep
    (fun n i => hLp n i 2) (fun n i => hLp n i 4) hmean hvar (hhigh 4 (by decide))
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have ht : Tendsto ν atTop (𝓝 G) := by
    let ν' (n : ℕ) : ProbabilityMeasure ℝ := ⟨(P n).map (fun ω => ∑ i, X n i ω),
      (Measure.isProbabilityMeasure_map_iff (hweak.forall_aemeasurable n)).2 inferInstance⟩
    let G' : ProbabilityMeasure ℝ :=
      ⟨(gaussianReal 0 1).map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).2
        inferInstance⟩
    have hν' : ν = ν' := funext fun n => Subtype.ext (hν n)
    have hG' : G' = G := Subtype.ext Measure.map_id
    rw [hν', ← hG']
    exact hweak.tendsto
  have hrow (k : ℕ) : ∃ B : ℝ, ∀ n, 2 ≤ k →
      (∑ i, ∫ ω, |X n i ω| ^ k ∂P n) ≤ B := by
    by_cases hk : 3 ≤ k
    · obtain ⟨B, hB⟩ := (hhigh k hk).bddAbove_range
      exact ⟨B, fun n _ => hB (Set.mem_range_self n)⟩
    · refine ⟨1, fun n hk₂ => ?_⟩
      obtain rfl : k = 2 := by omega
      simpa only [sq_abs, hvar n] using (le_refl (1 : ℝ))
  choose C hC using hrow
  have hEven (k : ℕ) : ∃ B : ℝ, ∀ n,
      Integrable (fun x => |x| ^ (2 * k : ℕ)) (ν n : Measure ℝ) ∧
      (∫ x, |x| ^ (2 * k : ℕ) ∂(ν n : Measure ℝ)) ≤ B := by
    obtain ⟨B, _, hB⟩ := exists_uniform_even_moment_finsetSum P X hindep hLp hmean C
      (fun n j hj => hC j n hj) k
    refine ⟨B, fun n => ?_⟩
    rw [hν n]
    have hY : MemLp (fun ω => ∑ i, X n i ω) (↑(2 * k : ℕ)) (P n) :=
      memLp_finsetSum _ fun i _ => hLp n i (2 * k)
    have hc : Continuous (fun x : ℝ => |x| ^ (2 * k : ℕ)) := by fun_prop
    refine ⟨(integrable_map_measure hc.aestronglyMeasurable (hweak.forall_aemeasurable n)).2
      (by simpa only [Function.comp_def, Real.norm_eq_abs] using hY.integrable_norm_pow'), ?_⟩
    rw [integral_map (hweak.forall_aemeasurable n) hc.aestronglyMeasurable]
    exact hB n Finset.univ
  have hHigher (r : ℝ) : ∃ s B : ℝ, r < s ∧ ∀ n,
      Integrable (fun x => |x| ^ s) (ν n : Measure ℝ) ∧
      (∫ x, |x| ^ s ∂(ν n : Measure ℝ)) ≤ B := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 r)
    obtain ⟨B, hB⟩ := hEven k
    refine ⟨((2 * k : ℕ) : ℝ), B, ?_, fun n => ?_⟩
    · push_cast
      linarith [le_max_right 0 r, le_max_left 0 r]
    · simpa only [Real.rpow_natCast] using hB n
  refine ⟨ht, hEven, fun k hk => ?_, fun r hr => ?_⟩
  · have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    obtain ⟨s, B, hs, hB⟩ := hHigher (k : ℝ)
    have hui := unifIntegrableAlong_abs_rpow_of_integral_abs_rpow_le
      (fun n => (ν n : Measure ℝ)) hkR hs (fun n => (hB n).1) (fun n => (hB n).2)
    have hc : Continuous (fun x : ℝ => |x| ^ (k : ℝ)) :=
      continuous_abs.rpow_const (fun _ => Or.inr hkR.le)
    exact tendsto_integral_of_unifIntegrableAlong ht hc (continuous_pow k) (A := 0) (B := 1)
      (fun x => by simp [Real.rpow_natCast, abs_pow]) hui
  · obtain ⟨s, B, hs, hB⟩ := hHigher r
    exact tendsto_integral_abs_rpow_of_integral_abs_rpow_le ht hr hs
      (fun n => (hB n).1) (fun n => (hB n).2)

/-- Convex-order consequences of Gaussian moment convergence. The upper laws may be taken
from `triangular_array_gaussian_moments`, which supplies the uniform even moment bounds
and all required convergence inputs. -/
theorem convex_order_gaussian_moments (μ ν : ℕ → ProbabilityMeasure ℝ)
    (hcx : ∀ n, ConvexOrder (μ n) (ν n))
    (hν : Tendsto ν atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩))
    (hEven : ∀ k : ℕ, ∃ B : ℝ, ∀ n,
      Integrable (fun x => |x| ^ (2 * k : ℕ)) (ν n : Measure ℝ) ∧
      (∫ x, |x| ^ (2 * k : ℕ) ∂(ν n : Measure ℝ)) ≤ B)
    (hνabs : ∀ r : ℝ, 0 < r → Tendsto (fun n => ∫ x, |x| ^ r ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ r ∂gaussianReal 0 1))) :
    (∀ r : ℝ, 0 < r → UnifIntegrableAlong (fun x : ℝ => |x| ^ r) (fun n => (μ n : Measure ℝ))) ∧
    (∀ (φ : ℕ → ℕ) (μ₀ : ProbabilityMeasure ℝ), StrictMono φ →
      Tendsto (μ ∘ φ) atTop (𝓝 μ₀) →
      ConvexOrder μ₀ (gaussianReal 0 1) ∧
      (∀ k : ℕ, 0 < k → Tendsto (fun n => ∫ x, x ^ k ∂(μ (φ n) : Measure ℝ)) atTop
        (𝓝 (∫ x, x ^ k ∂(μ₀ : Measure ℝ)))) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun n => ∫ x, |x| ^ r ∂(μ (φ n) : Measure ℝ)) atTop
        (𝓝 (∫ x, |x| ^ r ∂(μ₀ : Measure ℝ))))) ∧
    (∀ r : ℝ, 1 ≤ r → limsup (fun n => ∫ x, |x| ^ r ∂(μ n : Measure ℝ)) atTop ≤
      2 ^ (r / 2) * Real.Gamma ((r + 1) / 2) / Real.sqrt Real.pi) := by
  have hHigher (r : ℝ) : ∃ s B : ℝ, 1 ≤ s ∧ r < s ∧ ∀ n,
      Integrable (fun x => |x| ^ s) (ν n : Measure ℝ) ∧
      (∫ x, |x| ^ s ∂(ν n : Measure ℝ)) ≤ B := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 r)
    obtain ⟨B, hB⟩ := hEven k
    have hk₁ := (le_max_left 1 r).trans hk.le
    have hkr := (le_max_right 1 r).trans_lt hk
    refine ⟨((2 * k : ℕ) : ℝ), B, ?_, ?_, fun n => ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · simpa only [Real.rpow_natCast] using hB n
  have hUIμ (r : ℝ) (hr : 0 < r) :
      UnifIntegrableAlong (fun x : ℝ => |x| ^ r) (fun n => (μ n : Measure ℝ)) := by
    obtain ⟨s, B, hs, hrs, hB⟩ := hHigher r
    exact unifIntegrableAlong_abs_rpow_of_convexOrder
      (fun n => (μ n : Measure ℝ)) (fun n => (ν n : Measure ℝ))
      hcx hr hrs hs (fun n => (hB n).1) (fun n => (hB n).2)
  have hUIν (r : ℝ) (hr : 0 < r) :
      UnifIntegrableAlong (fun x : ℝ => |x| ^ r) (fun n => (ν n : Measure ℝ)) := by
    obtain ⟨s, B, _, hrs, hB⟩ := hHigher r
    exact unifIntegrableAlong_abs_rpow_of_integral_abs_rpow_le (fun n => (ν n : Measure ℝ))
      hr hrs (fun n => (hB n).1) (fun n => (hB n).2)
  refine ⟨hUIμ, fun φ μ₀ hφ hμ => ?_, fun r hr => ?_⟩
  · have hId : UnifIntegrableAlong (fun x : ℝ => x) (fun n => (ν (φ n) : Measure ℝ)) := by
      have h := hUIν 1 one_pos
      refine ⟨fun n => ?_, fun ε hε => ?_⟩
      · exact (integrable_norm_iff aestronglyMeasurable_id).1
          (by simpa only [id_eq, Real.norm_eq_abs, Real.rpow_one] using h.1 (φ n))
      · obtain ⟨K, hK⟩ := h.2 ε hε
        exact ⟨K, fun n => by simpa only [Real.rpow_one, abs_abs] using hK (φ n)⟩
    have hUISub (r : ℝ) (hr : 0 < r) :
        UnifIntegrableAlong (fun x : ℝ => |x| ^ r) (fun n => (μ (φ n) : Measure ℝ)) := by
      have h := hUIμ r hr
      exact ⟨fun n => h.1 (φ n), fun ε hε => by
        obtain ⟨K, hK⟩ := h.2 ε hε
        exact ⟨K, fun n => hK (φ n)⟩⟩
    refine ⟨ConvexOrder.of_tendsto (fun n => hcx (φ n)) hμ (hν.comp hφ.tendsto_atTop) hId,
      fun k hk => ?_, fun r hr => ?_⟩
    · have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
      have hc : Continuous (fun x : ℝ => |x| ^ (k : ℝ)) :=
        continuous_abs.rpow_const (fun _ => Or.inr hkR.le)
      exact tendsto_integral_of_unifIntegrableAlong hμ hc (continuous_pow k) (A := 0) (B := 1)
        (fun x => by simp [Real.rpow_natCast, abs_pow]) (hUISub k hkR)
    · have hc : Continuous (fun x : ℝ => |x| ^ r) :=
        continuous_abs.rpow_const (fun _ => Or.inr hr.le)
      exact tendsto_integral_of_unifIntegrableAlong hμ hc hc (A := 0) (B := 1)
        (fun x => by simp) (hUISub r hr)
  · have hr₀ : 0 < r := zero_lt_one.trans_le hr
    have hw := hνabs r hr₀
    rw [← integral_abs_rpow_standardGaussian r (by linarith), ← hw.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun n =>
        (hcx n).integral_le (convexOn_abs_rpow hr) ((hUIν r hr₀).1 n))
      (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun n => integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) r))
      hw.isBoundedUnder_le

end PercLib.Probability
