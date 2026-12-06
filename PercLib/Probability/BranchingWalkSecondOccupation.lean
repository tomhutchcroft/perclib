/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.BranchingRandomWalkMoment
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Second occupation moment of a critical branching random walk -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal NNReal

namespace PercLib.Probability.BranchingRandomWalk

variable {S : Type*}

private def particleSum (f : S → ℝ≥0∞) (l : List S) : ℝ≥0∞ := (l.map f).sum

/-- The ordered pairs of distinct particles in a list. The positions need not be distinct. -/
private def pairSum (f g : S → ℝ≥0∞) : List S → ℝ≥0∞
  | [] => 0
  | z :: l => pairSum f g l + f z * particleSum g l + g z * particleSum f l

private theorem particleSum_append (f : S → ℝ≥0∞) (a b : List S) :
    particleSum f (a ++ b) = particleSum f a + particleSum f b := by
  simp [particleSum, List.sum_append]

private theorem pairSum_append (f g : S → ℝ≥0∞) (a b : List S) :
    pairSum f g (a ++ b) =
      pairSum f g a + pairSum f g b +
        particleSum f a * particleSum g b + particleSum g a * particleSum f b := by
  induction a with
  | nil => simp [pairSum, particleSum]
  | cons z a ih =>
    simp only [List.cons_append, pairSum, particleSum_append, ih]
    simp only [particleSum, List.map_cons, List.sum_cons]
    ring

private theorem particleSum_mul (f g : S → ℝ≥0∞) (l : List S) :
    particleSum f l * particleSum g l = particleSum (fun z => f z * g z) l + pairSum f g l := by
  induction l with
  | nil => simp [particleSum, pairSum]
  | cons z l ih =>
    simp only [particleSum, List.map_cons, List.sum_cons, pairSum] at ih ⊢
    rw [add_mul, mul_add, mul_add, ih]
    ring

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

private def walkIntegral (P : Kernel S S) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  ∫⁻ y, f y ∂P x

private theorem walkIntegral_pow_add {P : Kernel S S} [IsMarkovKernel P]
    (f : S → ℝ≥0∞) (n m : ℕ) (x : S) :
    walkIntegral (P ^ (n + m)) f x = walkIntegral (P ^ n) (walkIntegral (P ^ m) f) x := by
  rw [add_comm n m, Kernel.pow_add]
  exact Kernel.lintegral_comp _ _ _ Measurable.of_discrete

private theorem walkIntegral_pow_zero {P : Kernel S S} [IsMarkovKernel P]
    (f : S → ℝ≥0∞) (x : S) : walkIntegral (P ^ 0) f x = f x := by
  rw [pow_zero]
  change ∫⁻ y, f y ∂Kernel.id x = f x
  simp [Kernel.id_apply, lintegral_dirac]

private theorem walkIntegral_indicator (P : Kernel S S) (v x : S) :
    walkIntegral P (({v} : Set S).indicator 1) x = P x {v} :=
  lintegral_indicator_one (measurableSet_singleton v)

/-- The positive-time Green function takes one step and then sums over all times. -/
theorem positiveGreen_eq_step_mul_green [Countable S] (P : Kernel S S) [IsMarkovKernel P]
    (u v : S) :
    ∑' n : ℕ, (P ^ (n + 1)) u {v} = ∑' w, P u {w} * ∑' n : ℕ, (P ^ n) w {v} := by
  calc
    _ = ∑' n : ℕ, walkIntegral P (fun w => (P ^ n) w {v}) u := by
      congr 1
      funext n
      rw [← walkIntegral_indicator (P ^ (n + 1)) v u, add_comm n 1, walkIntegral_pow_add, pow_one]
      exact congrArg (fun f => walkIntegral P f u)
        (funext fun w => walkIntegral_indicator (P ^ n) v w)
    _ = _ := by
      unfold walkIntegral
      rw [← lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable), lintegral_countable']
      simp only [mul_comm]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem lintegral_pairSum_append (μ ν : Measure (Config S)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f g : S → ℝ≥0∞) :
    ∫⁻ a, ∫⁻ b, pairSum f g (a.toList ++ b.toList) ∂ν ∂μ =
      (∫⁻ a, pairSum f g a.toList ∂μ) + (∫⁻ b, pairSum f g b.toList ∂ν) +
        (∫⁻ a, particleSum f a.toList ∂μ) * (∫⁻ b, particleSum g b.toList ∂ν) +
        (∫⁻ a, particleSum g a.toList ∂μ) * (∫⁻ b, particleSum f b.toList ∂ν) := by
  simp_rw [pairSum_append, lintegral_add_left Measurable.of_discrete,
    lintegral_const_mul _ Measurable.of_discrete, lintegral_mul_const _ Measurable.of_discrete,
    lintegral_const, measure_univ, mul_one]

private theorem lintegral_pairSum_iidLaw (ν : Measure S) [IsProbabilityMeasure ν]
    (f g : S → ℝ≥0∞) (k : ℕ) :
    ∫⁻ c, pairSum f g c.toList ∂iidLaw ν k =
      (↑(k * (k - 1) : ℕ) : ℝ≥0∞) * (∫⁻ z, f z ∂ν) * ∫⁻ z, g z ∂ν := by
  induction k with
  | zero => simp [iidLaw, pairSum, lintegral_dirac]
  | succ k ih =>
    have := isProbabilityMeasure_iidLaw ν k
    rw [iidLaw, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
    simp_rw [lintegral_map Measurable.of_discrete Measurable.of_discrete,
      Config.toList_ofList, pairSum, lintegral_add_left Measurable.of_discrete,
      lintegral_mul_const _ Measurable.of_discrete, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ Measurable.of_discrete, particleSum, lintegral_sum_map_iidLaw, ih]
    have hk : (k + 1) * k = k * (k - 1) + k + k := by
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel, hk, Nat.cast_add]
    ring

variable {ξ : Measure ℕ} [IsProbabilityMeasure ξ] {P : Kernel S S} [IsMarkovKernel P]

private def factorialMoment (ξ : Measure ℕ) : ℝ≥0∞ :=
  ∫⁻ k : ℕ, (↑(k * (k - 1) : ℕ) : ℝ≥0∞) ∂ξ

omit [IsProbabilityMeasure ξ] in
private theorem lintegral_pairSum_childLaw (f g : S → ℝ≥0∞) (u : S) :
    ∫⁻ c, pairSum f g c.toList ∂childLaw ξ P u =
      factorialMoment ξ * (walkIntegral P f u * walkIntegral P g u) := by
  rw [childLaw, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  simp_rw [lintegral_pairSum_iidLaw, mul_assoc, lintegral_mul_const _ Measurable.of_discrete]
  rfl

private theorem lintegral_pairSum_stepLaw (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (f g : S → ℝ≥0∞)
    (l : List S) :
    ∫⁻ b, pairSum f g b.toList ∂stepLaw ξ P l =
      pairSum (walkIntegral P f) (walkIntegral P g) l +
        particleSum (fun u => factorialMoment ξ * (walkIntegral P f u * walkIntegral P g u)) l := by
  induction l with
  | nil => simp [stepLaw, pairSum, particleSum, lintegral_dirac]
  | cons u l ih =>
    have := isProbabilityMeasure_stepLaw ξ P l
    have := isProbabilityMeasure_childLaw ξ P u
    rw [stepLaw, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
    simp_rw [lintegral_map Measurable.of_discrete Measurable.of_discrete, Config.toList_ofList]
    rw [lintegral_pairSum_append, lintegral_pairSum_childLaw, ih]
    simp_rw [pairSum, particleSum, lintegral_sum_map_childLaw, lintegral_sum_map_stepLaw, hm,
      one_mul, List.map_cons, List.sum_cons]
    unfold walkIntegral
    ring

/-- At mean one, the nonnegative centered second moment and the second factorial
moment of the offspring count agree. This identity also holds in extended values. -/
theorem lintegral_offspring_variance_eq_factorial {ξ : Measure ℕ} [IsProbabilityMeasure ξ]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) :
    ∫⁻ k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) ∂ξ =
      ∫⁻ k : ℕ, (↑(k * (k - 1) : ℕ) : ℝ≥0∞) ∂ξ := by
  have heq (k : ℕ) :
      ENNReal.ofReal (((k : ℝ) - 1) ^ 2) + k =
        (↑(k * (k - 1) : ℕ) : ℝ≥0∞) + 1 := by
    cases k with
    | zero => norm_num
    | succ k =>
      have hreal : ((↑(k + 1 : ℕ) : ℝ) - 1) ^ 2 = (k : ℝ) ^ 2 := by
        push_cast
        ring
      change ENNReal.ofReal (((↑(k + 1 : ℕ) : ℝ) - 1) ^ 2) + (↑(k + 1 : ℕ) : ℝ≥0∞) =
        (↑((k + 1) * ((k + 1) - 1) : ℕ) : ℝ≥0∞) + 1
      rw [hreal, ENNReal.ofReal_pow (Nat.cast_nonneg (α := ℝ) k), ENNReal.ofReal_natCast]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      ring
  have hi := lintegral_congr (μ := ξ) heq
  rw [lintegral_add_left Measurable.of_discrete, lintegral_add_right _ measurable_const,
    lintegral_const, measure_univ, mul_one, hm] at hi
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hi

private theorem lintegral_particleSum_brw [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (n : ℕ) (f : S → ℝ≥0∞) :
    ∫⁻ ω, particleSum f (ω n).toList ∂brwMeasure ξ P x = walkIntegral (P ^ n) f x := by
  simp only [particleSum, walkIntegral, lintegral_sum_map_brwMeasure, hm, one_pow, one_mul]

private theorem lintegral_particleSum_step (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1)
    (f : S → ℝ≥0∞) (l : List S) :
    ∫⁻ b, particleSum f b.toList ∂stepLaw ξ P l = particleSum (walkIntegral P f) l := by
  simp only [particleSum, lintegral_sum_map_stepLaw, hm, one_mul]
  rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem particleSum_const_mul (a : ℝ≥0∞) (f : S → ℝ≥0∞) (l : List S) :
    particleSum (fun z => a * f z) l = a * particleSum f l := by
  induction l with
  | nil => simp [particleSum]
  | cons z l ih =>
    simpa only [particleSum, List.map_cons, List.sum_cons, mul_add] using
      congrArg (fun v => a * f z + v) ih

private def pairMoment (x : S) (n : ℕ) (f g : S → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, pairSum f g (ω n).toList ∂brwMeasure ξ P x

private theorem pairMoment_succ [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (n : ℕ) (f g : S → ℝ≥0∞) :
    pairMoment (ξ := ξ) (P := P) x (n + 1) f g =
      pairMoment (ξ := ξ) (P := P) x n (walkIntegral P f) (walkIntegral P g) +
        factorialMoment ξ * walkIntegral (P ^ n)
          (fun u => walkIntegral P f u * walkIntegral P g u) x := by
  unfold pairMoment
  rw [lintegral_brwMeasure_succ' x n (fun c => pairSum f g c.toList)]
  simp_rw [lintegral_pairSum_stepLaw hm, particleSum_const_mul]
  have hmeas (h : Config S → ℝ≥0∞) : Measurable (fun ω : ℕ → Config S => h (ω n)) :=
    Measurable.of_discrete.comp (measurable_pi_apply n)
  rw [lintegral_add_left (hmeas (fun c => pairSum (walkIntegral P f) (walkIntegral P g) c.toList)),
    lintegral_const_mul _ (hmeas (fun c => particleSum
      (fun z => walkIntegral P f z * walkIntegral P g z) c.toList)), lintegral_particleSum_brw hm]

private theorem pairMoment_eq_sum_range [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (n : ℕ) (f g : S → ℝ≥0∞) :
    pairMoment (ξ := ξ) (P := P) x n f g =
      factorialMoment ξ * ∑ j ∈ Finset.range n,
        walkIntegral (P ^ j) (fun u =>
          walkIntegral (P ^ (n - j)) f u * walkIntegral (P ^ (n - j)) g u) x := by
  induction n generalizing f g with
  | zero =>
    unfold pairMoment
    rw [lintegral_brwMeasure_zero x (fun c => pairSum f g c.toList)]
    simp [pairSum, particleSum]
  | succ n ih =>
    rw [pairMoment_succ hm, ih, Finset.sum_range_succ, mul_add, Nat.add_sub_cancel_left, pow_one]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hnj : n + 1 - j = (n - j) + 1 := by have := Finset.mem_range.mp hj; omega
    simp only [hnj, walkIntegral_pow_add, pow_one]

private theorem lintegral_weighted_future [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (n k : ℕ)
    (W : Config S → ℝ≥0∞) (f : S → ℝ≥0∞) :
    ∫⁻ ω, W (ω n) * particleSum f (ω (n + k)).toList ∂brwMeasure ξ P x =
      ∫⁻ ω, W (ω n) * particleSum (walkIntegral (P ^ k) f) (ω n).toList ∂brwMeasure ξ P x := by
  induction k generalizing f with
  | zero =>
    have hz : walkIntegral (P ^ 0) f = f := funext (walkIntegral_pow_zero f)
    rw [Nat.add_zero, hz]
  | succ k ih =>
    let i : Iic (n + k) := ⟨n, mem_Iic.mpr (Nat.le_add_right n k)⟩
    have hstep := lintegral_brwMeasure_succ (ξ := ξ) (P := P) x (n + k)
      (fun h c => W (h i) * particleSum f c.toList)
    change (∫⁻ ω, W (ω n) * particleSum f (ω (n + k + 1)).toList ∂brwMeasure ξ P x) =
      (∫⁻ ω, ∫⁻ c, W (ω n) * particleSum f c.toList
        ∂stepLaw ξ P (ω (n + k)).toList ∂brwMeasure ξ P x) at hstep
    rw [← Nat.add_assoc, hstep]
    simp_rw [lintegral_const_mul _ (Measurable.of_discrete (f := fun c : Config S =>
      particleSum f c.toList)), lintegral_particleSum_step hm, ih]
    have hpow : walkIntegral (P ^ (k + 1)) f = walkIntegral (P ^ k) (walkIntegral P f) := by
      funext u
      rw [walkIntegral_pow_add, pow_one]
    rw [hpow]

private def positiveTime (P : Kernel S S) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  ∑' n : ℕ, walkIntegral (P ^ (n + 1)) f x

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem particleSum_tsum {ι : Type*} (f : ι → S → ℝ≥0∞) (l : List S) :
    particleSum (fun x => ∑' i, f i x) l = ∑' i, particleSum (f i) l := by
  induction l with
  | nil => simp [particleSum]
  | cons z l ih =>
    unfold particleSum at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, tsum_add]

private theorem walkIntegral_tsum {ι : Type*} [Countable ι] (A : Kernel S S)
    (f : ι → S → ℝ≥0∞) (x : S) :
    walkIntegral A (fun z => ∑' i, f i z) x = ∑' i, walkIntegral A (f i) x :=
  lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)

private theorem walkIntegral_positiveTime (P : Kernel S S) [IsMarkovKernel P]
    (n : ℕ) (f : S → ℝ≥0∞) (x : S) :
    walkIntegral (P ^ n) (positiveTime P f) x = ∑' k : ℕ, walkIntegral (P ^ (n + k + 1)) f x := by
  unfold positiveTime
  rw [walkIntegral_tsum]
  simp only [Nat.add_assoc, walkIntegral_pow_add]

/-- Reindex a strict ancestor time and its later generation by the ancestor time and
the number of additional steps after the first step. -/
private def ancestorTimes : (Σ n : ℕ, Fin n) ≃ ℕ × ℕ where
  toFun a := (a.2.val, a.1 - a.2.val - 1)
  invFun b := ⟨b.1 + b.2 + 1, ⟨b.1, by omega⟩⟩
  left_inv a := by
    rcases a with ⟨n, ⟨j, hj⟩⟩
    have he : j + (n - j - 1) + 1 = n := by omega
    exact Sigma.ext he ((Fin.heq_ext_iff he).mpr rfl)
  right_inv b := by
    rcases b with ⟨n, k⟩
    apply Prod.ext
    · rfl
    · dsimp
      omega

/-- Diagonal, strictly increasing, and strictly decreasing pairs of times. -/
private def timePairs : (ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ where
  toFun
    | .inl n => (n, n)
    | .inr (.inl (n, k)) => (n, n + k + 1)
    | .inr (.inr (n, k)) => (n + k + 1, n)
  invFun p :=
    if p.1 = p.2 then .inl p.1
    else if p.1 < p.2 then .inr (.inl (p.1, p.2 - p.1 - 1))
    else .inr (.inr (p.2, p.1 - p.2 - 1))
  left_inv a := by
    rcases a with n | ⟨n, k⟩ | ⟨n, k⟩
    · simp
    · simp only [show n ≠ n + k + 1 by omega, ite_false, show n < n + k + 1 by omega,
        ite_true, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and]
      omega
    · simp only [show n + k + 1 ≠ n by omega, ite_false, show ¬ n + k + 1 < n by omega,
        Sum.inr.injEq, Prod.mk.injEq, true_and]
      omega
  right_inv p := by
    rcases p with ⟨n, m⟩
    dsimp only
    rcases lt_trichotomy n m with h | rfl | h
    · simp only [h.ne, h, ite_false, ite_true, Prod.mk.injEq, true_and]
      omega
    · simp
    · simp only [h.ne', h.not_gt, ite_false, Prod.mk.injEq, and_true]
      omega

private theorem tsum_time_pairs (F : ℕ → ℕ → ℝ≥0∞) :
    ∑' n, ∑' m, F n m = (∑' n, F n n) +
      (∑' n, ∑' k, F n (n + k + 1)) + ∑' n, ∑' k, F (n + k + 1) n := by
  rw [← tsum_prod]
  rw [← timePairs.tsum_eq (fun p => F p.1 p.2)]
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  change (∑' n, F n n) + ((∑' p : ℕ × ℕ, F p.1 (p.1 + p.2 + 1)) +
    ∑' p : ℕ × ℕ, F (p.1 + p.2 + 1) p.1) = _
  rw [tsum_prod' (f := fun p : ℕ × ℕ => F p.1 (p.1 + p.2 + 1)),
    tsum_prod' (f := fun p : ℕ × ℕ => F (p.1 + p.2 + 1) p.1), add_assoc]

private theorem tsum_pairMoment [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (f g : S → ℝ≥0∞) :
    ∑' n, pairMoment (ξ := ξ) (P := P) x n f g =
      factorialMoment ξ * ∑' j, ∑' k : ℕ,
        walkIntegral (P ^ j) (fun u =>
          walkIntegral (P ^ (k + 1)) f u * walkIntegral (P ^ (k + 1)) g u) x := by
  let F (n j : ℕ) := walkIntegral (P ^ j) (fun u =>
    walkIntegral (P ^ (n - j)) f u * walkIntegral (P ^ (n - j)) g u) x
  simp_rw [pairMoment_eq_sum_range hm, ENNReal.tsum_mul_left]
  have hdiff (j k : ℕ) : j + k + 1 - j = k + 1 := by omega
  conv_rhs =>
    enter [2, 1, j, 1, k]
    rw [← hdiff j k]
  change factorialMoment ξ * (∑' n, ∑ j ∈ Finset.range n, F n j) =
    factorialMoment ξ * ∑' j, ∑' k : ℕ, F (j + k + 1) j
  congr 1
  calc
    (∑' n, ∑ j ∈ Finset.range n, F n j) =
        ∑' a : (Σ n : ℕ, Fin n), F a.1 a.2.val := by
      rw [tsum_sigma']
      congr 1
      funext n
      rw [tsum_fintype]
      change (∑ j ∈ Finset.range n, F n j) = ∑ b : Fin n, F n b.val
      exact (Fin.sum_univ_eq_sum_range (F n) n).symm
    _ = ∑' p : ℕ × ℕ, F (p.1 + p.2 + 1) p.1 := (ancestorTimes.symm.tsum_eq _).symm
    _ = _ := tsum_prod'

private def sumWalk (P : Kernel S S) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  ∑' n : ℕ, walkIntegral (P ^ n) f x

private theorem sumWalk_add (P : Kernel S S) (x : S) (f g : S → ℝ≥0∞) :
    sumWalk P (fun u => f u + g u) x = sumWalk P f x + sumWalk P g x := by
  unfold sumWalk walkIntegral
  simp_rw [lintegral_add_left (Measurable.of_discrete (f := f)), tsum_add]

private def equalTimeMoment (x : S) (f g : S → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ∫⁻ ω, particleSum f (ω n).toList * particleSum g (ω n).toList ∂brwMeasure ξ P x

private def equalTimeSource (P : Kernel S S) (f g : S → ℝ≥0∞) (u : S) : ℝ≥0∞ :=
  ∑' k : ℕ, walkIntegral (P ^ (k + 1)) f u * walkIntegral (P ^ (k + 1)) g u

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private theorem measurable_particleSum (f : S → ℝ≥0∞) (n : ℕ) :
    Measurable fun ω : ℕ → Config S => particleSum f (ω n).toList :=
  (Measurable.of_discrete (f := fun c : Config S => particleSum f c.toList)).comp
    (measurable_pi_apply n)

private theorem equalTimeMoment_eq [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (f g : S → ℝ≥0∞) :
    equalTimeMoment (ξ := ξ) (P := P) x f g =
      sumWalk P (fun u => f u * g u) x +
        factorialMoment ξ * sumWalk P (equalTimeSource P f g) x := by
  unfold equalTimeMoment
  simp_rw [particleSum_mul, lintegral_add_left (measurable_particleSum (fun u => f u * g u) _),
    lintegral_particleSum_brw hm]
  rw [tsum_add]
  change sumWalk P (fun u => f u * g u) x + (∑' n, pairMoment (ξ := ξ) (P := P) x n f g) = _
  rw [tsum_pairMoment hm]
  unfold sumWalk equalTimeSource
  simp_rw [walkIntegral_tsum]

private theorem strictTimeMoment_eq [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (f g : S → ℝ≥0∞) :
    (∑' n : ℕ, ∑' k : ℕ, ∫⁻ ω,
      particleSum f (ω n).toList * particleSum g (ω (n + k + 1)).toList ∂brwMeasure ξ P x) =
      equalTimeMoment (ξ := ξ) (P := P) x f (positiveTime P g) := by
  unfold equalTimeMoment
  congr 1
  funext n
  simp_rw [Nat.add_assoc n, lintegral_weighted_future hm x n _ (fun c => particleSum f c.toList)]
  have hm' (k : ℕ) : Measurable (fun ω : ℕ → Config S =>
      particleSum f (ω n).toList * particleSum (walkIntegral (P ^ (k + 1)) g) (ω n).toList) :=
    (measurable_particleSum f n).mul (measurable_particleSum (walkIntegral (P ^ (k + 1)) g) n)
  rw [← lintegral_tsum (fun k => (hm' k).aemeasurable)]
  apply lintegral_congr
  intro ω
  rw [ENNReal.tsum_mul_left]
  unfold positiveTime
  rw [particleSum_tsum]

private theorem occupationProduct_eq_timeMoments [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (f g : S → ℝ≥0∞) :
    ∫⁻ ω, (∑' n, particleSum f (ω n).toList) * (∑' m, particleSum g (ω m).toList)
      ∂brwMeasure ξ P x =
      equalTimeMoment (ξ := ξ) (P := P) x f g +
        equalTimeMoment (ξ := ξ) (P := P) x f (positiveTime P g) +
        equalTimeMoment (ξ := ξ) (P := P) x g (positiveTime P f) := by
  have hprod (ω : ℕ → Config S) :
      (∑' n, particleSum f (ω n).toList) * (∑' m, particleSum g (ω m).toList) =
        ∑' n, ∑' m, particleSum f (ω n).toList * particleSum g (ω m).toList := by
    rw [← ENNReal.tsum_mul_right]
    simp only [ENNReal.tsum_mul_left]
  have hmeas (n m : ℕ) : Measurable (fun ω : ℕ → Config S =>
      particleSum f (ω n).toList * particleSum g (ω m).toList) :=
    (measurable_particleSum f n).mul (measurable_particleSum g m)
  have hmeasSum (n : ℕ) : Measurable (fun ω : ℕ → Config S =>
      ∑' m, particleSum f (ω n).toList * particleSum g (ω m).toList) :=
    Measurable.tsum fun m => hmeas n m
  simp_rw [hprod, lintegral_tsum (fun n => (hmeasSum n).aemeasurable)]
  simp_rw [lintegral_tsum (fun m => (hmeas _ m).aemeasurable)]
  rw [tsum_time_pairs, strictTimeMoment_eq hm]
  congr 1
  simp_rw [mul_comm (particleSum f _)]
  exact strictTimeMoment_eq hm x g f

private theorem equalTimeSources_eq_positiveTimes (P : Kernel S S) [IsMarkovKernel P]
    (f g : S → ℝ≥0∞) (u : S) :
    equalTimeSource P f g u + equalTimeSource P f (positiveTime P g) u +
      equalTimeSource P g (positiveTime P f) u = positiveTime P f u * positiveTime P g u := by
  unfold equalTimeSource
  conv_rhs =>
    unfold positiveTime
    rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_time_pairs]
  simp_rw [walkIntegral_positiveTime, ENNReal.tsum_mul_left]
  have hidx (n k : ℕ) : n + 1 + k + 1 = n + k + 1 + 1 := by omega
  simp only [hidx, mul_comm]
  simp_rw [ENNReal.tsum_mul_left]

private theorem occupationProduct_eq [Countable S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) (x : S) (f g : S → ℝ≥0∞) :
    ∫⁻ ω, (∑' n, particleSum f (ω n).toList) * (∑' m, particleSum g (ω m).toList)
      ∂brwMeasure ξ P x =
      sumWalk P (fun u => f u * g u) x +
        sumWalk P (fun u => f u * positiveTime P g u) x +
        sumWalk P (fun u => g u * positiveTime P f u) x +
        factorialMoment ξ * sumWalk P (fun u => positiveTime P f u * positiveTime P g u) x := by
  simp only [occupationProduct_eq_timeMoments hm, equalTimeMoment_eq hm]
  have hmerge :
      sumWalk P (equalTimeSource P f g) x + sumWalk P (equalTimeSource P f (positiveTime P g)) x +
        sumWalk P (equalTimeSource P g (positiveTime P f)) x =
        sumWalk P (fun u => positiveTime P f u * positiveTime P g u) x := by
    rw [← sumWalk_add, ← sumWalk_add]
    simp_rw [equalTimeSources_eq_positiveTimes]
  rw [← hmerge]
  ring

private theorem positiveTime_indicator (P : Kernel S S) (v u : S) :
    positiveTime P (({v} : Set S).indicator 1) u = ∑' n : ℕ, (P ^ (n + 1)) u {v} := by
  unfold positiveTime
  simp_rw [walkIntegral_indicator]

private theorem sumWalk_indicator_mul (P : Kernel S S) (x y : S) (f : S → ℝ≥0∞) :
    sumWalk P (fun u => ({y} : Set S).indicator 1 u * f u) x =
      (∑' n : ℕ, (P ^ n) x {y}) * f y := by
  have hf : (fun u => ({y} : Set S).indicator 1 u * f u) =
      fun u => ({y} : Set S).indicator 1 u * f y := by
    funext u
    by_cases h : u = y <;> simp [h]
  rw [hf, sumWalk, ← ENNReal.tsum_mul_right]
  congr 1
  funext n
  rw [walkIntegral, lintegral_mul_const _ Measurable.of_discrete]
  rw [← walkIntegral, walkIntegral_indicator]

private theorem sumWalk_eq_spatial [Countable S] (P : Kernel S S) (x : S) (f : S → ℝ≥0∞) :
    sumWalk P f x = ∑' w, (∑' n : ℕ, (P ^ n) x {w}) * f w := by
  unfold sumWalk walkIntegral
  simp_rw [lintegral_countable']
  rw [tsum_comm]
  simp only [ENNReal.tsum_mul_left, mul_comm]

/-- The joint occupation moment for two sites of the same critical branching walk.
The ordered genealogy partitions into a common particle, a strict ancestor in
either order, and a split into two distinct child subtrees. The Green sums and
the branching contribution are evaluated in extended nonnegative values. -/
theorem lintegral_occupation_product_brwMeasure_of_mean_eq_one [Countable S] [DecidableEq S]
    (hm : ∫⁻ k, (k : ℝ≥0∞) ∂ξ = 1) {σ₂ : ℝ≥0}
    (hσ : ∫⁻ k : ℕ, ENNReal.ofReal (((k : ℝ) - 1) ^ 2) ∂ξ = σ₂)
    (_hgreen : ∀ u v : S, (∑' n : ℕ, (P ^ n) u {v}) ≠ ⊤) (x y z : S) :
    let G (u v : S) := ∑' n : ℕ, (P ^ n) u {v}
    let H (u v : S) := ∑' n : ℕ, (P ^ (n + 1)) u {v}
    ∫⁻ ω, (∑' n, ((ω n).count y : ℝ≥0∞)) * (∑' m, ((ω m).count z : ℝ≥0∞)) ∂brwMeasure ξ P x =
      (if y = z then G x y else 0) + G x y * H y z + G x z * H z y +
        (σ₂ : ℝ≥0∞) * ∑' u, G x u * H u y * H u z := by
  intro G H
  let f := ({y} : Set S).indicator (1 : S → ℝ≥0∞)
  let g := ({z} : Set S).indicator (1 : S → ℝ≥0∞)
  simp_rw [Config.count, natCast_count_eq_sum_map]
  change (∫⁻ ω, (∑' n, particleSum f (ω n).toList) *
    (∑' m, particleSum g (ω m).toList) ∂brwMeasure ξ P x) = _
  rw [occupationProduct_eq hm]
  have hfg : sumWalk P (fun u => f u * g u) x = (if y = z then G x y else 0) := by
    rw [show (fun u => f u * g u) = (fun u => ({y} : Set S).indicator 1 u * g u) from rfl,
      sumWalk_indicator_mul]
    change G x y * g y = _
    by_cases h : y = z <;> simp [g, h]
  have hf : positiveTime P f = fun u => H u y := funext (positiveTime_indicator P y)
  have hg : positiveTime P g = fun u => H u z := funext (positiveTime_indicator P z)
  have hs : factorialMoment ξ = σ₂ := by
    unfold factorialMoment
    rw [← lintegral_offspring_variance_eq_factorial hm, hσ]
  rw [hfg, hf, hg, hs]
  change _ + sumWalk P (fun u => ({y} : Set S).indicator 1 u * H u z) x +
    sumWalk P (fun u => ({z} : Set S).indicator 1 u * H u y) x + _ = _
  rw [sumWalk_indicator_mul, sumWalk_indicator_mul, sumWalk_eq_spatial]
  simp only [mul_assoc, G]

end PercLib.Probability.BranchingRandomWalk
