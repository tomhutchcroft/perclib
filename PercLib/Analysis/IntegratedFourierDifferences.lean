/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PercLib.Analysis.LatticeFourier.Basic

/-! # First and second differences of lattice Fourier transforms

## Main results

* `iteratedDeriv_latticeFourierRadians_coordinate` identifies the differentiated transform.
* `integrated_latticeFourierRadians_difference_le` bounds the integrated uniform modulus.
-/

@[expose] public section

open scoped ENNReal Topology BigOperators
open Complex MeasureTheory Set

namespace PercLib.Analysis

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem exp_lattice_phase_norm (k : d → ℝ) (x : d → ℤ) :
    ‖Complex.exp (I * ∑ i, (k i : ℂ) * (x i : ℂ))‖ = 1 := by
  have hsum : (∑ i, (k i : ℂ) * (x i : ℂ)) =
      ((∑ i, k i * (x i : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum]
  exact Complex.norm_exp_I_mul_ofReal _

private theorem exp_lattice_phase_shift (k : d → ℝ) (x : d → ℤ) (j : d) (t : ℝ) :
    Complex.exp (I * ∑ i, ((k i + if i = j then t else 0 : ℝ) : ℂ) * (x i : ℂ)) =
      Complex.exp (I * ∑ i, (k i : ℂ) * (x i : ℂ)) *
        Complex.exp ((t : ℂ) * (I * (x j : ℂ))) := by
  have h (i : d) :
      ((k i + if i = j then t else 0 : ℝ) : ℂ) * (x i : ℂ) =
        (k i : ℂ) * (x i : ℂ) + if i = j then (t : ℂ) * (x j : ℂ) else 0 := by
    split_ifs with hi
    · subst i
      push_cast
      ring
    · simp
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_add, Complex.exp_add]
  congr 1
  ring_nf

omit [Fintype d] [DecidableEq d] in
private theorem summable_coordinate_pow_mul {a : (d → ℤ) → ℂ} (j : d) {m l : ℕ}
    {σ : ℝ} (hσ : 0 ≤ σ) (hl : l ≤ m)
    (ha : Summable fun x => (1 + |(x j : ℝ)| ^ ((m : ℝ) + σ)) * ‖a x‖) :
    Summable fun x => |(x j : ℝ)| ^ l * ‖a x‖ := by
  refine ha.of_norm_bounded fun x => ?_
  have hnon : 0 ≤ |(x j : ℝ)| ^ l * ‖a x‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hx : |(x j : ℝ)| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
  · rw [← Real.rpow_natCast]
    have hm : (l : ℝ) ≤ m := by exact_mod_cast hl
    exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx))
      (by linarith : (l : ℝ) ≤ m + σ)).trans (le_add_of_nonneg_left zero_le_one)

/-- The actual iterated derivative along the chosen coordinate is the radian Fourier
transform of the coefficients multiplied by `(I * xⱼ)^m`. -/
theorem iteratedDeriv_latticeFourierRadians_coordinate {a : (d → ℤ) → ℂ} (j : d) (m : ℕ)
    (ha : ∀ l ≤ m, Summable fun x => |(x j : ℝ)| ^ l * ‖a x‖) (k : d → ℝ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ =>
      latticeFourierRadians a (fun i => k i + if i = j then s else 0)) t =
    latticeFourierRadians (fun x => (I * (x j : ℂ)) ^ m * a x)
      (fun i => k i + if i = j then t else 0) := by
  let g (l : ℕ) (x : d → ℤ) (s : ℝ) :=
    (I * (x j : ℂ)) ^ l * a x *
      (Complex.exp (I * ∑ i, (k i : ℂ) * (x i : ℂ)) *
        Complex.exp ((s : ℂ) * (I * (x j : ℂ))))
  have hnorm (l : ℕ) (x : d → ℤ) (s : ℝ) : ‖g l x s‖ = |(x j : ℝ)| ^ l * ‖a x‖ := by
    have he : ‖Complex.exp ((s : ℂ) * (I * (x j : ℂ)))‖ = 1 := by
      rw [show (s : ℂ) * (I * (x j : ℂ)) = I * ((s * (x j : ℝ) : ℝ) : ℂ) by
        push_cast
        ring]
      exact Complex.norm_exp_I_mul_ofReal _
    simp only [g, norm_mul, norm_pow, norm_I, one_mul, mul_one, exp_lattice_phase_norm, he]
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hd (l : ℕ) (x : d → ℤ) (s : ℝ) : HasDerivAt (g l x) (g (l + 1) x s) s := by
    have hbase : HasDerivAt (fun t : ℝ => (t : ℂ) * (I * (x j : ℂ)))
        (1 * (I * (x j : ℂ))) s :=
      (hasDerivAt_id s).ofReal_comp.mul_const _
    convert (hbase.cexp.const_mul (Complex.exp (I * ∑ i, (k i : ℂ) * (x i : ℂ)))).const_mul
      ((I * (x j : ℂ)) ^ l * a x) using 1
    simp only [g, pow_succ, one_mul]
    ring
  have hF (l : ℕ) (s : ℝ) :
      latticeFourierRadians (fun x => (I * (x j : ℂ)) ^ l * a x)
        (fun i => k i + if i = j then s else 0) = ∑' x, g l x s := by
    rw [latticeFourierRadians_eq_tsum]
    exact tsum_congr fun x => by rw [exp_lattice_phase_shift]
  have hIter (l : ℕ) (hl : l ≤ m) :
      iteratedDeriv l (fun s : ℝ =>
        latticeFourierRadians a (fun i => k i + if i = j then s else 0)) =
        fun s : ℝ => ∑' x, g l x s := by
    induction l with
    | zero =>
      funext s
      simpa [iteratedDeriv_zero] using hF 0 s
    | succ l ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hl)]
      funext s
      have hs : Summable (fun x => g l x 0) :=
        (ha l (Nat.le_of_succ_le hl)).of_norm_bounded fun x => (hnorm l x 0).le
      exact (hasDerivAt_tsum (ha (l + 1) hl) (hd l)
        (fun x s => (hnorm (l + 1) x s).le) hs s).deriv
  rw [hIter m le_rfl, hF]

private theorem norm_fourier_difference_multiplier_le {ν : ℕ} (hν : ν = 1 ∨ ν = 2) (y : ℝ) :
    let M := if ν = 1 then Complex.exp (I * (y : ℂ)) - 1 else 1 - (Real.cos y : ℂ)
    ‖M‖ ≤ 2 * min 1 (|y| ^ ν) := by
  intro M
  rw [mul_min_of_nonneg (1 : ℝ) (|y| ^ ν) (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_min
  · rcases hν with rfl | rfl
    · calc
        ‖M‖ ≤ ‖Complex.exp (I * (y : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num
        _ = 2 * 1 := by ring
    · have hcos : 0 ≤ 1 - Real.cos y := sub_nonneg.mpr (Real.cos_le_one _)
      change ‖(1 : ℂ) - (Real.cos y : ℂ)‖ ≤ _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcos]
      linarith [Real.neg_one_le_cos y]
  · rcases hν with rfl | rfl
    · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := y)
      rw [Real.norm_eq_abs] at h
      simp only [pow_one]
      exact h.trans (by linarith [abs_nonneg y])
    · have hcos : 0 ≤ 1 - Real.cos y := sub_nonneg.mpr (Real.cos_le_one _)
      change ‖(1 : ℂ) - (Real.cos y : ℂ)‖ ≤ _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcos, sq_abs]
      linarith [Real.one_sub_sq_div_two_le_cos (x := y), sq_nonneg y]

private theorem integrableOn_fourier_weight {ν : ℕ} {σ u : ℝ} (hσ : 0 < σ)
    (hσν : σ < ν) (hu : 0 ≤ u) :
    let g := fun t : ℝ => min 1 ((t * u) ^ ν) / t ^ (1 + σ)
    IntegrableOn g (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), g t) = u ^ σ * (1 / σ + 1 / ((ν : ℝ) - σ)) := by
  intro g
  have hν : ν ≠ 0 := by intro h; subst ν; norm_num at hσν; linarith
  rcases eq_or_lt_of_le hu with rfl | hu
  · have h0 : g = 0 := by
      funext t
      simp [g, zero_pow hν]
    rw [h0]
    exact ⟨integrable_zero _ _ _, by simp [Real.zero_rpow hσ.ne']⟩
  · let r := 1 / u
    have hr : 0 < r := by dsimp [r]; positivity
    have hru : r * u = 1 := by dsimp [r]; field_simp
    let a := (ν : ℝ) - 1 - σ
    let b := -1 - σ
    have ha : -1 < a := by dsimp [a]; linarith
    have hb : b < -1 := by dsimp [b]; linarith
    have hsmall : EqOn g (fun t => u ^ ν * t ^ a) (Ioc 0 r) := by
      intro t ht
      have ht₀ : 0 < t := ht.1
      have ht₁ : t * u ≤ 1 := (mul_le_mul_of_nonneg_right ht.2 hu.le).trans_eq hru
      dsimp only [g, a]
      rw [min_eq_right (pow_le_one₀ (by positivity) ht₁), mul_pow]
      rw [show (t ^ ν * u ^ ν / t ^ (1 + σ)) = u ^ ν * (t ^ ν / t ^ (1 + σ)) by ring,
        ← Real.rpow_natCast t ν, ← Real.rpow_sub ht₀]
      congr 2
      ring
    have hlarge : EqOn g (fun t => t ^ b) (Ioi r) := by
      intro t ht
      have ht₀ : 0 < t := hr.trans ht
      have ht₁ : 1 ≤ t * u := hru.symm.trans_le (mul_le_mul_of_nonneg_right ht.le hu.le)
      dsimp only [g, b]
      rw [min_eq_left (one_le_pow₀ ht₁), one_div, show -1 - σ = -(1 + σ) by ring,
        Real.rpow_neg ht₀.le]
    have hi : IntegrableOn (fun t : ℝ => u ^ ν * t ^ a) (Ioc 0 r) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr ha).const_mul _
    have hj : IntegrableOn (fun t : ℝ => t ^ b) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt hb hr
    have hig := hi.congr_fun hsmall.symm measurableSet_Ioc
    have hjg := hj.congr_fun hlarge.symm measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    refine ⟨hig.union hjg, ?_⟩
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hig hjg,
      setIntegral_congr_fun measurableSet_Ioc hsmall,
      setIntegral_congr_fun measurableSet_Ioi hlarge,
      integral_const_mul, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl ha), integral_Ioi_rpow_of_lt hb hr]
    have hpa : 0 < a + 1 := by linarith
    have hap : a + 1 = (ν : ℝ) - σ := by dsimp [a]; ring
    have hbp : b + 1 = -σ := by dsimp [b]; ring
    rw [Real.zero_rpow hpa.ne', sub_zero, hap, hbp]
    have hrpow (z : ℝ) : r ^ z = u ^ (-z) := by
      rw [show r = u⁻¹ by simp [r, one_div], Real.inv_rpow hu.le, Real.rpow_neg hu.le]
    rw [hrpow, hrpow, neg_neg, ← Real.rpow_natCast u ν]
    rw [show u ^ (ν : ℝ) * (u ^ (-((ν : ℝ) - σ)) / ((ν : ℝ) - σ)) =
      (u ^ (ν : ℝ) * u ^ (-((ν : ℝ) - σ))) / ((ν : ℝ) - σ) by ring,
      ← Real.rpow_add hu, show (ν : ℝ) + -((ν : ℝ) - σ) = σ by ring]
    ring

/-- The integrated uniform modulus at order one or two is bounded by the exact
absolute coordinate moment, with the positive-sign convention in radians. -/
theorem integrated_latticeFourierRadians_difference_le {a : (d → ℤ) → ℂ}
    (j : d) (m : ℕ) {ν : ℕ} (hν : ν = 1 ∨ ν = 2) {σ : ℝ}
    (hσ : 0 < σ) (hσν : σ < ν)
    (ha : Summable fun x => (1 + |(x j : ℝ)| ^ ((m : ℝ) + σ)) * ‖a x‖) :
    let F := fun k : d → ℝ => iteratedDeriv m (fun s : ℝ =>
      latticeFourierRadians a (fun i => k i + if i = j then s else 0)) 0
    let shift := fun (k : d → ℝ) (t : ℝ) i => k i + if i = j then t else 0
    let D := fun k t => if ν = 1 then F (shift k t) - F k
      else F k - (F (shift k t) + F (shift k (-t))) / 2
    let ω := fun t => ⨆ k, ‖D k t‖
    Measurable ω ∧ IntegrableOn (fun t => ω t / t ^ (1 + σ)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ω t / t ^ (1 + σ)) ≤
        2 * (1 / σ + 1 / ((ν : ℝ) - σ)) * ∑' x, |(x j : ℝ)| ^ ((m : ℝ) + σ) * ‖a x‖ := by
  classical
  intro F shift D ω
  let b : (d → ℤ) → ℂ := fun x => (I * (x j : ℂ)) ^ m * a x
  let w : (d → ℤ) → ℝ := fun x => |(x j : ℝ)| ^ m * ‖a x‖
  have hb (x : d → ℤ) : ‖b x‖ = w x := by
    simp only [b, w, norm_mul, norm_pow, norm_I, one_mul]
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hw : Summable w := summable_coordinate_pow_mul j hσ.le le_rfl ha
  have hw0 (x : d → ℤ) : 0 ≤ w x := by dsimp [w]; positivity
  have hbs : Summable fun x => ‖b x‖ := hw.congr fun x => (hb x).symm
  have hF (k : d → ℝ) : F k = latticeFourierRadians b k := by
    have h := iteratedDeriv_latticeFourierRadians_coordinate j m
      (fun l hl => summable_coordinate_pow_mul j hσ.le hl ha) k 0
    simpa [F, b] using h
  let P (k : d → ℝ) (x : d → ℤ) := b x *
    Complex.exp (I * ∑ i, (k i : ℂ) * (x i : ℂ))
  let T (t : ℝ) (x : d → ℤ) := Complex.exp (I * ((t * (x j : ℝ) : ℝ) : ℂ))
  let M (t : ℝ) (x : d → ℤ) := if ν = 1 then T t x - 1 else 1 - (Real.cos (t * (x j : ℝ)) : ℂ)
  have hP (k : d → ℝ) (x : d → ℤ) : ‖P k x‖ = w x := by
    dsimp only [P]
    rw [norm_mul, exp_lattice_phase_norm, mul_one, hb]
  have hT (t : ℝ) (x : d → ℤ) : ‖T t x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hsP (k : d → ℝ) : Summable (P k) := hw.of_norm_bounded fun x => (hP k x).le
  have hsT (k : d → ℝ) (t : ℝ) : Summable fun x => P k x * T t x :=
    hw.of_norm_bounded fun x => by rw [norm_mul, hP, hT, mul_one]
  have hshift (k : d → ℝ) (t : ℝ) : F (shift k t) = ∑' x, P k x * T t x := by
    rw [hF, latticeFourierRadians_eq_tsum]
    apply tsum_congr
    intro x
    dsimp only [shift, P, T]
    rw [exp_lattice_phase_shift]
    rw [show (t : ℂ) * (I * (x j : ℂ)) = I * ((t * (x j : ℝ) : ℝ) : ℂ) by push_cast; ring]
    ring
  have hsumF (k : d → ℝ) : F k = ∑' x, P k x := by
    rw [hF, latticeFourierRadians_eq_tsum]
  have hcosExp (t : ℝ) (x : d → ℤ) : T t x + T (-t) x = 2 * (Real.cos (t * (x j : ℝ)) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.two_cos]
    unfold T
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hD (k : d → ℝ) (t : ℝ) : D k t = ∑' x, P k x * M t x := by
    dsimp only [D, M]
    split_ifs with h
    · rw [hshift, hsumF, ← (hsT k t).tsum_sub (hsP k)]
      exact tsum_congr fun x => by ring
    · rw [hshift, hshift, hsumF, ← (hsT k t).tsum_add (hsT k (-t)), ← tsum_div_const,
        ← (hsP k).tsum_sub (((hsT k t).add (hsT k (-t))).div_const 2)]
      apply tsum_congr
      intro x
      change P k x - (P k x * T t x + P k x * T (-t) x) / 2 = _
      rw [← mul_add, hcosExp]
      ring
  let u (x : d → ℤ) := |(x j : ℝ)|
  let A (t : ℝ) (x : d → ℤ) := 2 * w x * min 1 ((|t| * u x) ^ ν)
  have hA0 (t : ℝ) (x : d → ℤ) : 0 ≤ A t x := by
    exact mul_nonneg (mul_nonneg (by norm_num) (hw0 x)) (le_min (by norm_num) (by positivity))
  have hAs (t : ℝ) : Summable (A t) := by
    apply (hw.mul_left 2).of_norm_bounded
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hA0 t x)]
    exact mul_le_of_le_one_right (by dsimp [w]; positivity) (min_le_left _ _)
  have hmajor (k : d → ℝ) (t : ℝ) (x : d → ℤ) : ‖P k x * M t x‖ ≤ A t x := by
    rw [norm_mul, hP]
    have hh := norm_fourier_difference_multiplier_le hν (t * (x j : ℝ))
    rw [abs_mul] at hh
    change ‖M t x‖ ≤ 2 * min 1 ((|t| * u x) ^ ν) at hh
    exact (mul_le_mul_of_nonneg_left hh (hw0 x)).trans_eq (by dsimp [A]; ring)
  have hpoint (k : d → ℝ) (t : ℝ) : ‖D k t‖ ≤ ∑' x, A t x := by
    rw [hD]
    refine (norm_tsum_le_tsum_norm ((hAs t).of_norm_bounded fun x => ?_)).trans ?_
    · rw [norm_norm]; exact hmajor k t x
    · exact ((hAs t).of_norm_bounded (fun x => by rw [norm_norm]; exact hmajor k t x)).tsum_le_tsum
        (hmajor k t) (hAs t)
  have hbd (t : ℝ) : BddAbove (Set.range fun k => ‖D k t‖) :=
    ⟨_, by rintro _ ⟨k, rfl⟩; exact hpoint k t⟩
  have hω0 (t : ℝ) : 0 ≤ ω t :=
    (norm_nonneg (D 0 t)).trans (le_ciSup (hbd t) 0)
  have hωA (t : ℝ) : ω t ≤ ∑' x, A t x := ciSup_le fun k => hpoint k t
  have hωm : Measurable ω := by
    have hcont (k : d → ℝ) : Continuous (D k) := by
      have hFc : Continuous F := by
        rw [show F = latticeFourierRadians b from funext hF]
        exact continuous_latticeFourierRadians hbs
      have hs : Continuous (shift k) := by
        apply continuous_pi
        intro i
        change Continuous (fun t : ℝ => k i + if i = j then t else 0)
        by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> fun_prop
      dsimp only [D]
      split_ifs
      · exact (hFc.comp hs).sub continuous_const
      · exact continuous_const.sub
          (((hFc.comp hs).add ((hFc.comp hs).comp continuous_neg)).div_const _)
    let E (t : ℝ) := ⨆ k, ENNReal.ofReal ‖D k t‖
    have hEm : Measurable E := (lowerSemicontinuous_iSup fun k =>
      (ENNReal.continuous_ofReal.comp (hcont k).norm).lowerSemicontinuous).measurable
    have heq (t : ℝ) : E t = ENNReal.ofReal (ω t) := by
      apply le_antisymm
      · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (le_ciSup (hbd t) k)
      · have hfin : E t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (iSup_le fun k => ENNReal.ofReal_le_ofReal (hpoint k t))
        rw [← ENNReal.ofReal_toReal hfin]
        apply ENNReal.ofReal_le_ofReal
        exact ciSup_le fun k => by
          simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
            ENNReal.toReal_mono hfin (le_iSup (fun k => ENNReal.ofReal ‖D k t‖) k)
    have hEq : ω = ENNReal.toReal ∘ E := by
      funext t
      rw [Function.comp_apply, heq, ENNReal.toReal_ofReal (hω0 t)]
    rw [hEq]
    exact hEm.ennreal_toReal
  refine ⟨hωm, ?_⟩
  let μ := volume.restrict (Ioi (0 : ℝ))
  let f (t : ℝ) := ω t / t ^ (1 + σ)
  let K (t : ℝ) (x : d → ℤ) := A t x / t ^ (1 + σ)
  let c := 1 / σ + 1 / ((ν : ℝ) - σ)
  let V (x : d → ℤ) := |(x j : ℝ)| ^ ((m : ℝ) + σ) * ‖a x‖
  have hV0 (x : d → ℤ) : 0 ≤ V x := by dsimp [V]; positivity
  have hVs : Summable V := ha.of_norm_bounded fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hV0 x)]
    dsimp only [V]
    gcongr
    linarith
  have hK0 (t : ℝ) (ht : 0 < t) (x : d → ℤ) : 0 ≤ K t x :=
    div_nonneg (hA0 t x) (Real.rpow_nonneg ht.le _)
  have hf0 : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    exact div_nonneg (hω0 t) (Real.rpow_nonneg ht.le _)
  have hfm : Measurable f := hωm.div (by fun_prop)
  have hKm (x : d → ℤ) : Measurable (fun t => K t x) := by unfold K A; fun_prop
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hInt (x : d → ℤ) : (∫⁻ t, ENNReal.ofReal (K t x) ∂μ) =
      ENNReal.ofReal (2 * c * V x) := by
    obtain ⟨hi, he⟩ := integrableOn_fourier_weight hσ hσν (abs_nonneg (x j : ℝ))
    let g (t : ℝ) := min 1 ((t * u x) ^ ν) / t ^ (1 + σ)
    have hg0 : 0 ≤ᵐ[μ] fun t => 2 * w x * g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
      dsimp [g]
      exact mul_nonneg (mul_nonneg (by norm_num) (hw0 x))
        (div_nonneg (le_min (by norm_num)
          (pow_nonneg (mul_nonneg (le_of_lt (show 0 < t from ht)) (abs_nonneg _)) _))
          (Real.rpow_nonneg (le_of_lt (show 0 < t from ht)) _))
    have hKeq : (fun t => K t x) =ᵐ[μ] fun t => 2 * w x * g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
      dsimp [K, A, g]
      rw [abs_of_pos ht]
      ring
    have hke : ∫⁻ t, ENNReal.ofReal (K t x) ∂μ =
        ∫⁻ t, ENNReal.ofReal (2 * w x * g t) ∂μ :=
      lintegral_congr_ae (hKeq.mono fun t h => congrArg ENNReal.ofReal h)
    have hgi : Integrable (fun t => 2 * w x * g t) μ := hi.const_mul _
    rw [hke, ← ofReal_integral_eq_lintegral_ofReal hgi hg0, integral_const_mul]
    change (∫ t in Ioi (0 : ℝ), g t) = _ at he
    rw [he]
    congr 1
    dsimp [w, u, c, V]
    rw [Real.rpow_add_of_nonneg (abs_nonneg _) (by positivity : 0 ≤ (m : ℝ)) hσ.le,
      Real.rpow_natCast]
    ring
  have htotal : (∫⁻ t, ENNReal.ofReal (f t) ∂μ) ≤ ENNReal.ofReal (2 * c * ∑' x, V x) := by
    calc
      _ ≤ ∫⁻ t, ∑' x, ENNReal.ofReal (K t x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
        rw [← ENNReal.ofReal_tsum_of_nonneg (hK0 t ht) ((hAs t).div_const _)]
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_div_const]
        exact div_le_div_of_nonneg_right (hωA t) (Real.rpow_nonneg (le_of_lt ht) _)
      _ = _ := by
        rw [lintegral_tsum (fun x => (hKm x).ennreal_ofReal.aemeasurable)]
        simp_rw [hInt]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) (hVs.mul_left _),
          tsum_mul_left]
  have hfin : HasFiniteIntegral f μ := (hasFiniteIntegral_iff_ofReal hf0).mpr
    (lt_of_le_of_lt htotal ENNReal.ofReal_lt_top)
  refine ⟨⟨hfm.aestronglyMeasurable, hfin⟩, ?_⟩
  change ∫ t, f t ∂μ ≤ 2 * c * ∑' x, V x
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hfm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end PercLib.Analysis
