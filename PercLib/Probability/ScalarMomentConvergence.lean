/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/CentralLimitTheorem/BerryEsseen/MethodOfMoments.lean
at 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Scalar moment convergence

Taylor remainders control the difference of the characteristic functions of two real laws.
Convergence of the raw moments and vanishing of the limiting even-moment remainder at every
frequency imply convergence of characteristic functions, and hence weak convergence along
countably generated filters.

## Main results

* `ProbabilityTheory.norm_charFun_sub_charFun_le_of_integrable_pow_two_mul`.
* `MeasureTheory.ProbabilityMeasure.tendsto_charFun_of_moments`.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_moments` and its summable-tail form.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate Topology

namespace ProbabilityTheory

/-- **Pointwise imaginary-exponential Taylor bound**: for every `n : ℕ` and `u : ℝ`,
`‖exp(I * u) - ∑ k ∈ range (n + 1), (I * u) ^ k / k!‖ ≤ |u| ^ (n + 1) / (n + 1)!`. -/
private theorem norm_exp_I_mul_sub_sum_range_le (n : ℕ) (u : ℝ) :
    ‖Complex.exp (Complex.I * u) -
        ∑ k ∈ Finset.range (n + 1), (Complex.I * u) ^ k / (k.factorial : ℂ)‖ ≤
      |u| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  induction n generalizing u with
  | zero => simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)
  | succ n ih =>
    wlog hu : 0 ≤ u generalizing u
    · have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (-u : ℝ)) -
          ∑ k ∈ Finset.range (n + 2), (Complex.I * (-u : ℝ)) ^ k / (k.factorial : ℂ)) =
        Complex.exp (Complex.I * u) -
          ∑ k ∈ Finset.range (n + 2), (Complex.I * u) ^ k / (k.factorial : ℂ) := by
        simp [← Complex.exp_conj]
      rw [← hconj, RCLike.norm_conj, ← abs_neg u]; exact this (-u) (by linarith)
    let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * x) -
      ∑ k ∈ Finset.range (n + 2), (Complex.I * x) ^ k / (k.factorial : ℂ)
    let f' : ℝ → ℂ := fun x ↦ Complex.I * (Complex.exp (Complex.I * x) -
      ∑ k ∈ Finset.range (n + 1), (Complex.I * x) ^ k / (k.factorial : ℂ))
    have hf (x : ℝ) : HasDerivAt f (f' x) x := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * y))
          (Complex.exp (Complex.I * x) * (Complex.I * 1)) x :=
        (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).cexp
      have hsum : HasDerivAt
          (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 2), (Complex.I * y) ^ k / (k.factorial : ℂ))
          (∑ k ∈ Finset.range (n + 2),
            (((k : ℂ) * (Complex.I * x) ^ (k - 1) * (Complex.I * 1)) / (k.factorial : ℂ))) x :=
        HasDerivAt.fun_sum fun k _ ↦
          ((Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).pow k).div_const _
      refine (hexp.sub hsum).congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel, mul_one]
      have hrew : ∑ k ∈ Finset.range (n + 1),
          ((↑(k + 1) : ℂ) * (Complex.I * x) ^ k * Complex.I) / ((k + 1).factorial : ℂ) =
          Complex.I * ∑ k ∈ Finset.range (n + 1), (Complex.I * x) ^ k / (k.factorial : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        push_cast at hk1 ⊢; field_simp [hk1, hkfac]
      rw [hrew]; dsimp only [f']; ring
    have hB (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ (n + 2) / ((n + 2).factorial : ℝ))
        (x ^ (n + 1) / ((n + 1).factorial : ℝ)) x := by
      convert (hasDerivAt_pow (n + 2) x).div_const ((n + 2).factorial : ℝ) using 1
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1f : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast at hn2 ⊢; field_simp [hn2, hn1f]; ring
    rw [abs_of_nonneg hu]
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt) ?_ hB
      (fun x hx ↦ by
        simp only [f', norm_mul, Complex.norm_I, one_mul]
        exact (ih x).trans_eq (by rw [abs_of_nonneg hx.1])) ⟨hu, le_rfl⟩
    simp only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [Finset.sum_eq_single 0] <;> [simp; (intro k _ hk; simp [zero_pow hk]); simp]

/-- On a finite Borel measure `μ` on `ℝ`, integrability of `x ↦ |x| ^ m` implies integrability of
all lower raw moments `x ↦ x ^ k` for `k ≤ m`. -/
private theorem integrable_pow_of_integrable_abs_pow {μ : Measure ℝ} [IsFiniteMeasure μ] {k m : ℕ}
    (hk : k ≤ m) (hint : Integrable (fun x : ℝ ↦ |x| ^ m) μ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |x| 1 with hle | hgt
  · linarith [pow_le_one₀ (abs_nonneg x) hle (n := k), pow_nonneg (abs_nonneg x) m]
  · linarith [pow_le_pow_right₀ hgt.le hk]

/-- The characteristic Taylor remainder is bounded by the next absolute moment times the
corresponding Taylor weight. -/
private theorem norm_charFun_sub_charFunTaylorPoly_le {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ}
    (hint : Integrable (fun x : ℝ ↦ |x| ^ (n + 1)) μ) (t : ℝ) :
    ‖charFun μ t - (∑ k ∈ Finset.range (n + 1),
        ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((∫ x : ℝ, x ^ k ∂μ : ℝ) : ℂ))‖ ≤
      |t| ^ (n + 1) / ((n + 1).factorial : ℝ) * ∫ x : ℝ, |x| ^ (n + 1) ∂μ := by
  have hexp_int : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))) μ :=
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hterm_int : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun x : ℝ ↦ (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) μ :=
    fun k hk ↦ by
      have hxk : Integrable (fun x : ℝ ↦ ((x ^ k : ℝ) : ℂ)) μ :=
        (integrable_pow_of_integrable_abs_pow (Finset.mem_range.mp hk).le hint).ofReal
      exact (hxk.const_mul ((Complex.I * t) ^ k / (k.factorial : ℂ))).congr
        (ae_of_all _ fun _ ↦ by simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring)
  rw [show charFun μ t -
      (∑ k ∈ Finset.range (n + 1),
        ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((∫ x : ℝ, x ^ k ∂μ : ℝ) : ℂ)) =
      ∫ x : ℝ, (Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range (n + 1), (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) ∂μ by
    rw [integral_sub hexp_int (integrable_finsetSum _ hterm_int), integral_finsetSum _ hterm_int,
      charFun_apply_real]
    congr 1
    · exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (fun x : ℝ ↦ (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) =
        fun x : ℝ ↦ ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) by
          ext x; simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring,
        integral_const_mul, integral_complex_ofReal]]
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun x ↦ ?_)).trans_eq
    (integral_const_mul _ _)
  exact (norm_exp_I_mul_sub_sum_range_le n (t * x)).trans_eq (by rw [abs_mul, mul_pow]; ring)

/-- **Billingsley's two-measure characteristic comparison inequality**: for probability measures
`μ, ν` on `ℝ` and `m : ℕ`, if `x ↦ x ^ (2 * m)` is integrable under both `μ` and `ν`, then
`‖charFun μ t - charFun ν t‖` is bounded by the weighted lower-moment differences for
`1 ≤ k < 2 * m` plus `|t| ^ (2 * m) / (2 * m)! * (∫ x ^ (2 * m) ∂μ + ∫ x ^ (2 * m) ∂ν)`. -/
theorem norm_charFun_sub_charFun_le_of_integrable_pow_two_mul (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m : ℕ)
    (hμ : Integrable (fun x : ℝ ↦ x ^ (2 * m)) μ) (hν : Integrable (fun x : ℝ ↦ x ^ (2 * m)) ν)
    (t : ℝ) : ‖charFun μ t - charFun ν t‖ ≤
      (∑ k ∈ Finset.Ico 1 (2 * m),
        |t| ^ k / (k.factorial : ℝ) * |∫ x : ℝ, x ^ k ∂μ - ∫ x : ℝ, x ^ k ∂ν|) +
      |t| ^ (2 * m) / ((2 * m).factorial : ℝ) *
        ((∫ x : ℝ, x ^ (2 * m) ∂μ) + ∫ x : ℝ, x ^ (2 * m) ∂ν) := by
  rcases m with _ | r
  · simp only [mul_zero, Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, integral_const, probReal_univ,
      smul_eq_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t))
  · have hn : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    have habs (x : ℝ) : |x| ^ (2 * (r + 1)) = x ^ (2 * (r + 1)) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    let polynomial (ρ : Measure ℝ) : ℂ :=
      ∑ k ∈ Finset.range ((2 * r + 1) + 1),
        ((Complex.I * t) ^ k / (k.factorial : ℂ)) * ((∫ x : ℝ, x ^ k ∂ρ : ℝ) : ℂ)
    have hpoly : ‖polynomial μ - polynomial ν‖ ≤
        ∑ k ∈ Finset.Ico 1 (2 * (r + 1)),
          |t| ^ k / (k.factorial : ℝ) * |∫ x : ℝ, x ^ k ∂μ - ∫ x : ℝ, x ^ k ∂ν| := by
      dsimp only [polynomial]
      rw [← hn, ← Finset.sum_sub_distrib,
        Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * (r + 1))]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, integral_const,
        probReal_univ, smul_eq_mul, Complex.ofReal_one, sub_self, zero_add]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    rw [show charFun μ t - charFun ν t =
      (polynomial μ - polynomial ν) +
      ((charFun μ t - polynomial μ) -
        (charFun ν t - polynomial ν)) by ring]
    refine (norm_add_le _ _).trans (add_le_add hpoly ((norm_sub_le _ _).trans ?_))
    have hb1 := norm_charFun_sub_charFunTaylorPoly_le (n := 2 * r + 1)
      (by simpa only [← hn, habs] using hμ) t
    have hb2 := norm_charFun_sub_charFunTaylorPoly_le (n := 2 * r + 1)
      (by simpa only [← hn, habs] using hν) t
    have hb1' : ‖charFun μ t - polynomial μ‖ ≤
        |t| ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * (r + 1)) ∂μ := by
      simpa only [polynomial, ← hn, fun x ↦ habs x] using hb1
    have hb2' : ‖charFun ν t - polynomial ν‖ ≤
        |t| ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * (r + 1)) ∂ν := by
      simpa only [polynomial, ← hn, fun x ↦ habs x] using hb2
    linarith

end ProbabilityTheory

namespace MeasureTheory

namespace ProbabilityMeasure

section FrechetShohat

variable {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

/-- **Fréchet–Shohat characteristic-function convergence from moments**: if all moments exist under
`ν` and eventually along `l` under `μs`, every raw moment converges to that of `ν`, and the even
moment tail `(t ^ (2 * m) / (2 * m)!) * ∫ x ^ (2 * m) ∂ν` vanishes as `m → ∞`, then
`charFun (μs i) t → charFun ν t` along `l` for every `t : ℝ`. -/
theorem tendsto_charFun_of_moments
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ))
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    (htail : ∀ t : ℝ, Tendsto
      (fun m : ℕ ↦ t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))
      atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun i ↦ charFun (μs i : Measure ℝ) t) l (𝓝 (charFun (ν : Measure ℝ) t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have htail_abs : Tendsto (fun m : ℕ ↦
      2 * (|t| ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ)))
      atTop (𝓝 0) := by simpa only [mul_zero] using (htail |t|).const_mul 2
  obtain ⟨m, _, hm_lt⟩ := ((eventually_ge_atTop 1).and
    (htail_abs.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hsum_lim : Tendsto (fun i ↦ ∑ k ∈ Finset.Ico 1 (2 * m),
      |t| ^ k / (k.factorial : ℝ) *
        |∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)|) l (𝓝 0) := by
    have hterm : ∀ k ∈ Finset.Ico 1 (2 * m), Tendsto (fun i ↦ |t| ^ k / (k.factorial : ℝ) *
        |∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)|) l (𝓝 0) :=
      fun k _ ↦ by
        have hsub := (hmom k).sub_const (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))
        simpa only [sub_self, abs_zero, mul_zero] using hsub.abs.const_mul (|t| ^ k / k.factorial)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Ico 1 (2 * m)) hterm
  have hrem_lim : Tendsto (fun i ↦ |t| ^ (2 * m) / ((2 * m).factorial : ℝ) *
      ((∫ x : ℝ, x ^ (2 * m) ∂(μs i : Measure ℝ)) + ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))) l
      (𝓝 (2 * (|t| ^ (2 * m) / ((2 * m).factorial : ℝ) *
        ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ)))) := by
    convert ((hmom (2 * m)).add_const (∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))).const_mul
      (|t| ^ (2 * m) / ((2 * m).factorial : ℝ)) using 2; ring
  filter_upwards [hμ_int (2 * m), hsum_lim.eventually (gt_mem_nhds (half_pos hε)),
    hrem_lim.eventually (gt_mem_nhds hm_lt)] with i hi_int hi_sum hi_rem
  rw [dist_eq_norm]
  exact (ProbabilityTheory.norm_charFun_sub_charFun_le_of_integrable_pow_two_mul
    (μs i : Measure ℝ) (ν : Measure ℝ) m hi_int (hν_int (2 * m)) t).trans_lt
      (add_lt_add hi_sum hi_rem |>.trans_eq (add_halves ε))

/-- Along a countably generated filter `l`, moment convergence to a probability measure `ν` whose
even moment tail
`(t ^ (2 * m) / (2 * m)!) * ∫ x ^ (2 * m) ∂ν` tends to `0` for every `t : ℝ` implies weak
convergence `μs → ν`. -/
theorem tendsto_of_moments [l.IsCountablyGenerated]
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ))
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    (htail : ∀ t : ℝ, Tendsto
      (fun m : ℕ ↦ t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))
      atTop (𝓝 0)) : Tendsto μs l (𝓝 ν) := by
  have hcf := tendsto_charFun_of_moments hν_int hμ_int hmom htail
  exact tendsto_iff_seq_tendsto.mpr fun u hu ↦ tendsto_of_tendsto_charFun fun t ↦ (hcf t).comp hu

/-- Summable even-moment series corollary of `ProbabilityMeasure.tendsto_of_moments`. -/
theorem tendsto_of_moments_of_summable [l.IsCountablyGenerated]
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ))
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))))
    (hsum : ∀ t : ℝ, Summable
      (fun m : ℕ ↦ t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(ν : Measure ℝ))) :
    Tendsto μs l (𝓝 ν) :=
  tendsto_of_moments hν_int hμ_int hmom fun t ↦ (hsum t).tendsto_atTop_zero

end FrechetShohat

end ProbabilityMeasure

end MeasureTheory
