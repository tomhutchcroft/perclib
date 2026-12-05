/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import TauCeti.Analysis.Fourier.Torus.Decay
public import PercLib.Analysis.LatticeFourier.Basic

/-!
# Fractional Fourier multipliers from symmetric differences

The scalar normalization is the integral of the cosine defect on the positive half-line.
The Bochner integral subtracts the average of the two opposite translations.

## Main results

* `integrableOn_cos_defect_rpow` gives the finite and positive scalar normalization integral.
* `integral_cos_defect_rpow_mul` gives the scaling identity for that integral.
* `mFourierCoeff_fractional_symmetric_difference` evaluates the Bochner integral's coefficients.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PercLib.Analysis

private theorem integrableOn_rpow_smul_of_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContinuousOn f (Ioi 0)) {σ θ C M : ℝ} (hσ : 0 < σ) (hθ : σ < θ)
    (hsmall : ∀ t ∈ Ioc 0 1, ‖f t‖ ≤ C * t ^ θ) (hlarge : ∀ t ∈ Ioi 1, ‖f t‖ ≤ M) :
    IntegrableOn (fun t => (t ^ (-(1 + σ))) • f t) (Ioi 0) := by
  have hcont : ContinuousOn (fun t => (t ^ (-(1 + σ))) • f t) (Ioi 0) :=
    (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht))).smul hf
  have hnear : IntegrableOn (fun t : ℝ => C * t ^ (θ - (1 + σ))) (Ioc 0 1) :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
      (by linarith : -1 < θ - (1 + σ))).congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul C
  have hfar : IntegrableOn (fun t : ℝ => M * t ^ (-(1 + σ))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + σ) < -1) zero_lt_one).const_mul M
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  apply IntegrableOn.union
  · refine hnear.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_))
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc
      _ ≤ t ^ (-(1 + σ)) * (C * t ^ θ) :=
        mul_le_mul_of_nonneg_left (hsmall t ht) (Real.rpow_nonneg ht.1.le _)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add ht.1]
        ring
  · refine hfar.mono' ((hcont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable
      measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
        (Filter.Eventually.of_forall fun t ht => ?_))
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht' _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hlarge t ht) (Real.rpow_nonneg ht' _)

/-- The scalar integral for the absolute fractional multiplier is positive and integrable
for every order strictly between zero and two. -/
theorem integrableOn_cos_defect_rpow {σ : ℝ} (hσ : 0 < σ) (hσ₂ : σ < 2) :
    let f := fun t : ℝ => t ^ (-(1 + σ)) * (1 - Real.cos t)
    IntegrableOn f (Ioi 0) ∧ 0 < ∫ t in Ioi (0 : ℝ), f t := by
  intro f
  have hnon (t : ℝ) : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one _)
  have hf : IntegrableOn f (Ioi 0) := by
    refine integrableOn_rpow_smul_of_bounds (f := fun t => 1 - Real.cos t)
      (by fun_prop) hσ hσ₂ (C := 1 / 2) (M := 2) ?_ ?_
    · intro t ht
      rw [Real.norm_of_nonneg (hnon t)]
      have hsin := Real.sin_sq_le_sq (x := t / 2)
      have he : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        convert Real.cos_two_mul_eq_one_sub (t / 2) using 2; ring
      rw [he, Real.rpow_two]
      nlinarith
    · intro t _
      rw [Real.norm_of_nonneg (hnon t)]
      linarith [Real.neg_one_le_cos t]
  refine ⟨hf, (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t (ht : 0 < t) =>
      mul_nonneg (Real.rpow_nonneg ht.le _) (hnon t))) hf).2 ?_⟩
  have hsub : Ioo (0 : ℝ) Real.pi ⊆ Function.support f ∩ Ioi 0 := by
    intro t ht
    have hc : Real.cos t < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
    exact ⟨(mul_pos (Real.rpow_pos_of_pos ht.1 _) (sub_pos.mpr hc)).ne', ht.1⟩
  exact (by simp [Real.volume_Ioo, Real.pi_pos] : 0 < volume (Ioo (0 : ℝ) Real.pi)).trans_le
    (measure_mono hsub)

/-- Scaling the argument of the cosine defect scales its half-line integral by
the absolute frequency to the fractional power. -/
theorem integral_cos_defect_rpow_mul {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), t ^ (-(1 + σ)) * (1 - Real.cos (x * t))) =
      |x| ^ σ * ∫ t in Ioi (0 : ℝ), t ^ (-(1 + σ)) * (1 - Real.cos t) := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hσ.ne']
  let b := |x|
  have hb : 0 < b := abs_pos.mpr hx
  let f (t : ℝ) := t ^ (-(1 + σ)) * (1 - Real.cos t)
  have hcos (t : ℝ) : Real.cos (x * t) = Real.cos (b * t) := by
    rcases le_or_gt 0 x with hp | hn
    · rw [show b = x from abs_of_nonneg hp]
    · rw [show b = -x from abs_of_neg hn, neg_mul, Real.cos_neg]
  calc
    _ = ∫ t in Ioi (0 : ℝ), b ^ (1 + σ) * f (b * t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [hcos]
      have htp : 0 < t := ht
      dsimp [f]
      rw [Real.mul_rpow hb.le htp.le]
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero, one_mul]
    _ = b ^ (1 + σ) * (b⁻¹ * ∫ t in Ioi (0 : ℝ), f t) := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi f 0 hb, mul_zero, smul_eq_mul]
    _ = _ := by
      have hbn : b⁻¹ = b ^ (-1 : ℝ) := by rw [Real.rpow_neg hb.le, Real.rpow_one]
      rw [← mul_assoc, hbn, ← Real.rpow_add hb, show 1 + σ + (-1) = σ by ring]


open UnitAddTorus

private theorem mFourierCoeff_congr_ae_complex {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (hfg : f =ᵐ[volume] g) (x : Fin d → ℤ) : mFourierCoeff f x = mFourierCoeff g x := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (hfg.mono fun z hz => by dsimp only; rw [hz])

/-- A Fourier coefficient is a bounded linear functional on torus `Lᵖ` for `p ≥ 1`. -/
private theorem exists_mFourierCoeff_clm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : Fin d → ℤ) :
    ∃ L : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))) →L[ℝ] ℂ,
      ∀ A, L A = mFourierCoeff A x := by
  let P := Lp ℂ p (volume : Measure (UnitAddTorus (Fin d)))
  have hInt (A : P) : Integrable (A : UnitAddTorus (Fin d) → ℂ) :=
    (Lp.memLp A).integrable (Fact.out : 1 ≤ p)
  let L : P →ₗ[ℝ] ℂ :=
    { toFun := fun A => mFourierCoeff A x
      map_add' := fun A B =>
        (mFourierCoeff_congr_ae_complex (Lp.coeFn_add A B) x).trans
          (mFourierCoeff_add (hInt A) (hInt B) x)
      map_smul' := fun r A => by
        rw [RingHom.id_apply]
        refine (mFourierCoeff_congr_ae_complex (Lp.coeFn_smul r A) x).trans ?_
        change mFourierCoeff ((r : ℂ) • (A : UnitAddTorus (Fin d) → ℂ)) x = _
        rw [mFourierCoeff_smul]
        rfl }
  have hbound (A : P) : ‖L A‖ ≤ 1 * ‖A‖ := by
    rw [one_mul]
    change ‖mFourierCoeff A x‖ ≤ _
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]
    rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable A), Lp.norm_def,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable A)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top A)
      (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p))
  exact ⟨L.mkContinuous 1 hbound, fun _ => rfl⟩

/-- The normalized Bochner integral of symmetric radian differences has inverse Fourier
coefficient `|x j|^σ` times the original coefficient, for each lattice frequency. -/
theorem mFourierCoeff_fractional_symmetric_difference {d : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (j : Fin d)
    (A : Lp ℂ p (volume : Measure (UnitAddTorus (Fin d))))
    {σ θ C : ℝ} (hσ : 0 < σ) (hσ₂ : σ < 2) (hθ : σ < θ) :
    let v := fun (t : ℝ) (i : Fin d) =>
      ((if i = j then t / (2 * Real.pi) else 0 : ℝ) : UnitAddCircle)
    let T := fun t => Lp.compMeasurePreserving (fun z => z + v t)
      (measurePreserving_add_right volume (v t)) A
    let δ := fun t => A - (1 / 2 : ℝ) • (T t + T (-t))
    let K := fun t : ℝ => t ^ (-(1 + σ)) * (1 - Real.cos t)
    let Z := ∫ t in Ioi (0 : ℝ), K t
    let F := fun t : ℝ => (t ^ (-(1 + σ))) • δ t
    let B := Z⁻¹ • ∫ t in Ioi (0 : ℝ), F t
    (∀ t ∈ Ioc 0 1, ‖δ t‖ ≤ C * t ^ θ) →
      IntegrableOn K (Ioi 0) ∧ 0 < Z⁻¹ ∧ IntegrableOn F (Ioi 0) ∧
      ∀ x : Fin d → ℤ, mFourierCoeff B x =
        (|((x j : ℤ) : ℝ)| ^ σ) • mFourierCoeff A x := by
  intro v T δ K Z F B hsmall
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    by_cases hi : i = j
    · simp only [v, hi, ite_true]
      exact (AddCircle.continuous_mk' 1).comp (continuous_id.div_const (2 * Real.pi))
    · simp only [v, hi, ite_false]
      exact continuous_const
  have harg : Continuous (fun z : ℝ × UnitAddTorus (Fin d) => z.2 + v z.1) :=
    continuous_snd.add (hv.comp continuous_fst)
  let G := ContinuousMap.curry ⟨_, harg⟩
  have hG : Continuous G := G.continuous
  have hT : Continuous T :=
    continuous_const.compMeasurePreservingLp hG
      (fun t => measurePreserving_add_right volume (v t)) hp
  have hδ : Continuous δ :=
    continuous_const.sub ((hT.add (hT.comp continuous_neg)).const_smul (1 / 2 : ℝ))
  have hTnorm (t : ℝ) : ‖T t‖ = ‖A‖ := Lp.norm_compMeasurePreserving _ _
  have hlarge (t : ℝ) (_ : t ∈ Ioi (1 : ℝ)) : ‖δ t‖ ≤ 2 * ‖A‖ := by
    dsimp only [δ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := norm_add_le (T t) (T (-t))
    rw [hTnorm, hTnorm] at h
    linarith
  have hF : IntegrableOn F (Ioi 0) :=
    integrableOn_rpow_smul_of_bounds hδ.continuousOn hσ hθ hsmall hlarge
  obtain ⟨hK, hZ⟩ := integrableOn_cos_defect_rpow hσ hσ₂
  change IntegrableOn K (Ioi 0) at hK
  change 0 < Z at hZ
  refine ⟨hK, inv_pos.mpr hZ, hF, ?_⟩
  intro x
  obtain ⟨L, hL⟩ := exists_mFourierCoeff_clm (p := p) x
  have hTv (t : ℝ) : L (T t) = mFourier x (v t) * L A := by
    rw [hL, hL]
    exact (mFourierCoeff_congr_ae_complex (Lp.coeFn_compMeasurePreserving A _) x).trans
      (mFourierCoeff_comp_add _ _ x)
  have hvx (t : ℝ) : mFourier x (v t) = Complex.exp ((x j : ℂ) * (t : ℂ) * Complex.I) := by
    dsimp only [v]
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    · intro i _ hi
      simp [hi]
    · simp
  have hLδ (t : ℝ) : L (δ t) = (1 - Real.cos ((x j : ℝ) * t)) • L A := by
    rw [show δ t = A - (1 / 2 : ℝ) • (T t + T (-t)) from rfl,
      map_sub, map_smul, map_add, hTv, hTv, hvx, hvx]
    have e : Complex.exp ((x j : ℂ) * (t : ℂ) * Complex.I) +
        Complex.exp ((x j : ℂ) * ((-t : ℝ) : ℂ) * Complex.I) =
        2 * (Real.cos ((x j : ℝ) * t) : ℂ) := by
      simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_neg, mul_neg, neg_mul] using
        (Complex.two_cos ((x j : ℂ) * (t : ℂ))).symm
    rw [← add_mul, e]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_sub]
    ring
  rw [← hL, ← hL]
  change L (Z⁻¹ • ∫ t in Ioi (0 : ℝ), F t) = _
  rw [map_smul, ← L.integral_comp_comm hF]
  have hfun (t : ℝ) : L (F t) =
      (t ^ (-(1 + σ)) * (1 - Real.cos ((x j : ℝ) * t))) • L A := by
    rw [show F t = (t ^ (-(1 + σ))) • δ t from rfl, map_smul, hLδ, smul_smul]
  simp_rw [hfun]
  rw [integral_smul_const, integral_cos_defect_rpow_mul hσ]
  simp only [smul_smul]
  change (Z⁻¹ * (|((x j : ℤ) : ℝ)| ^ σ * Z)) • L A = _
  rw [mul_left_comm, inv_mul_cancel₀ hZ.ne', mul_one]

end PercLib.Analysis
