/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Fourier representation of killed diagrams at a logarithmic boundary

The (s)-fold killed Green convolution at the origin is a normalized
radian-box integral. The one-dimensional power integrals record the
constants for an abrupt cutoff in the logarithmic radial variable.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Filter Asymptotics
open scoped Topology Asymptotics

namespace PercLib.Analysis

/-- The real radian defect of a symmetric probability law is nonnegative.
This bound allows the Fourier symbol to be negative. -/
theorem lattice_fourier_radian_defect_nonneg {d : ℕ} {p : (Fin d → ℤ) → ℝ}
    (hp : Summable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑' x, p x = 1)
    (k : Fin d → ℝ) :
    0 ≤ 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re := by
  have hnorm (x : Fin d → ℤ) : ‖(p x : ℂ)‖ = p x := by
    simp [Real.norm_eq_abs, abs_of_nonneg (hp₀ x)]
  have h := norm_latticeFourierRadians_le (f := fun x => (p x : ℂ)) (by simpa only [hnorm] using hp) k
  rw [sub_nonneg]
  exact (Complex.re_le_norm _).trans (by simpa only [hnorm, hp₁] using h)

/-- The diagonal of the killed (s)-fold Green convolution, in normalized radian
coordinates. The symmetry assumption ensures that the denominator is real. -/
theorem killed_diagram_eq_radian_integral {d : ℕ} {p : (Fin d → ℤ) → ℝ}
    (hp : Summable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (s : ℕ) :
    let f := fun x => (p x : ℂ)
    let G : (Fin d → ℤ) → ℂ := fun x => ∑' n, (t : ℂ) ^ n * latticeConvolutionPow f n x
    let q := fun k => 1 - (latticeFourierRadians f k).re
    latticeConvolutionPow G s 0 =
      ((((2 * Real.pi) ^ d)⁻¹ * ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        ((1 - t + t * q k)⁻¹) ^ s : ℝ) : ℂ) := by
  intro f G q
  have hp' : Summable fun x => ‖p x‖ := hp.norm
  have h := latticeFourier_resolvent hp hp₀ hp₁ ht₀ ht₁
  have hc := latticeFourier_convolutionPow h.1 s
  rw [latticeFourierRadians_inversion hc.1 0]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Complex.exp_zero,
    mul_one, Fintype.card_fin, Algebra.smul_def]
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun ((measurableSet_pi (Set.to_countable _)).2
    (Or.inl fun _ _ => measurableSet_Icc))
  intro k _
  rw [latticeFourierRadians_convolutionPow h.1, latticeFourierRadians, h.2.2]
  change (1 - (t : ℂ) * latticeFourierRadians f k)⁻¹ ^ s = _
  let S : ℝ := ∑' x, p x * Real.cos (∑ i, k i * (x i : ℝ))
  have hS : latticeFourierRadians f k = (S : ℂ) := by
    simpa only [S, Complex.ofReal_tsum, Complex.ofReal_mul] using
      latticeFourierRadians_eq_cosine_tsum hp' heven k
  have hq : q k = 1 - S := by simp only [q, hS, Complex.ofReal_re]
  change _ = (((1 - t + t * q k)⁻¹ ^ s : ℝ) : ℂ)
  rw [hS, hq]
  push_cast
  congr 3
  ring

/-- The transformed radial power has an integrable tail exactly on the
finite side of the logarithmic boundary. -/
theorem log_cutoff_tail_integrable_iff {u₀ γ : ℝ} (hu₀ : 0 < u₀) :
    IntegrableOn (fun u : ℝ => u ^ (-γ)) (Set.Ioi u₀) ↔ 1 < γ := by
  rw [integrableOn_Ioi_rpow_iff hu₀, neg_lt_neg_iff]

/-- On the finite side, a sharp logarithmic cutoff gives the entire tail
with its exact normalization. -/
theorem log_cutoff_tail_eq {α E γ : ℝ} (hα : 0 < α) (hE : 0 < E) (hγ : 1 < γ) :
    (∫ u in Set.Ioi (E / α), u ^ (-γ)) =
      α ^ (γ - 1) / (γ - 1) * E ^ (1 - γ) := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -γ < -1) (div_pos hE hα)]
  rw [show -γ + 1 = 1 - γ by ring, Real.div_rpow hE.le hα.le,
    show 1 - γ = -(γ - 1) by ring, Real.rpow_neg hα.le]
  field_simp

/-- Below the boundary the truncated power integral has a power-law
equivalent, including the factor from the cutoff scale (E/α). -/
theorem log_cutoff_power_integral_equivalent {α u₀ γ : ℝ}
    (hα : 0 < α) (hγ : γ < 1) :
    (fun E : ℝ => ∫ u in u₀..(E / α), u ^ (-γ)) ~[atTop]
      (fun E : ℝ => α ^ (γ - 1) / (1 - γ) * E ^ (1 - γ)) := by
  have hC : 0 < α ^ (γ - 1) / (1 - γ) := div_pos (Real.rpow_pos_of_pos hα _) (by linarith)
  have hlim : Tendsto (fun E : ℝ => E ^ (1 - γ)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hx : Tendsto (fun E : ℝ => α ^ (γ - 1) / (1 - γ) * E ^ (1 - γ)) atTop atTop :=
      hlim.const_mul_atTop hC
    have hb := (tendsto_const_nhds (x := u₀ ^ (1 - γ) / (1 - γ))).div_atTop hx
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    simp only [Pi.div_apply]
    rw [integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring,
      Real.div_rpow hE.le hα.le, show α ^ (1 - γ) = (α ^ (γ - 1))⁻¹ by
        rw [← Real.rpow_neg hα.le]; congr 1; ring]
    have hden := (Real.rpow_pos_of_pos hE (1 - γ)).ne'
    field_simp [hden, (Real.rpow_pos_of_pos hα (γ - 1)).ne', show 1 - γ ≠ 0 by linarith]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    exact (mul_pos hC (Real.rpow_pos_of_pos hE _)).ne'

/-- At the boundary, a multiplicative change of cutoff scale leaves
the leading constant of the logarithm unchanged. -/
theorem log_cutoff_inverse_integral_equivalent {α u₀ : ℝ} (hα : 0 < α) (hu₀ : 0 < u₀) :
    (fun E : ℝ => ∫ u in u₀..(E / α), u ^ (-1 : ℝ)) ~[atTop] Real.log := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hb := (tendsto_const_nhds (x := Real.log (α * u₀))).div_atTop Real.tendsto_log_atTop
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with E hE
    have hE₀ : 0 < E := by linarith
    simp only [Pi.div_apply]
    rw [show (∫ u in u₀..(E / α), u ^ (-1 : ℝ)) =
        ∫ u in u₀..(E / α), u⁻¹ by simp only [Real.rpow_neg_one],
      integral_inv_of_pos hu₀ (div_pos hE₀ hα), div_div,
      Real.log_div hE₀.ne' (mul_pos hα hu₀).ne', sub_div, div_self (Real.log_pos hE).ne']
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with E hE
    exact (Real.log_pos hE).ne'

private theorem exp_neg_image_Ioi (u₀ : ℝ) :
    (fun u : ℝ => Real.exp (-u)) '' Set.Ioi u₀ = Set.Ioo 0 (Real.exp (-u₀)) := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg hu)⟩
  · intro hr
    refine ⟨-Real.log r, ?_, by simp only [neg_neg, Real.exp_log hr.1]⟩
    have h := Real.log_lt_log hr.1 hr.2
    rw [Real.log_exp] at h
    change u₀ < -Real.log r
    linarith

/-- Under (u=log(1/r)), the radial critical integral becomes the
power integral in the logarithmic radius. The extra factor permits the
same substitution for a killing profile. -/
theorem log_radial_integral_substitution (F : ℝ → ℝ) (u₀ γ : ℝ) :
    (∫ r in Set.Ioo 0 (Real.exp (-u₀)), r⁻¹ * (Real.log r⁻¹) ^ (-γ) * F r) =
      ∫ u in Set.Ioi u₀, u ^ (-γ) * F (Real.exp (-u)) := by
  have hder (u : ℝ) :
      HasDerivWithinAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) (Set.Ioi u₀) u := by
    have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa only [mul_neg, mul_one, Function.comp_def] using
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
    exact h.hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi u₀) :=
    (Real.exp_injective.comp neg_injective).injOn
  rw [← exp_neg_image_Ioi, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun u _ => hder u) hinj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← Real.exp_neg,
    neg_neg, Real.log_exp]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The radial critical model at dimension (d=αs) is integrable exactly
when the logarithmic power exceeds one. -/
theorem log_radial_model_integrable_iff {u₀ γ : ℝ} (hu₀ : 0 < u₀) :
    IntegrableOn (fun r : ℝ => r⁻¹ * (Real.log r⁻¹) ^ (-γ))
      (Set.Ioo 0 (Real.exp (-u₀))) ↔ 1 < γ := by
  have hder (u : ℝ) :
      HasDerivWithinAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) (Set.Ioi u₀) u := by
    have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa only [mul_neg, mul_one, Function.comp_def] using
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
    exact h.hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi u₀) :=
    (Real.exp_injective.comp neg_injective).injOn
  rw [← exp_neg_image_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun u _ => hder u) hinj, ← log_cutoff_tail_integrable_iff hu₀]
  apply integrable_congr
  refine Eventually.of_forall fun u => ?_
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← Real.exp_neg,
    neg_neg, Real.log_exp]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The power of the logarithmic radius perturbs its exponential growth
rate by an arbitrarily small amount. -/
theorem log_killing_exponential_envelopes (α β : ℝ) {v ε : ℝ}
    (hv : 0 < v) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, Real.exp ((α - ε) * u) ≤ v⁻¹ * Real.exp (α * u) * u ^ (-β) ∧
      v⁻¹ * Real.exp (α * u) * u ^ (-β) ≤ Real.exp ((α + ε) * u) := by
  have hlog := (Real.isLittleO_log_id_atTop.const_mul_left (-β))
  have hc : (fun _ : ℝ => -Real.log v) =o[atTop] (fun u : ℝ => u) :=
    isLittleO_const_id_atTop _
  have he := (hc.add hlog).bound hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), he] with u hu hh
  simp only [Real.norm_eq_abs, abs_of_pos hu, abs_le] at hh
  have hmodel : v⁻¹ * Real.exp (α * u) * u ^ (-β) =
      Real.exp (-Real.log v + α * u + (-β) * Real.log u) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hv,
      Real.rpow_def_of_pos hu, mul_comm (Real.log u) (-β)]
  rw [hmodel, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith only [hh.1, hh.2]

/-- The cutoff profile lies in ([0,1]), its deficit is at most linear at
small arguments, and its value decays at least as the inverse power. -/
theorem power_resolvent_cutoff_bounds {z : ℝ} (hz : 0 ≤ z) (s : ℕ) :
    let w := (1 + z)⁻¹ ^ s
    0 ≤ w ∧ w ≤ 1 ∧ 1 - w ≤ (s : ℝ) * z ∧ (0 < z → w ≤ z⁻¹ ^ s) := by
  intro w
  have hpos : 0 < 1 + z := by positivity
  have ht : (1 + z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hnonneg : 0 ≤ (1 + z)⁻¹ := inv_nonneg.mpr hpos.le
  refine ⟨pow_nonneg hnonneg _, pow_le_one₀ hnonneg ht, ?_, fun hz' => ?_⟩
  · have hbase : 1 - (1 + z)⁻¹ ≤ z := by
      apply (sub_le_iff_le_add).mpr
      have h₁ : (1 + z) * (1 + z)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
      nlinarith only [h₁, mul_nonneg hz (sub_nonneg.mpr ht)]
    have hBern := one_add_mul_le_pow
      (show -2 ≤ (1 + z)⁻¹ - 1 by linarith) s
    rw [add_sub_cancel] at hBern
    have hm := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) s)
    dsimp only [w]
    linarith
  · apply pow_le_pow_left₀ hnonneg _ s
    exact inv_anti₀ hz' (by linarith)

end PercLib.Analysis
