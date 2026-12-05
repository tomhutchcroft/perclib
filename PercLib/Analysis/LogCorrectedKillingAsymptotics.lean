/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fourier representation of killed diagrams at a logarithmic boundary

The (s)-fold killed Green convolution at the origin is a normalized
radian-box integral. The one-dimensional power integrals record the
constants for an abrupt cutoff in the logarithmic radial variable.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Filter Asymptotics
open scoped Topology Asymptotics ComplexConjugate ENNReal

namespace PercLib.Analysis

/-- The real radian defect of a symmetric probability law is nonnegative.
This bound allows the Fourier symbol to be negative. -/
theorem lattice_fourier_radian_defect_nonneg {d : ℕ} {p : (Fin d → ℤ) → ℝ}
    (hp : Summable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑' x, p x = 1)
    (k : Fin d → ℝ) :
    0 ≤ 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re := by
  have hnorm (x : Fin d → ℤ) : ‖(p x : ℂ)‖ = p x := by
    simp [Real.norm_eq_abs, abs_of_nonneg (hp₀ x)]
  have h := norm_latticeFourierRadians_le (f := fun x => (p x : ℂ))
    (by simpa only [hnorm] using hp) k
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

/-- A generating symmetric walk has strictly positive real Fourier defect
at every nonzero point of the closed radian fundamental box. -/
theorem lattice_fourier_radian_defect_pos {d : ℕ} {p : (Fin d → ℤ) → ℝ}
    (hp : Summable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p)
    (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤)
    {k : Fin d → ℝ} (hk : ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) (hk₀ : k ≠ 0) :
    0 < 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re := by
  classical
  by_contra! hn
  have hq := le_antisymm hn (lattice_fourier_radian_defect_nonneg hp hp₀ hp₁ k)
  let θ : UnitAddTorus (Fin d) := fun i => (k i / (2 * Real.pi) : ℝ)
  let φ : (Fin d → ℤ) → ℝ := fun x => ∑ i, k i * (x i : ℝ)
  have hf : latticeFourierRadians (fun x => (p x : ℂ)) k =
      ((∑' x, p x * Real.cos (φ x) : ℝ) : ℂ) := by
    simpa only [φ, Complex.ofReal_tsum, Complex.ofReal_mul] using
      latticeFourierRadians_eq_cosine_tsum hp.norm heven k
  rw [hf, Complex.ofReal_re] at hq
  let w : (Fin d → ℤ) → ℝ := fun x => p x * (1 - Real.cos (φ x))
  have hw : 0 ≤ w := fun x => mul_nonneg (hp₀ x) (sub_nonneg.mpr (Real.cos_le_one _))
  have hcos : Summable fun x => p x * Real.cos (φ x) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hp
    intro x
    rw [norm_mul, Real.norm_of_nonneg (hp₀ x), Real.norm_eq_abs]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (hp₀ x)
  have hs : Summable w := by simpa only [w, mul_sub, mul_one] using hp.sub hcos
  have hwz : ∑' x, w x = 0 := by
    simp only [w, mul_sub, mul_one, hp.tsum_sub hcos, hp₁, hq]
  have hwp (x : Fin d → ℤ) (hx : 0 < p x) : Real.cos (φ x) = 1 := by
    have h := hs.le_tsum x fun y _ => hw y
    rw [hwz] at h
    have hz : w x = 0 := le_antisymm h (hw x)
    have hh := (mul_eq_zero.mp hz).resolve_left hx.ne'
    exact (sub_eq_zero.mp hh).symm
  let Q : AddSubgroup (Fin d → ℤ) :=
    { carrier := {x | mFourier x θ = 1}
      zero_mem' := by simp [mFourier_zero]
      add_mem' := fun {x y} hx hy => by
        change mFourier (x + y) θ = 1
        rw [mFourier_add, show mFourier x θ = 1 from hx, show mFourier y θ = 1 from hy, one_mul]
      neg_mem' := fun {x} hx => by
        change mFourier (-x) θ = 1
        rw [mFourier_neg, show mFourier x θ = 1 from hx, map_one] }
  have hQ : AddSubgroup.closure {x | 0 < p x} ≤ Q := by
    apply (AddSubgroup.closure_le Q).mpr
    intro x hx
    change mFourier x θ = 1
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (hwp x hx)
    have he : (∑ i, (k i : ℂ) * (x i : ℂ)) = (φ x : ℂ) := by simp [φ]
    rw [show mFourier x θ = _ from mFourier_radians x k, he, ← hn]
    push_cast
    rw [show Complex.I * ((n : ℂ) * (2 * (Real.pi : ℂ))) =
      n * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [hgen] at hQ
  apply hk₀
  funext i
  let e : Fin d → ℤ := Pi.single i 1
  have hmem : e ∈ Q := hQ (show e ∈ (⊤ : AddSubgroup _) from trivial)
  change mFourier e θ = 1 at hmem
  rw [show mFourier e θ = _ from mFourier_radians e k] at hmem
  have hE : (∑ j, (k j : ℂ) * (e j : ℂ)) = (k i : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne hj]
    · simp
  rw [hE, mul_comm Complex.I] at hmem
  have hre := congrArg Complex.re hmem
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(hk i).1, Real.pi_pos])
    (by linarith [(hk i).2, Real.pi_pos])).mp hre

/-- A positive lower bound for the radian defect is uniform on a compact
part of the fundamental box that excludes zero. -/
theorem lattice_fourier_radian_defect_uniform_lower {d : ℕ} {p : (Fin d → ℤ) → ℝ}
    (hp : Summable p) (hp₀ : ∀ x, 0 ≤ p x) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hK₀ : 0 ∉ K)
    (hbox : ∀ k ∈ K, ∀ i, k i ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ b > 0, ∀ k ∈ K, b ≤ 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re := by
  by_cases h : K.Nonempty
  · have hnorm : Summable fun x => ‖(p x : ℂ)‖ := by simpa only [Complex.norm_real] using hp.norm
    have hcont : Continuous fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re :=
      continuous_const.sub (Complex.continuous_re.comp (continuous_latticeFourierRadians hnorm))
    obtain ⟨k, hk, hmin⟩ := hK.exists_isMinOn h hcont.continuousOn
    exact ⟨_, lattice_fourier_radian_defect_pos hp hp₀ hp₁ heven hgen (hbox k hk)
      (fun e => hK₀ (e ▸ hk)), fun _ hx => hmin hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h
    exact ⟨1, zero_lt_one, by simp [h]⟩

private theorem ennreal_tsum_iSup_of_monotone {ι : Type*} {F : ℕ → ι → ℝ≥0∞}
    (hF : Monotone F) : (∑' x, ⨆ n, F n x) = ⨆ n, ∑' x, F n x := by
  simp only [tsum_eq_iSup_sum, ENNReal.finsetSum_iSup_of_monotone (fun x i j hij => hF hij x)]
  exact iSup_comm

private theorem ennreal_iSup_mul_of_monotone {a b : ℕ → ℝ≥0∞}
    (ha : Monotone a) (hb : Monotone b) :
    (⨆ n, a n) * (⨆ n, b n) = ⨆ n, a n * b n := by
  apply le_antisymm
  · rw [ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    exact iSup₂_le fun i j => le_iSup_of_le (max i j)
      (mul_le_mul' (ha (le_max_left _ _)) (hb (le_max_right _ _)))
  · exact ENNReal.iSup_mul_le

private theorem ennreal_iSup_pow_of_monotone {u : ℕ → ℝ≥0∞} (hu : Monotone u) (s : ℕ) :
    (⨆ n, u n) ^ s = ⨆ n, u n ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      simp only [pow_succ]
      rw [ih, ennreal_iSup_mul_of_monotone (fun i j h => pow_le_pow_left' (hu h) s) hu]

private theorem ennreal_convolution_powers_mono {d : ℕ} {f g : (Fin d → ℤ) → ℝ≥0∞}
    (hfg : f ≤ g) (s : ℕ) :
    (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * f (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) ≤
    (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * g (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
      intro x
      exact tsum_le_tsum fun y => mul_le_mul' (ih y) (hfg (x - y))

private theorem ennreal_convolution_power_iSup {d : ℕ} {f : ℕ → (Fin d → ℤ) → ℝ≥0∞}
    (hf : Monotone f) (s : ℕ) (x : Fin d → ℤ) :
    (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * ⨆ n, f n (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) x =
    ⨆ n, (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * f n (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
      let P (n : ℕ) : (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
        (fun _ h x => ∑' y, h y * f n (x - y)) s
      have hm : Monotone P := fun i j hij => ennreal_convolution_powers_mono (hf hij) s
      change (∑' y, (Nat.rec (fun x => if x = 0 then 1 else 0)
        (fun _ h x => ∑' z, h z * ⨆ n, f n (x - z)) s : (Fin d → ℤ) → ℝ≥0∞) y *
          (⨆ n, f n (x - y))) = ⨆ n, ∑' y, P n y * f n (x - y)
      simp_rw [ih]
      change (∑' y, (⨆ n, P n y) * (⨆ n, f n (x - y))) =
        ⨆ n, ∑' y, P n y * f n (x - y)
      calc
        _ = ∑' y, ⨆ n, P n y * f n (x - y) := by
          apply tsum_congr
          intro y
          exact ennreal_iSup_mul_of_monotone (fun i j h => hm h y)
            (fun i j h => hf h (x - y))
        _ = _ := ennreal_tsum_iSup_of_monotone
          fun i j hij y => mul_le_mul' (hm hij y) (hf hij _)

/-- Extended Green convolution at criticality is the increasing supremum
of the killed convolutions along any sequence of masses increasing to one. -/
theorem critical_green_convolution_eq_iSup {d : ℕ}
    (p : (Fin d → ℤ) → ℝ≥0∞) (t : ℕ → ℝ≥0∞) (ht : Monotone t) (ht₁ : ⨆ n, t n = 1)
    (s : ℕ) (x : Fin d → ℤ) :
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * p (x - y))
    let G := fun t x => ∑' n, t ^ n * P n x
    let D := fun t => (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * G t (x - y)) s : (Fin d → ℤ) → ℝ≥0∞)
    D 1 x = ⨆ n, D (t n) x := by
  intro P G D
  have hG : Monotone fun t => G t := by
    intro u v huv x
    apply tsum_le_tsum
    intro n
    exact mul_le_mul_left (pow_le_pow_left' huv n) (P n x)
  have hGsup (x : Fin d → ℤ) : G 1 x = ⨆ n, G (t n) x := by
    have hs := ennreal_tsum_iSup_of_monotone
      (F := fun m n => t m ^ n * P n x)
      (fun i j hij n => mul_le_mul_left (pow_le_pow_left' (ht hij) n) (P n x))
    simp_rw [← ENNReal.iSup_mul, ← ennreal_iSup_pow_of_monotone ht, ht₁] at hs
    exact hs
  change (Nat.rec (fun x => if x = 0 then 1 else 0)
    (fun _ h x => ∑' y, h y * G 1 (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) x = _
  simp_rw [hGsup]
  exact ennreal_convolution_power_iSup (hG.comp ht) s x

private theorem lattice_convolution_power_ennreal {d : ℕ} (p : (Fin d → ℤ) → ℝ)
    (hp : Summable p) (hp₀ : 0 ≤ p) (s : ℕ) (x : Fin d → ℤ) :
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * ENNReal.ofReal (p (x - y)))
    let L := latticeConvolutionPow (fun x => (p x : ℂ))
    P s x = ENNReal.ofReal (L s x).re ∧ L s x = ((L s x).re : ℂ) ∧ 0 ≤ (L s x).re := by
  intro P L
  have hp' : Summable fun x => ‖(p x : ℂ)‖ := by simpa only [Complex.norm_real] using hp.norm
  induction s generalizing x with
  | zero =>
      by_cases hx : x = 0 <;> simp [P, L, latticeConvolutionPow, hx]
  | succ n ih =>
      let T : (Fin d → ℤ) → ℝ := fun y => (L n y).re * p (x - y)
      have hT₀ : ∀ y, 0 ≤ T y := fun y => mul_nonneg (ih y).2.2 (hp₀ _)
      have hTs : Summable T := by
        have hs : Summable fun y => ‖L n y‖ * ∑' z, p z :=
          (latticeFourier_convolutionPow hp' n).1.mul_right _
        refine Summable.of_nonneg_of_le hT₀ (fun y => ?_) hs
        exact mul_le_mul ((Complex.re_le_norm _)) (hp.le_tsum _ (fun j _ => hp₀ j))
          (hp₀ _) (norm_nonneg _)
      have hL : L (n + 1) x = ((∑' y, T y : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        apply tsum_congr
        intro y
        rw [show (T y : ℂ) = ((L n y).re : ℂ) * (p (x - y) : ℂ) from Complex.ofReal_mul _ _]
        rw [← (ih y).2.1]
      have hre : (L (n + 1) x).re = ∑' y, T y := by rw [hL, Complex.ofReal_re]
      refine ⟨?_, hL.trans (congrArg Complex.ofReal hre.symm), hre ▸ tsum_nonneg hT₀⟩
      change (∑' y, P n y * ENNReal.ofReal (p (x - y))) = _
      rw [hre, ENNReal.ofReal_tsum_of_nonneg hT₀ hTs]
      apply tsum_congr fun y => ?_
      rw [(ih y).1, ENNReal.ofReal_mul (ih y).2.2]

/-- The extended nonnegative spatial diagram agrees with the absolutely
summable killed convolution at each finite killing parameter. -/
theorem killed_diagram_ennreal_eq_ofReal {d : ℕ} {p : (Fin d → ℤ) → ℝ}
    (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (s : ℕ) (x : Fin d → ℤ) :
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * ENNReal.ofReal (p (x - y)))
    let G := fun x => ∑' n, ENNReal.ofReal t ^ n * P n x
    let f := fun x => (p x : ℂ)
    let F : (Fin d → ℤ) → ℂ := fun x => ∑' n, (t : ℂ) ^ n * latticeConvolutionPow f n x
    (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * G (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) x =
      ENNReal.ofReal (latticeConvolutionPow F s x).re := by
  classical
  intro P G f F
  let L := latticeConvolutionPow f
  have hf₀ (x : Fin d → ℤ) : ‖f x‖ = p x := by
    simp [f, Real.norm_eq_abs, abs_of_nonneg (hp₀ x)]
  have hf : Summable fun x => ‖f x‖ := by simpa only [hf₀] using hp
  have hf₁ : ∑' x, ‖f x‖ = 1 := by simpa only [hf₀] using hp₁
  have hL (n : ℕ) (x : Fin d → ℤ) :=
    lattice_convolution_power_ennreal p hp hp₀ n x
  have hmass (n : ℕ) : ∑' x, ‖L n x‖ ≤ 1 := by
    induction n with
    | zero =>
        dsimp only [L, latticeConvolutionPow]
        rw [tsum_eq_single 0]
        · simp
        · intro y hy
          simp [hy]
    | succ n ih =>
        have hh := (latticeFourier_convolution (latticeFourier_convolutionPow hf n).1 hf).2.2
        simpa only [L, latticeConvolutionPow, hf₁, mul_one] using
          hh.trans (by simpa only [hf₁, mul_one] using ih)
  let R := fun x => (F x).re
  have hrep (x : Fin d → ℤ) : G x = ENNReal.ofReal (R x) ∧ F x = (R x : ℂ) ∧ 0 ≤ R x := by
    let T : ℕ → ℝ := fun n => t ^ n * (L n x).re
    have hT₀ (n : ℕ) : 0 ≤ T n := mul_nonneg (pow_nonneg ht₀ n) (hL n x).2.2
    have hTs : Summable T := by
      apply Summable.of_nonneg_of_le hT₀ _ (summable_geometric_of_lt_one ht₀ ht₁)
      intro n
      have hh := (latticeFourier_convolutionPow hf n).1.le_tsum x (fun _ _ => norm_nonneg _)
      have hn := (Complex.re_le_norm _).trans (hh.trans (hmass n))
      simpa only [T, mul_one] using mul_le_mul_of_nonneg_left hn (pow_nonneg ht₀ n)
    have heq : F x = ((∑' n, T n : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      rw [show (T n : ℂ) = (t : ℂ) ^ n * ((L n x).re : ℂ) by
        simp only [T, Complex.ofReal_mul, Complex.ofReal_pow], ← (hL n x).2.1]
    have hre : R x = ∑' n, T n := by simp only [R, heq, Complex.ofReal_re]
    refine ⟨?_, heq.trans (congrArg Complex.ofReal hre.symm), hre ▸ tsum_nonneg hT₀⟩
    rw [hre, ENNReal.ofReal_tsum_of_nonneg hT₀ hTs]
    apply tsum_congr
    intro n
    rw [show P n x = ENNReal.ofReal (L n x).re from (hL n x).1,
      ← ENNReal.ofReal_pow ht₀, ← ENNReal.ofReal_mul (pow_nonneg ht₀ n)]
  have hRs : Summable R := by
    apply Summable.of_nonneg_of_le (fun x => (hrep x).2.2) (fun _ => Complex.re_le_norm _)
    exact (latticeFourier_resolvent hp hp₀ hp₁ ht₀ ht₁).1
  simp_rw [(fun y => (hrep y).1)]
  have hFR : F = fun y => (R y : ℂ) := funext fun y => (hrep y).2.1
  rw [hFR]
  exact (lattice_convolution_power_ennreal R hRs (fun y => (hrep y).2.2) s x).1

/-- The extended integral at zero killing is the limit of the killed
integrals. The region where the Fourier symbol is negative is bounded
and is handled by dominated convergence. -/
theorem tendsto_killed_resolvent_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {q : X → ℝ} (hq : Measurable q)
    (hq₀ : ∀ᵐ x ∂μ, 0 < q x) (s : ℕ) {t : ℕ → ℝ} (ht : Monotone t)
    (ht₀ : ∀ n, 0 ≤ t n) (ht₁ : ∀ n, t n < 1) (htlim : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ((1 - t n + t n * q x)⁻¹ ^ s) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal ((q x)⁻¹ ^ s) ∂μ)) := by
  let B := {x | q x ≤ 1}
  let F : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal ((1 - t n + t n * q x)⁻¹ ^ s)
  let H : X → ℝ≥0∞ := fun x => ENNReal.ofReal ((q x)⁻¹ ^ s)
  have hB : MeasurableSet B := measurableSet_le hq measurable_const
  have hF (n : ℕ) : Measurable (F n) := by dsimp [F]; fun_prop
  have hlim (x : X) (hx : 0 < q x) : Tendsto (fun n => F n x) atTop (𝓝 (H x)) := by
    have he : Tendsto (fun n => 1 - t n + t n * q x) atTop (𝓝 (q x)) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub htlim
      simpa only [sub_self, one_mul, zero_add] using
        hsub.add (htlim.mul (tendsto_const_nhds (x := q x)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((he.inv₀ hx.ne').pow s)
  have hmono : ∀ᵐ x ∂μ.restrict B, Monotone (fun n => F n x) := by
    filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae hq₀] with x hx hqpos
    intro i j hij
    have hi : 0 < 1 - t i + t i * q x :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr (ht₁ i)) (mul_nonneg (ht₀ i) hqpos.le)
    have hj : 0 < 1 - t j + t j * q x :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr (ht₁ j)) (mul_nonneg (ht₀ j) hqpos.le)
    have hh : 1 - t j + t j * q x ≤ 1 - t i + t i * q x := by
      have hle := mul_le_mul_of_nonpos_right (ht hij) (sub_nonpos.mpr (show q x ≤ 1 from hx))
      linarith only [hle]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hi.le) (inv_anti₀ hj hh) _)
  have hTop : (∫⁻ x in B, H x ∂μ) = ⨆ n, ∫⁻ x in B, F n x ∂μ := by
    rw [← lintegral_iSup_ae hF (fun n => hmono.mono (fun _ h => h (Nat.le_succ n)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hq₀, hmono] with x hx hm
    exact (iSup_eq_of_tendsto hm (hlim x hx)).symm
  have hpos : Tendsto (fun n => ∫⁻ x in B, F n x ∂μ) atTop (𝓝 (∫⁻ x in B, H x ∂μ)) := by
    rw [hTop]
    exact tendsto_atTop_iSup fun _ _ hij =>
      lintegral_mono_ae (hmono.mono fun _ hm => hm hij)
  have hneg : Tendsto (fun n => ∫⁻ x in Bᶜ, F n x ∂μ) atTop (𝓝 (∫⁻ x in Bᶜ, H x ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞)) hF
    · intro n
      filter_upwards [ae_restrict_mem hB.compl] with x hx
      have hx' : 1 < q x := lt_of_not_ge hx
      have hle : 1 ≤ 1 - t n + t n * q x := by
        linarith only [mul_le_mul_of_nonneg_left hx'.le (ht₀ n)]
      have hInv := inv_le_one_of_one_le₀ hle
      exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by positivity) hInv)
    · simp
    · exact ae_restrict_of_ae (hq₀.mono hlim)
  have hadd := hpos.add hneg
  simp only [lintegral_add_compl _ hB] at hadd
  exact hadd

/-- Critical extended spatial convolution equals the normalized extended
spectral integral. This includes a potentially infinite critical diagram. -/
theorem critical_diagram_eq_radian_lintegral {d : ℕ} (hd : 0 < d)
    {p : (Fin d → ℤ) → ℝ} (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤) (s : ℕ) :
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * ENNReal.ofReal (p (x - y)))
    let G := fun x => ∑' n, P n x
    let q := fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re
    (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * G (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) 0 =
      ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ *
        ∫⁻ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          ENNReal.ofReal ((q k)⁻¹ ^ s) := by
  intro P G q
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi)
  let a : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let t : ℕ → ℝ := fun n => 1 - ((n : ℝ) + 1)⁻¹
  have ht₀ (n : ℕ) : 0 ≤ t n :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀
      (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)))
  have ht₁ (n : ℕ) : t n < 1 := sub_lt_self _ (by positivity)
  have ht : Monotone t := by
    intro i j hij
    have hh : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact sub_le_sub_left (inv_anti₀ (by positivity) hh) _
  have htl : Tendsto t atTop (𝓝 1) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hh)
    simpa only [t, Function.comp_def, sub_zero] using h
  have htf : Monotone fun n => ENNReal.ofReal (t n) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (ht hij)
  have hts : (⨆ n, ENNReal.ofReal (t n)) = 1 := by
    simpa only [ENNReal.ofReal_one] using
      iSup_eq_of_tendsto htf ((ENNReal.continuous_ofReal.tendsto 1).comp htl)
  have hsp := critical_green_convolution_eq_iSup (fun x => ENNReal.ofReal (p x))
    (fun n => ENNReal.ofReal (t n)) htf hts s 0
  dsimp only at hsp
  simp only [one_pow, one_mul] at hsp
  rw [hsp]
  simp_rw [killed_diagram_ennreal_eq_ofReal hp hp₀ hp₁ (ht₀ _) (ht₁ _)]
  have hKb : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hBc : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKb.measure_lt_top⟩
  have hnorm : Summable fun x => ‖(p x : ℂ)‖ := by simpa only [Complex.norm_real] using hp.norm
  have hc : Continuous q :=
    continuous_const.sub (Complex.continuous_re.comp (continuous_latticeFourierRadians hnorm))
  have hq₀ : ∀ᵐ k ∂volume.restrict B, 0 < q k := by
    filter_upwards [ae_restrict_mem hKb.measurableSet,
      ae_restrict_of_ae (volume.ae_ne (0 : Fin d → ℝ))] with k hk hk₀
    exact lattice_fourier_radian_defect_pos hp hp₀ hp₁ heven hgen
      (fun i => hk i (Set.mem_univ i)) hk₀
  have hr (n : ℕ) (k : Fin d → ℝ) : 0 < 1 - t n + t n * q k :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr (ht₁ n))
      (mul_nonneg (ht₀ n) (lattice_fourier_radian_defect_nonneg hp hp₀ hp₁ k))
  have hval (n : ℕ) :
      ENNReal.ofReal (latticeConvolutionPow
        (fun x : Fin d → ℤ =>
          ∑' m, (t n : ℂ) ^ m * latticeConvolutionPow (fun y => (p y : ℂ)) m x) s 0).re =
      ENNReal.ofReal a *
        ∫⁻ k in B, ENNReal.ofReal ((1 - t n + t n * q k)⁻¹ ^ s) := by
    have h := killed_diagram_eq_radian_integral hp hp₀ hp₁ heven (ht₀ n) (ht₁ n) s
    rw [h, Complex.ofReal_re, ENNReal.ofReal_mul (by positivity : 0 ≤ a)]
    have hcont : Continuous fun k => ((1 - t n + t n * q k)⁻¹) ^ s :=
      (((continuous_const.add (continuous_const.mul hc))).inv₀ (fun k => (hr n k).ne')).pow s
    rw [ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_compact hKb)]
    exact ae_of_all _ fun k => pow_nonneg (inv_nonneg.mpr (hr n k).le) _
  simp_rw [hval]
  have hl := tendsto_killed_resolvent_lintegral (volume.restrict B) hc.measurable hq₀
    s ht ht₀ ht₁ htl
  have hmono : Monotone fun n =>
      ENNReal.ofReal a * ∫⁻ k in B, ENNReal.ofReal ((1 - t n + t n * q k)⁻¹ ^ s) := by
    intro i j hij
    dsimp only
    rw [← hval i, ← hval j, ← killed_diagram_ennreal_eq_ofReal hp hp₀ hp₁ (ht₀ i) (ht₁ i),
      ← killed_diagram_ennreal_eq_ofReal hp hp₀ hp₁ (ht₀ j) (ht₁ j)]
    refine ennreal_convolution_powers_mono
      (f := fun x => ∑' n, ENNReal.ofReal (t i) ^ n * P n x)
      (g := fun x => ∑' n, ENNReal.ofReal (t j) ^ n * P n x)
      (fun x => tsum_le_tsum fun n => ?_) s 0
    exact mul_le_mul_left (pow_le_pow_left' (htf hij) n) _
  exact iSup_eq_of_tendsto hmono (ENNReal.Tendsto.const_mul hl (Or.inr ENNReal.ofReal_ne_top))

private theorem critical_radial_power_integrable_iff {d : ℕ} (hd : 0 < d) {u₀ γ : ℝ}
    (hu₀ : 0 < u₀) :
    IntegrableOn (fun k : Fin d → ℝ =>
      ‖WithLp.toLp 2 k‖ ^ (-(d : ℝ)) * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ (-γ))
      {k | ‖WithLp.toLp 2 k‖ < Real.exp (-u₀)} ↔ 1 < γ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let f (r : ℝ) := r ^ (-(d : ℝ)) * (Real.log r⁻¹) ^ (-γ)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (Real.exp (-u₀))
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hQ : e ⁻¹' B = {k | ‖WithLp.toLp 2 k‖ < Real.exp (-u₀)} := by
    ext k
    simp only [Set.mem_preimage, B, Metric.mem_ball, dist_zero_right, e,
      MeasurableEquiv.toLp_apply, Set.mem_ofPred_eq]
  have htr : IntegrableOn (fun k : Fin d → ℝ => f ‖WithLp.toLp 2 k‖) (e ⁻¹' B) ↔
      IntegrableOn (fun v : EuclideanSpace ℝ (Fin d) => f ‖v‖) B := by
    rw [← integrable_indicator_iff (e.measurable hB), ← integrable_indicator_iff hB,
      ← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb e.measurableEmbedding]
    rfl
  rw [← hQ, htr, integrableOn_fun_norm_addHaar volume, ← log_radial_model_integrable_iff hu₀]
  refine integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioo
  have hr₀ : 0 < r := hr.1
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, f, ← mul_assoc]
  rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr₀, Nat.cast_sub
    (Nat.one_le_of_lt hd), Nat.cast_one, show (d : ℝ) - 1 + -(d : ℝ) = -1 by ring,
    Real.rpow_neg_one]

private theorem critical_radial_power_eq {d s : ℕ} {r α β : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hd : (d : ℝ) = α * s) :
    ((r ^ α * (Real.log r⁻¹) ^ β)⁻¹) ^ s =
      r ^ (-(d : ℝ)) * (Real.log r⁻¹) ^ (-(β * s)) := by
  have hl : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv_iff₀).2 ⟨hr₀, hr₁⟩)
  rw [mul_inv, mul_pow, ← Real.rpow_neg hr₀.le, ← Real.rpow_neg hl.le,
    ← Real.rpow_natCast (r ^ (-α)) s, ← Real.rpow_natCast ((Real.log r⁻¹) ^ (-β)) s,
    ← Real.rpow_mul hr₀.le, ← Real.rpow_mul hl.le, hd, neg_mul, neg_mul]

/-- The critical normalized spectral integral is finite exactly when
the log power exceeds one. The premise is a uniform equivalent on the
punctured neighborhood in radian coordinates. -/
theorem critical_radian_lintegral_ne_top_iff {d : ℕ} (hd : 0 < d)
    {p : (Fin d → ℤ) → ℝ} (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤)
    {s : ℕ} {α β v : ℝ} (hv : 0 < v) (hdim : (d : ℝ) = α * s)
    (h : (fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re) ~[𝓝[≠] 0]
      (fun k => v * ‖WithLp.toLp 2 k‖ ^ α * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ β)) :
    (∫⁻ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
      ENNReal.ofReal ((1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re)⁻¹ ^ s))
      ≠ ⊤ ↔ 1 < β * s := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let q := fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re
  let r (k : Fin d → ℝ) := ‖WithLp.toLp 2 k‖
  let m (k : Fin d → ℝ) := r k ^ α * (Real.log (r k)⁻¹) ^ β
  let f (k : Fin d → ℝ) := (q k)⁻¹ ^ s
  let g (k : Fin d → ℝ) := (r k) ^ (-(d : ℝ)) * (Real.log (r k)⁻¹) ^ (-(β * s))
  let B : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi
  have hb := h.isLittleO.bound (by norm_num : 0 < (1 / 2 : ℝ))
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hb)
  let a := min (min δ Real.pi) (1 / 2)
  have ha : 0 < a := lt_min (lt_min hδ Real.pi_pos) (by norm_num)
  have ha₁ : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let u₀ := -Real.log a
  have hu₀ : 0 < u₀ := neg_pos.mpr (Real.log_neg ha ha₁)
  have hea : Real.exp (-u₀) = a := by simp only [u₀, neg_neg, Real.exp_log ha]
  let K : Set (Fin d → ℝ) := {k | r k < a}
  have hr : Continuous r := (PiLp.continuous_toLp 2 _).norm
  have hK : IsOpen K := isOpen_lt hr continuous_const
  have hK₀ : 0 ∈ K := by simpa [K, r] using ha
  have hcoord (k : Fin d → ℝ) (i : Fin d) : |k i| ≤ r k :=
    PiLp.norm_apply_le (WithLp.toLp 2 k) i
  have hKB : K ⊆ B := by
    intro k hk i _
    have hh : |k i| ≤ Real.pi := (hcoord k i).trans
      ((show r k < a from hk).le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    exact abs_le.mp hh
  have hc : Continuous q := continuous_const.sub (Complex.continuous_re.comp
    (continuous_latticeFourierRadians (by simpa only [Complex.norm_real] using hp.norm)))
  have hq₀ : 0 ≤ q := lattice_fourier_radian_defect_nonneg hp hp₀ hp₁
  have hFm : Measurable f := by dsimp only [f]; fun_prop
  have hGm : Measurable g := by dsimp only [g]; fun_prop
  have hF₀ (k : Fin d → ℝ) : 0 ≤ f k := pow_nonneg (inv_nonneg.mpr (hq₀ k)) _
  have hcomp (k : Fin d → ℝ) (hk : k ∈ K) (hk₀ : k ≠ 0) :
      0 < m k ∧ (v / 2) * m k ≤ q k ∧ q k ≤ (3 * v / 2) * m k := by
    have hr₀ : 0 < r k := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hk₀)
    have hr₁ : r k < 1 := (show r k < a from hk).trans ha₁
    have hl : 0 < Real.log (r k)⁻¹ := Real.log_pos ((one_lt_inv_iff₀).2 ⟨hr₀, hr₁⟩)
    have hm : 0 < m k := mul_pos (Real.rpow_pos_of_pos hr₀ _) (Real.rpow_pos_of_pos hl _)
    have hnorm : ‖k‖ ≤ r k := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => by simpa only [Real.norm_eq_abs] using hcoord k i
    have hh := hlocal k (show k ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball, dist_zero_right]
      exact hnorm.trans_lt ((show r k < a from hk).trans_le
        ((min_le_left _ _).trans (min_le_left _ _)))) (by simpa using hk₀)
    change ‖q k - v * (r k ^ α) * (Real.log (r k)⁻¹) ^ β‖ ≤
      1 / 2 * ‖v * (r k ^ α) * (Real.log (r k)⁻¹) ^ β‖ at hh
    simp only [mul_assoc] at hh
    change ‖q k - v * m k‖ ≤ 1 / 2 * ‖v * m k‖ at hh
    rw [Real.norm_of_nonneg (mul_nonneg hv.le hm.le), Real.norm_eq_abs, abs_le] at hh
    exact ⟨hm, by linarith only [hh.1], by linarith only [hh.2]⟩
  have hrad : IntegrableOn g K ↔ 1 < β * s := by
    simpa only [hea] using critical_radial_power_integrable_iff hd (γ := β * (s : ℝ)) hu₀
  have hnear : IntegrableOn f K ↔ IntegrableOn g K := by
    have hAE : ∀ᵐ k ∂volume.restrict K, k ∈ K ∧ k ≠ 0 :=
      (ae_restrict_mem hK.measurableSet).and (ae_restrict_of_ae (volume.ae_ne 0))
    constructor
    · intro hi
      have hC : 0 < (3 * v / 2) ^ s := by positivity
      apply Integrable.mono' (hi.const_mul ((3 * v / 2) ^ s)) hGm.aestronglyMeasurable
      filter_upwards [hAE] with k ⟨hk, hk₀⟩
      obtain ⟨hm, hlo, hhi⟩ := hcomp k hk hk₀
      have hqpos := (mul_pos (by positivity : 0 < v / 2) hm).trans_le hlo
      have hh := pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (by positivity) hm.le))
        (inv_anti₀ hqpos hhi) s
      have hk₁ : r k < 1 := (show r k < a from hk).trans ha₁
      have hkpos : 0 < r k := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hk₀)
      have hgk : g k = (m k)⁻¹ ^ s := (critical_radial_power_eq (β := β) hkpos hk₁ hdim).symm
      rw [hgk, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hm.le) _)]
      rw [mul_inv, mul_pow, inv_pow] at hh
      change (m k)⁻¹ ^ s ≤ (3 * v / 2) ^ s * (q k)⁻¹ ^ s
      rw [mul_comm]
      apply (div_le_iff₀ hC).mp
      rw [div_eq_mul_inv, mul_comm]
      exact hh
    · intro hi
      apply Integrable.mono' (hi.const_mul ((v / 2)⁻¹ ^ s)) hFm.aestronglyMeasurable
      filter_upwards [hAE] with k ⟨hk, hk₀⟩
      have ⟨hm, hlo, _⟩ := hcomp k hk hk₀
      have hk₁ : r k < 1 := (show r k < a from hk).trans ha₁
      have hkpos : 0 < r k := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hk₀)
      have hh := pow_le_pow_left₀ (inv_nonneg.mpr (hq₀ k))
        (inv_anti₀ (mul_pos (by positivity : 0 < v / 2) hm) hlo) s
      rw [mul_inv, mul_pow] at hh
      have hgk : g k = (m k)⁻¹ ^ s := (critical_radial_power_eq (β := β) hkpos hk₁ hdim).symm
      rw [Real.norm_of_nonneg (hF₀ k), hgk]
      exact hh
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hfar : IntegrableOn f (B \ K) := by
    have hBK : IsCompact (B \ K) := hB.diff hK
    have hFc : ContinuousOn f (B \ K) := by
      apply (hc.continuousOn.inv₀ ?_).pow
      intro k hk
      have h0 : k ≠ 0 := fun h => hk.2 (h.symm ▸ hK₀)
      exact (lattice_fourier_radian_defect_pos hp hp₀ hp₁ heven hgen
        (fun i => hk.1 i (Set.mem_univ i)) h0).ne'
    exact hFc.integrableOn_compact hBK
  change (∫⁻ k in B, ENNReal.ofReal (f k)) ≠ ⊤ ↔ _
  rw [lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable (ae_of_all _ hF₀)]
  change IntegrableOn f B ↔ _
  rw [← hrad, ← hnear]
  exact ⟨fun h => h.mono_set hKB, fun h => (Set.union_sdiff_cancel hKB) ▸ h.union hfar⟩

/-- At critical dimension, the extended spatial diagram is finite if and
only if (βs > 1). A symmetric generating walk may have a negative Fourier
symbol on part of the box, including walks with no holding. -/
theorem critical_diagram_ne_top_iff_log_power {d : ℕ} (hd : 0 < d)
    {p : (Fin d → ℤ) → ℝ} (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤)
    {s : ℕ} {α β v : ℝ} (hv : 0 < v) (hdim : (d : ℝ) = α * s)
    (h : (fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re) ~[𝓝[≠] 0]
      (fun k => v * ‖WithLp.toLp 2 k‖ ^ α * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ β)) :
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * ENNReal.ofReal (p (x - y)))
    let G := fun x => ∑' n, P n x
    (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ h x => ∑' y, h y * G (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) 0 ≠ ⊤ ↔ 1 < β * s := by
  intro P G
  rw [critical_diagram_eq_radian_lintegral hd hp hp₀ hp₁ heven hgen]
  have ha : (ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hh := critical_radian_lintegral_ne_top_iff hd hp hp₀ hp₁ heven hgen hv hdim h
  exact ⟨fun ht => hh.mp (ENNReal.lt_top_of_mul_ne_top_right ht ha).ne,
    fun ht => (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hh.mpr ht).lt_top).ne⟩

/-- Away from the limiting cutoff, the radial profile converges after
rescaling the logarithmic radius by the logarithmic killing parameter. -/
theorem log_killing_scaled_profile_tendsto {α β v z : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hz : 0 < z) (hz' : z ≠ α⁻¹) {s : ℕ} (hs : 0 < s) :
    Tendsto (fun E : ℝ => (1 + Real.exp (-E) *
      (v⁻¹ * Real.exp (α * (E * z)) * (E * z) ^ (-β)))⁻¹ ^ s) atTop
      (𝓝 (if z < α⁻¹ then 1 else 0)) := by
  let Z : ℝ → ℝ := fun E => Real.exp (-E) * (v⁻¹ * Real.exp (α * (E * z)) * (E * z) ^ (-β))
  have hZ₀ : ∀ᶠ E in atTop, 0 ≤ Z E :=
    (eventually_gt_atTop (0 : ℝ)).mono fun E hE => by dsimp [Z]; positivity
  have hlim : Tendsto (fun E : ℝ => E * z) atTop atTop := tendsto_id.atTop_mul_const hz
  change Tendsto (fun E => (1 + Z E)⁻¹ ^ s) atTop (𝓝 (if z < α⁻¹ then 1 else 0))
  by_cases h : z < α⁻¹
  · rw [ite_eq_left h]
    have hA : α * z < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hα).mp (by simpa only [one_div] using h)
    let ε := (1 - α * z) / (2 * z)
    have hε : 0 < ε := div_pos (sub_pos.mpr hA) (by positivity)
    have heq : ε * z = (1 - α * z) / 2 := by dsimp [ε]; field_simp
    have hc : 0 < 1 - (α + ε) * z := by linarith only [heq, hA]
    have hexp : Tendsto (fun E : ℝ => Real.exp (-(1 - (α + ε) * z) * E)) atTop (𝓝 0) := by
      have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa only [Function.comp_def, id_eq, neg_mul] using hh
    have hbound : ∀ᶠ E in atTop, Z E ≤ Real.exp (-(1 - (α + ε) * z) * E) := by
      filter_upwards [hlim.eventually (log_killing_exponential_envelopes α β hv hε)] with E he
      calc
        Z E ≤ Real.exp (-E) * Real.exp ((α + ε) * (E * z)) :=
          mul_le_mul_of_nonneg_left he.2 (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hh := squeeze_zero' hZ₀ hbound hexp
    have hsum : Tendsto (fun E => 1 + Z E) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hh
    simpa only [inv_one, one_pow] using (hsum.inv₀ one_ne_zero).pow s
  · rw [ite_eq_right h]
    have hzgt : α⁻¹ < z := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz')
    have hA : 1 < α * z := by
      rw [mul_comm]
      exact (div_lt_iff₀ hα).mp (by simpa only [one_div] using hzgt)
    let ε := (α * z - 1) / (2 * z)
    have hε : 0 < ε := div_pos (sub_pos.mpr hA) (by positivity)
    have heq : ε * z = (α * z - 1) / 2 := by dsimp [ε]; field_simp
    have hc : 0 < (α - ε) * z - 1 := by linarith only [heq, hA]
    have hexp : Tendsto (fun E : ℝ => Real.exp (((α - ε) * z - 1) * E)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
    have hbound : ∀ᶠ E in atTop, Real.exp (((α - ε) * z - 1) * E) ≤ Z E := by
      filter_upwards [hlim.eventually (log_killing_exponential_envelopes α β hv hε)] with E he
      calc
        _ = Real.exp (-E) * Real.exp ((α - ε) * (E * z)) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ Z E := mul_le_mul_of_nonneg_left he.1 (Real.exp_nonneg _)
    have hh := tendsto_atTop_mono' atTop hbound hexp
    have hsum := tendsto_atTop_add_const_left atTop (1 : ℝ) hh
    have h0 := (tendsto_inv_atTop_zero.comp hsum).pow s
    simpa only [Function.comp_def, zero_pow hs.ne'] using h0

private theorem log_killing_scaled_profile_tail_bound {α β v : ℝ} (hα : 0 < α) (hv : 0 < v)
    (s : ℕ) :
    ∀ᶠ E : ℝ in atTop, ∀ z ≥ 4 / α,
      (1 + Real.exp (-E) * (v⁻¹ * Real.exp (α * (E * z)) * (E * z) ^ (-β)))⁻¹ ^ s ≤
        Real.exp (-(s : ℝ) * (α / 4) * z) := by
  have hε : 0 < α / 2 := by positivity
  obtain ⟨U, hU⟩ := eventually_atTop.mp (log_killing_exponential_envelopes α β hv hε)
  have hL : 0 < 4 / α := by positivity
  filter_upwards [eventually_ge_atTop (max 1 (U / (4 / α)))] with E hE z hz
  have hE₁ : 1 ≤ E := (le_max_left _ _).trans hE
  have hE₀ : 0 ≤ E := zero_le_one.trans hE₁
  have hU' : U ≤ E * z := ((div_le_iff₀ hL).mp ((le_max_right _ _).trans hE)).trans
    (mul_le_mul_of_nonneg_left hz hE₀)
  have hZ : Real.exp (α / 4 * (E * z)) ≤
      Real.exp (-E) * (v⁻¹ * Real.exp (α * (E * z)) * (E * z) ^ (-β)) := by
    have hLz := (div_le_iff₀ hα).mp hz
    have hh := mul_le_mul_of_nonneg_right hLz hE₀
    calc
      _ ≤ Real.exp (-E) * Real.exp ((α - α / 2) * (E * z)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith only [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hU _ hU').1 (Real.exp_nonneg _)
  let Z := Real.exp (-E) * (v⁻¹ * Real.exp (α * (E * z)) * (E * z) ^ (-β))
  have hZ₀ : 0 < Z := (Real.exp_pos _).trans_le hZ
  calc
    _ ≤ Z⁻¹ ^ s := (power_resolvent_cutoff_bounds hZ₀.le s).2.2.2 hZ₀
    _ ≤ (Real.exp (α / 4 * (E * z)))⁻¹ ^ s :=
      pow_le_pow_left₀ (inv_nonneg.mpr hZ₀.le) (inv_anti₀ (Real.exp_pos _) hZ) _
    _ = Real.exp (-(s : ℝ) * (α / 4) * (E * z)) := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_right hE₁ (hL.le.trans hz)
      rw [one_mul] at hl
      have hh := mul_le_mul_of_nonpos_left hl
        (neg_nonpos.mpr (show 0 ≤ (s : ℝ) * (α / 4) by positivity))
      simpa only [neg_mul] using hh

private theorem log_profile_integral_scale {u₀ γ E : ℝ} (hu₀ : 0 < u₀) (hE : 0 < E)
    (w : ℝ → ℝ) :
    (∫ u in Set.Ioi u₀, u ^ (-γ) * w u) =
      E ^ (1 - γ) * ∫ z in Set.Ioi 0,
        (Set.Ioi (u₀ / E)).indicator (fun z => z ^ (-γ) * w (E * z)) z := by
  let J := (Set.Ioi (u₀ / E)).indicator (fun z => z ^ (-γ) * w (E * z))
  change _ = E ^ (1 - γ) * ∫ z in Set.Ioi 0, J z
  have hz₀ : 0 ≤ u₀ / E := div_nonneg hu₀.le hE.le
  have hQ : (∫ z in Set.Ioi 0, J z) =
      ∫ z in Set.Ioi (u₀ / E), z ^ (-γ) * w (E * z) := by
    dsimp only [J]
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hz₀)]
  rw [hQ]
  calc
    _ = E * ∫ z in Set.Ioi (u₀ / E), (E * z) ^ (-γ) * w (E * z) := by
      simpa only [smul_eq_mul, mul_div_cancel₀ _ hE.ne'] using
        (integral_comp_mul_left_Ioi' (fun u => u ^ (-γ) * w u) (u₀ / E) hE).symm
    _ = E * ∫ z in Set.Ioi (u₀ / E), E ^ (-γ) * (z ^ (-γ) * w (E * z)) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      dsimp only
      rw [Real.mul_rpow hE.le (hz₀.trans hz.le), mul_assoc]
    _ = _ := by
      rw [integral_const_mul, ← mul_assoc, show E * E ^ (-γ) = E ^ (1 - γ) by
        nth_rw 1 [← Real.rpow_one E]
        rw [← Real.rpow_add hE, sub_eq_add_neg]]

/-- Below the logarithmic boundary, the soft radial killing cutoff has
the same leading constant as the sharp cutoff. -/
theorem log_killed_power_integral_equivalent {α β v u₀ γ : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hu₀ : 0 < u₀) (hγ : γ < 1) {s : ℕ} (hs : 0 < s) :
    (fun E : ℝ => ∫ u in Set.Ioi u₀, u ^ (-γ) *
      (1 + Real.exp (-E) * (v⁻¹ * Real.exp (α * u) * u ^ (-β)))⁻¹ ^ s) ~[atTop]
      (fun E => α ^ (γ - 1) / (1 - γ) * E ^ (1 - γ)) := by
  let L := 4 / α
  let c := (s : ℝ) * (α / 4)
  let A := α ^ (γ - 1) / (1 - γ)
  let w (E u : ℝ) := (1 + Real.exp (-E) * (v⁻¹ * Real.exp (α * u) * u ^ (-β)))⁻¹ ^ s
  let J (E : ℝ) := (Set.Ioi (u₀ / E)).indicator (fun z => z ^ (-γ) * w E (E * z))
  let H := (Set.Iio α⁻¹).indicator (fun z : ℝ => z ^ (-γ))
  let B (z : ℝ) := (Set.Iio L).indicator (fun z : ℝ => z ^ (-γ)) z +
    z ^ (-γ) * Real.exp (-c * z)
  have hL : 0 < L := by positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hbound : IntegrableOn B (Set.Ioi 0) := by
    apply Integrable.add
    · change IntegrableOn _ (Set.Ioi (0 : ℝ))
      rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
        Set.inter_comm, Set.Ioi_inter_Iio]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff hL).2 (by linarith)
    · have h := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < -γ) one_pos hc
      change IntegrableOn _ (Set.Ioi (0 : ℝ))
      simpa only [Real.rpow_one] using h
  have hmeas (E : ℝ) : Measurable (J E) := by
    apply Measurable.indicator _ measurableSet_Ioi
    dsimp [w]
    fun_prop
  have hdom : ∀ᶠ E : ℝ in atTop, ∀ᵐ z ∂volume.restrict (Set.Ioi 0), ‖J E z‖ ≤ B z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      log_killing_scaled_profile_tail_bound (β := β) hα hv s] with E hE htail
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
    have hz₀ : 0 < z := hz
    have hweight : 0 ≤ z ^ (-γ) := Real.rpow_nonneg hz₀.le _
    have hw₀ := power_resolvent_cutoff_bounds (z := Real.exp (-E) *
      (v⁻¹ * Real.exp (α * (E * z)) * (E * z) ^ (-β))) (by positivity) s
    have hw : 0 ≤ w E (E * z) ∧ w E (E * z) ≤ 1 := ⟨hw₀.1, hw₀.2.1⟩
    have hBz : 0 ≤ B z := by
      unfold B
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hweight) z)
        (mul_nonneg hweight (Real.exp_nonneg _))
    by_cases hmem : z ∈ Set.Ioi (u₀ / E)
    · rw [show J E z = _ from Set.indicator_of_mem hmem _,
        Real.norm_of_nonneg (mul_nonneg hweight hw.1)]
      by_cases hzL : z ∈ Set.Iio L
      · dsimp only [B]
        rw [Set.indicator_of_mem hzL]
        have hle : z ^ (-γ) * w E (E * z) ≤ z ^ (-γ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hw.2 hweight
        exact hle.trans
          (le_add_of_nonneg_right (mul_nonneg hweight (Real.exp_nonneg _)))
      · dsimp only [B]
        rw [Set.indicator_of_notMem hzL, zero_add]
        simpa only [c, neg_mul] using mul_le_mul_of_nonneg_left
          (htail z (le_of_not_gt hzL)) hweight
    · simpa only [J, Set.indicator_of_notMem hmem, norm_zero] using hBz
  have hconv : ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun E => J E z) atTop (𝓝 (H z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))),
      ae_restrict_of_ae (volume.ae_ne α⁻¹)] with z hz hz'
    have hz₀ : 0 < z := hz
    have h := log_killing_scaled_profile_tendsto (β := β) hα hv hz₀ hz' hs
    have hH : H z = z ^ (-γ) * (if z < α⁻¹ then (1 : ℝ) else 0) := by
      by_cases hzα : z < α⁻¹ <;> simp [H, hzα]
    rw [hH]
    apply (h.const_mul (z ^ (-γ))).congr'
    have hh : Tendsto (fun E : ℝ => E * z) atTop atTop := tendsto_id.atTop_mul_const hz₀
    filter_upwards [eventually_gt_atTop (0 : ℝ), hh.eventually_gt_atTop u₀] with E hE he
    have hm : z ∈ Set.Ioi (u₀ / E) := (div_lt_iff₀ hE).mpr (by simpa only [mul_comm] using he)
    simp [J, hm, w]
  have hI : (∫ z in Set.Ioi 0, H z) = A := by
    dsimp only [H]
    rw [setIntegral_indicator measurableSet_Iio]
    rw [Set.Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (inv_nonneg.mpr hα.le),
      integral_rpow (Or.inl (by linarith)),
      show -γ + 1 = 1 - γ by ring, Real.zero_rpow (by linarith : (1 - γ : ℝ) ≠ 0), sub_zero,
      Real.inv_rpow hα.le, ← Real.rpow_neg hα.le]
    dsimp [A]
    congr 2
    ring
  have hlim : Tendsto (fun E => ∫ z in Set.Ioi 0, J E z) atTop (𝓝 A) := by
    rw [← hI]
    exact tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun E => (hmeas E).aestronglyMeasurable) hdom hbound hconv
  rw [isEquivalent_iff_tendsto_one]
  · have hh := hlim.div (tendsto_const_nhds (x := A)) hA.ne'
    rw [div_self hA.ne'] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    change _ = (∫ u in Set.Ioi u₀, u ^ (-γ) * w E u) / (A * E ^ (1 - γ))
    rw [log_profile_integral_scale hu₀ hE (w E)]
    change (∫ z in Set.Ioi 0, J E z) / A =
      E ^ (1 - γ) * (∫ z in Set.Ioi 0, J E z) / (A * E ^ (1 - γ))
    field_simp [(Real.rpow_pos_of_pos hE (1 - γ)).ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    exact (mul_pos hA (Real.rpow_pos_of_pos hE _)).ne'

private theorem log_inverse_radius_envelope_integrable {u₀ γ : ℝ}
    (hu₀ : 0 < u₀) (hγ : 1 < γ) :
    IntegrableOn (fun z : ℝ => z ^ (-γ) * Real.exp (-(u₀ / 2) / z)) (Set.Ioi 0) := by
  let f (z : ℝ) := z ^ (γ - 2) * Real.exp (-(u₀ / 2) * z)
  have hf : IntegrableOn f (Set.Ioi 0) := by
    simpa only [f, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < γ - 2) one_pos
        (show 0 < u₀ / 2 by positivity)
  apply ((integrableOn_Ioi_comp_rpow_iff' f (by norm_num : (-1 : ℝ) ≠ 0)).2 hf).congr_fun
    _ measurableSet_Ioi
  intro z hz
  have hz₀ : 0 < z := hz
  change z ^ ((-1 : ℝ) - 1) * _ = _
  dsimp only [f]
  rw [Real.rpow_neg_one, Real.inv_rpow hz₀.le, ← Real.rpow_neg hz₀.le,
    ← mul_assoc, ← Real.rpow_add hz₀, show (-1 : ℝ) - 1 + -(γ - 2) = -γ by ring,
    div_eq_mul_inv]
  rfl

/-- Above the logarithmic boundary, the radial killing deficit has the
sharp-cutoff tail equivalent, with its exact leading constant. -/
theorem log_killed_deficit_integral_equivalent {α β v γ : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hγ : 1 < γ) {s : ℕ} (hs : 0 < s) :
    ∃ U > (0 : ℝ), ∀ u₀ ≥ U,
      (fun E : ℝ => ∫ u in Set.Ioi u₀, u ^ (-γ) *
        (1 - (1 + Real.exp (-E) * (v⁻¹ * Real.exp (α * u) * u ^ (-β)))⁻¹ ^ s)) ~[atTop]
        (fun E => α ^ (γ - 1) / (γ - 1) * E ^ (1 - γ)) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (log_killing_exponential_envelopes α β hv hα)
  refine ⟨max 1 U, zero_lt_one.trans_le (le_max_left _ _), fun u₀ hu₀ => ?_⟩
  have hu₀pos : 0 < u₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hu₀)
  let L := 1 / (4 * α)
  let A := α ^ (γ - 1) / (γ - 1)
  let w (E u : ℝ) := (1 + Real.exp (-E) * (v⁻¹ * Real.exp (α * u) * u ^ (-β)))⁻¹ ^ s
  let J (E : ℝ) := (Set.Ioi (u₀ / E)).indicator (fun z => z ^ (-γ) * (1 - w E (E * z)))
  let H := (Set.Ioi α⁻¹).indicator (fun z : ℝ => z ^ (-γ))
  let B (z : ℝ) := (s : ℝ) * (z ^ (-γ) * Real.exp (-(u₀ / 2) / z)) +
    (Set.Ioi L).indicator (fun z : ℝ => z ^ (-γ)) z
  have hL : 0 < L := by positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hbound : IntegrableOn B (Set.Ioi 0) := by
    apply Integrable.add ((log_inverse_radius_envelope_integrable hu₀pos hγ).const_mul _)
    change IntegrableOn _ (Set.Ioi (0 : ℝ))
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hL.le)]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) hL
  have hmeas (E : ℝ) : Measurable (J E) := by
    apply Measurable.indicator _ measurableSet_Ioi
    dsimp [w]
    fun_prop
  have hdom : ∀ᶠ E : ℝ in atTop, ∀ᵐ z ∂volume.restrict (Set.Ioi 0), ‖J E z‖ ≤ B z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
    have hz₀ : 0 < z := hz
    have hweight : 0 ≤ z ^ (-γ) := Real.rpow_nonneg hz₀.le _
    let Z := Real.exp (-E) * (v⁻¹ * Real.exp (α * (E * z)) * (E * z) ^ (-β))
    have hw := power_resolvent_cutoff_bounds (z := Z) (by dsimp [Z]; positivity) s
    have hBz : 0 ≤ B z := by
      exact add_nonneg (by positivity)
        (Set.indicator_nonneg (fun _ _ => hweight) z)
    by_cases hmem : z ∈ Set.Ioi (u₀ / E)
    · have hw₀ : 0 ≤ 1 - w E (E * z) := sub_nonneg.mpr hw.2.1
      rw [show J E z = _ from Set.indicator_of_mem hmem _, Real.norm_of_nonneg
        (mul_nonneg hweight hw₀)]
      by_cases hzL : z ∈ Set.Ioi L
      · dsimp only [B]
        rw [Set.indicator_of_mem hzL]
        have hle : 1 - w E (E * z) ≤ 1 := sub_le_self _ hw.1
        have hle' : z ^ (-γ) * (1 - w E (E * z)) ≤ z ^ (-γ) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hweight
        exact hle'.trans
          (le_add_of_nonneg_left (by positivity))
      · have hzu : u₀ ≤ E * z := by
          have hh := (div_lt_iff₀ hE).mp (show u₀ / E < z from hmem)
          simpa only [mul_comm] using hh.le
        have hu := ((le_max_right _ _).trans hu₀).trans hzu
        have hexp : Z ≤ Real.exp (-(u₀ / 2) / z) := by
          have hLz := (le_div_iff₀ (by positivity : 0 < 4 * α)).mp (le_of_not_gt hzL)
          have hEE := mul_le_mul_of_nonneg_right hLz hE.le
          have hEz := (div_le_iff₀ hz₀).mpr (show u₀ / 2 ≤ (E / 2) * z by linarith)
          calc
            Z ≤ Real.exp (-E) * Real.exp ((α + α) * (E * z)) :=
              mul_le_mul_of_nonneg_left (hU _ hu).2 (Real.exp_nonneg _)
            _ ≤ Real.exp (-(E / 2)) := by
              rw [← Real.exp_add, Real.exp_le_exp]
              nlinarith only [hEE]
            _ ≤ _ := Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hEz)
        calc
          _ ≤ z ^ (-γ) * ((s : ℝ) * Z) := mul_le_mul_of_nonneg_left hw.2.2.1 hweight
          _ ≤ z ^ (-γ) * ((s : ℝ) * Real.exp (-(u₀ / 2) / z)) := by
            gcongr
          _ ≤ B z := by
            dsimp only [B]
            rw [Set.indicator_of_notMem hzL, add_zero]
            exact (mul_left_comm _ _ _).le
    · simpa only [J, Set.indicator_of_notMem hmem, norm_zero] using hBz
  have hconv : ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun E => J E z) atTop (𝓝 (H z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))),
      ae_restrict_of_ae (volume.ae_ne α⁻¹)] with z hz hz'
    have hz₀ : 0 < z := hz
    have h := log_killing_scaled_profile_tendsto (β := β) hα hv hz₀ hz' hs
    have hH : H z = z ^ (-γ) * (1 - if z < α⁻¹ then (1 : ℝ) else 0) := by
      by_cases hzα : z < α⁻¹
      · have hn : ¬α⁻¹ < z := not_lt_of_ge hzα.le
        simp [H, hzα, hn]
      · have hp : α⁻¹ < z := lt_of_le_of_ne (le_of_not_gt hzα) (Ne.symm hz')
        simp [H, hzα, hp]
    rw [hH]
    apply (((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (z ^ (-γ))).congr'
    have hh : Tendsto (fun E : ℝ => E * z) atTop atTop := tendsto_id.atTop_mul_const hz₀
    filter_upwards [eventually_gt_atTop (0 : ℝ), hh.eventually_gt_atTop u₀] with E hE he
    have hm : z ∈ Set.Ioi (u₀ / E) := (div_lt_iff₀ hE).mpr (by simpa only [mul_comm] using he)
    simp [J, hm, w]
  have hI : (∫ z in Set.Ioi 0, H z) = A := by
    dsimp only [H]
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (inv_nonneg.mpr hα.le))]
    simpa only [one_div, Real.one_rpow, mul_one, A] using log_cutoff_tail_eq hα zero_lt_one hγ
  have hlim : Tendsto (fun E => ∫ z in Set.Ioi 0, J E z) atTop (𝓝 A) := by
    rw [← hI]
    exact tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun E => (hmeas E).aestronglyMeasurable) hdom hbound hconv
  rw [isEquivalent_iff_tendsto_one]
  · have hh := hlim.div (tendsto_const_nhds (x := A)) hA.ne'
    rw [div_self hA.ne'] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    change _ = (∫ u in Set.Ioi u₀, u ^ (-γ) * (1 - w E u)) / (A * E ^ (1 - γ))
    rw [log_profile_integral_scale hu₀pos hE (fun u => 1 - w E u)]
    change (∫ z in Set.Ioi 0, J E z) / A =
      E ^ (1 - γ) * (∫ z in Set.Ioi 0, J E z) / (A * E ^ (1 - γ))
    field_simp [(Real.rpow_pos_of_pos hE (1 - γ)).ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
    exact (mul_pos hA (Real.rpow_pos_of_pos hE _)).ne'

private theorem log_killing_log_scaled_profile_tendsto {α β v z : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hz : 0 < z) (hz' : z ≠ 1) {s : ℕ} (hs : 0 < s) :
    Tendsto (fun E : ℝ => (1 + Real.exp (-E) *
      (v⁻¹ * Real.exp (α * E ^ z) * (E ^ z) ^ (-β)))⁻¹ ^ s) atTop
      (𝓝 (if z < 1 then 1 else 0)) := by
  let Z (E : ℝ) := Real.exp (-E) * (v⁻¹ * Real.exp (α * E ^ z) * (E ^ z) ^ (-β))
  have hZ₀ : ∀ᶠ E in atTop, 0 ≤ Z E := (eventually_gt_atTop (0 : ℝ)).mono
    fun E hE => by dsimp [Z]; positivity
  have hpow (E : ℝ) (hE : 0 < E) : E * E ^ (z - 1) = E ^ z := by
    rw [Real.rpow_sub hE, Real.rpow_one, mul_div_cancel₀ _ hE.ne']
  change Tendsto (fun E => (1 + Z E)⁻¹ ^ s) atTop (𝓝 (if z < 1 then 1 else 0))
  by_cases h : z < 1
  · rw [ite_eq_left h]
    have hl : Tendsto (fun E : ℝ => E ^ (z - 1)) atTop (𝓝 0) := by
      rw [show z - 1 = -(1 - z) by ring]
      exact tendsto_rpow_neg_atTop (sub_pos.mpr h)
    have H : Tendsto (fun E : ℝ => E ^ z) atTop atTop := tendsto_rpow_atTop hz
    have hbound : ∀ᶠ E in atTop, Z E ≤ Real.exp (-(E / 2)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        H.eventually (log_killing_exponential_envelopes α β hv hα),
        hl.eventually_lt_const (show 0 < 1 / (4 * α) by positivity)] with E hE he hle
      have hrel : (α + α) * E ^ z ≤ E / 2 := by
        have hh := mul_le_mul_of_nonneg_right
          ((lt_div_iff₀ (show 0 < 4 * α by positivity)).mp hle).le hE.le
        rw [← hpow E hE]
        nlinarith only [hh]
      calc
        _ ≤ Real.exp (-E) * Real.exp ((α + α) * E ^ z) :=
          mul_le_mul_of_nonneg_left he.2 (Real.exp_nonneg _)
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith only [hrel]
    have hexp : Tendsto (fun E : ℝ => Real.exp (-(E / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
    have h0 := squeeze_zero' hZ₀ hbound hexp
    have hsum : Tendsto (fun E => 1 + Z E) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    simpa only [inv_one, one_pow] using (hsum.inv₀ one_ne_zero).pow s
  · rw [ite_eq_right h]
    have hgt : 1 < z := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz')
    have hl := tendsto_rpow_atTop (sub_pos.mpr hgt)
    have hbound : ∀ᶠ E in atTop, (1 + Z E)⁻¹ ^ s ≤
        Real.exp (-(s : ℝ) * (α / 4) * E ^ (z - 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hl.eventually_ge_atTop (4 / α),
        log_killing_scaled_profile_tail_bound (β := β) hα hv s] with E hE he htail
      simpa only [hpow E hE] using htail _ he
    have h_exp : Tendsto (fun E : ℝ => Real.exp (-(s : ℝ) * (α / 4) * E ^ (z - 1)))
        atTop (𝓝 0) := by
      have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hl.const_mul_atTop (show 0 < (s : ℝ) * (α / 4) by positivity))
      simpa only [Function.comp_def, neg_mul] using h0
    exact squeeze_zero' (hZ₀.mono fun E hE => pow_nonneg (inv_nonneg.mpr (by positivity)) _)
      hbound h_exp

/-- At the logarithmic boundary, the soft radial killing cutoff grows
as the logarithm of the logarithmic killing scale. -/
theorem log_killed_inverse_integral_equivalent {α β v u₀ : ℝ} (hα : 0 < α) (hv : 0 < v)
    (hu₀ : 1 ≤ u₀) {s : ℕ} (hs : 0 < s) :
    (fun E : ℝ => ∫ u in Set.Ioi u₀, u⁻¹ *
      (1 + Real.exp (-E) * (v⁻¹ * Real.exp (α * u) * u ^ (-β)))⁻¹ ^ s) ~[atTop]
      Real.log := by
  let c := (s : ℝ) * (α / 4)
  let w (E u : ℝ) := (1 + Real.exp (-E) * (v⁻¹ * Real.exp (α * u) * u ^ (-β)))⁻¹ ^ s
  let J (E : ℝ) := (Set.Ioi (Real.log u₀ / Real.log E)).indicator (fun z => w E (E ^ z))
  let H := (Set.Iio 1).indicator (fun _ : ℝ => (1 : ℝ))
  let B (z : ℝ) := (Set.Iio 2).indicator (fun _ : ℝ => (1 : ℝ)) z +
    Real.exp (-c * (z - 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hu : 0 < u₀ := zero_lt_one.trans_le hu₀
  have hbound : IntegrableOn B (Set.Ioi 0) := by
    apply Integrable.add
    · change IntegrableOn _ (Set.Ioi (0 : ℝ))
      rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
        Set.inter_comm, Set.Ioi_inter_Iio]
      exact integrableOn_const (measure_Ioo_lt_top.ne)
    · have he := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < (0 : ℝ))
        one_pos hc
      have h : IntegrableOn (fun z : ℝ => Real.exp c *
          (z ^ (0 : ℝ) * Real.exp (-c * z ^ (1 : ℝ)))) (Set.Ioi 0) :=
        he.const_mul (Real.exp c)
      change IntegrableOn _ (Set.Ioi (0 : ℝ))
      refine h.congr_fun (fun z _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_zero, Real.rpow_one, one_mul, ← Real.exp_add]
      congr 1
      ring
  have hmeas (E : ℝ) : Measurable (J E) := by
    apply Measurable.indicator _ measurableSet_Ioi
    dsimp [w]
    fun_prop
  have hdom : ∀ᶠ E : ℝ in atTop, ∀ᵐ z ∂volume.restrict (Set.Ioi 0), ‖J E z‖ ≤ B z := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (4 / α),
      log_killing_scaled_profile_tail_bound (β := β) hα hv s] with E hE hEα htail
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
    have hE₀ : 0 < E := (Real.exp_pos _).trans_le hE
    have hE₁ : 1 ≤ E := (Real.one_le_exp_iff.mpr zero_le_one).trans hE
    have hw := power_resolvent_cutoff_bounds (z := Real.exp (-E) *
      (v⁻¹ * Real.exp (α * E ^ z) * (E ^ z) ^ (-β))) (by positivity) s
    have hBz : 0 ≤ B z := add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
      (Real.exp_nonneg _)
    by_cases hm : z ∈ Set.Ioi (Real.log u₀ / Real.log E)
    · rw [show J E z = _ from Set.indicator_of_mem hm _, Real.norm_of_nonneg hw.1]
      by_cases hz₂ : z ∈ Set.Iio (2 : ℝ)
      · dsimp only [B]
        rw [Set.indicator_of_mem hz₂]
        exact hw.2.1.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · dsimp only [B]
        rw [Set.indicator_of_notMem hz₂, zero_add]
        have hz₂' : 2 ≤ z := le_of_not_gt hz₂
        have hez : E ≤ E ^ (z - 1) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hE₁ (show 1 ≤ z - 1 by linarith)
        have hpow : E * E ^ (z - 1) = E ^ z := by
          rw [Real.rpow_sub hE₀, Real.rpow_one, mul_div_cancel₀ _ hE₀.ne']
        have he : z - 1 ≤ E ^ (z - 1) := by
          calc
            _ ≤ Real.exp (z - 1) :=
              (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
            _ = (Real.exp 1) ^ (z - 1) := by rw [Real.exp_one_rpow]
            _ ≤ _ := Real.rpow_le_rpow (Real.exp_nonneg _) hE (by linarith)
        calc
          _ ≤ Real.exp (-c * E ^ (z - 1)) := by
            simpa only [w, hpow, c, neg_mul] using htail _ (hEα.trans hez)
          _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hc.le))
    · simpa only [J, Set.indicator_of_notMem hm, norm_zero] using hBz
  have hconv : ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun E => J E z) atTop (𝓝 (H z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ))),
      ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with z hz hz'
    have hz₀ : 0 < z := hz
    have h := log_killing_log_scaled_profile_tendsto (β := β) hα hv hz₀ hz' hs
    have hH : H z = if z < 1 then 1 else 0 := by by_cases h : z < 1 <;> simp [H, h]
    rw [hH]
    apply h.congr'
    have hh := (tendsto_const_nhds (x := Real.log u₀)).div_atTop Real.tendsto_log_atTop
    filter_upwards [hh.eventually_lt_const hz₀] with E hE
    have hm : z ∈ Set.Ioi (Real.log u₀ / Real.log E) := hE
    simp [J, hm, w]
  have hI : (∫ z in Set.Ioi 0, H z) = 1 := by
    dsimp only [H]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
    simp
  have hl : Tendsto (fun E => ∫ z in Set.Ioi 0, J E z) atTop (𝓝 1) := by
    rw [← hI]
    exact tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun E => (hmeas E).aestronglyMeasurable) hdom hbound hconv
  rw [isEquivalent_iff_tendsto_one]
  · apply hl.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with E hE
    have hlog : 0 < Real.log E := Real.log_pos hE
    have hQ : (∫ z in Set.Ioi 0, J E z) =
        ∫ z in Set.Ioi (Real.log u₀ / Real.log E), w E (E ^ z) := by
      dsimp only [J]
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi
        (div_nonneg (Real.log_nonneg hu₀) hlog.le))]
    rw [hQ]
    change _ = (∫ u in Set.Ioi u₀, u⁻¹ * w E u) / Real.log E
    apply (eq_div_iff hlog.ne').mpr
    have h := integral_comp_log_Ioi (fun y => w E (Real.exp y)) hu
    simp only [smul_eq_mul] at h
    have h' : (∫ u in Set.Ioi u₀, u⁻¹ * w E u) =
        ∫ y in Set.Ioi (Real.log u₀), w E (Real.exp y) := by
      rw [← h]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hx
      simp only [Real.exp_log (hu.trans hx)]
    rw [h', mul_comm]
    simpa only [smul_eq_mul, Real.rpow_def_of_pos (zero_lt_one.trans hE),
      mul_div_cancel₀ _ hlog.ne']
      using integral_comp_mul_left_Ioi' (fun y => w E (Real.exp y))
        (Real.log u₀ / Real.log E) hlog
  · exact (eventually_gt_atTop (1 : ℝ)).mono fun _ h => (Real.log_pos h).ne'

/-- Radial integration in the Euclidean norm on the radian coordinates.
The coefficient is the Euclidean sphere area before Haar normalization. -/
theorem radian_ball_integral_radial {d : ℕ} (hd : 0 < d) (F : ℝ → ℝ) (R : ℝ) :
    (∫ k : Fin d → ℝ in {k | ‖WithLp.toLp 2 k‖ < R}, F ‖WithLp.toLp 2 k‖) =
      (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
        ∫ r in Set.Ioo 0 R, r ^ (d - 1) * F r := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.ball 0 R
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hB : {k : Fin d → ℝ | ‖WithLp.toLp 2 k‖ < R} = e ⁻¹' B := by
    ext k
    simp only [e, B, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.toLp_apply,
      Metric.mem_ball, dist_zero_right]
  have hpos : 0 < (d : ℝ) / 2 := by positivity
  have hΩ : (d : ℝ) * volume.real (Metric.ball (0 : E) 1) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one,
      one_pow, one_mul, ENNReal.toReal_ofReal (by positivity), Real.Gamma_add_one hpos.ne']
    rw [← Real.rpow_natCast _ d, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 2 : ℝ) * d = d / 2 by ring]
    field_simp [(Real.Gamma_pos_of_pos hpos).ne', hpos.ne']
  rw [hB]
  have htrans : (∫ k : Fin d → ℝ in e ⁻¹' B, F ‖WithLp.toLp 2 k‖) =
      ∫ v in B, F ‖v‖ :=
    (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
      e.measurableEmbedding (fun v : E => F ‖v‖) B
  rw [htrans, ← integral_indicator Metric.isOpen_ball.measurableSet]
  let G := (Set.Iio R).indicator F
  have he : (Metric.ball (0 : E) R).indicator (fun v => F ‖v‖) = fun v => G ‖v‖ := by
    funext v
    simp only [Set.indicator, Metric.mem_ball, dist_zero_right, G, Set.mem_Iio]
  rw [he]
  rw [integral_fun_norm_addHaar (volume : Measure E) G]
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  simp only [hfin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hΩ]
  congr 1
  have h : (fun r : ℝ => r ^ (d - 1) * G r) =
      (Set.Iio R).indicator (fun r => r ^ (d - 1) * F r) := by
    funext r
    by_cases hr : r < R <;> simp [G, hr]
  rw [h, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]

private theorem resolvent_power_deficit_factor {x τ : ℝ} (hx : 0 < x) (s : ℕ) :
    x⁻¹ ^ s - (τ + x)⁻¹ ^ s = x⁻¹ ^ s * (1 - (1 + τ / x)⁻¹ ^ s) := by
  have h : (τ + x) = x * (1 + τ / x) := by field_simp; ring
  rw [h, mul_inv, mul_pow]
  ring

/-- Comparison of positive symbols gives opposite bounds for the killed
resolvent and for the difference between its critical and killed values. -/
theorem resolvent_power_comparison {x y τ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hτ : 0 ≤ τ)
    (s : ℕ) :
    (τ + y)⁻¹ ^ s ≤ (τ + x)⁻¹ ^ s ∧
      0 ≤ y⁻¹ ^ s - (τ + y)⁻¹ ^ s ∧
      y⁻¹ ^ s - (τ + y)⁻¹ ^ s ≤ x⁻¹ ^ s - (τ + x)⁻¹ ^ s ∧
      x⁻¹ ^ s - (τ + x)⁻¹ ^ s ≤ (s : ℝ) * τ * x⁻¹ ^ (s + 1) := by
  have hy := hx.trans_le hxy
  have hτx : 0 < τ + x := add_pos_of_nonneg_of_pos hτ hx
  have hτy : 0 < τ + y := add_pos_of_nonneg_of_pos hτ hy
  refine ⟨pow_le_pow_left₀ (inv_nonneg.mpr hτy.le)
    (inv_anti₀ hτx (add_le_add_right hxy τ)) s, ?_, ?_, ?_⟩
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (inv_nonneg.mpr hτy.le)
      (inv_anti₀ hy (le_add_of_nonneg_left hτ)) s)
  · rw [resolvent_power_deficit_factor hy, resolvent_power_deficit_factor hx]
    have hxz := power_resolvent_cutoff_bounds (div_nonneg hτ hx.le) s
    have hyz := power_resolvent_cutoff_bounds (div_nonneg hτ hy.le) s
    apply mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hy.le) (inv_anti₀ hx hxy) s) _
      (sub_nonneg.mpr hyz.2.1) (pow_nonneg (inv_nonneg.mpr hx.le) _)
    apply sub_le_sub_left
    have h := div_le_div_of_nonneg_left hτ hx hxy
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity))
      (inv_anti₀ (by positivity) (show 1 + τ / y ≤ 1 + τ / x by linarith only [h])) s
  · rw [resolvent_power_deficit_factor hx]
    have hw := power_resolvent_cutoff_bounds (div_nonneg hτ hx.le) s
    calc
      _ ≤ x⁻¹ ^ s * ((s : ℝ) * (τ / x)) :=
        mul_le_mul_of_nonneg_left hw.2.2.1 (pow_nonneg (inv_nonneg.mpr hx.le) _)
      _ = _ := by rw [pow_succ, div_eq_mul_inv]; ring

/-- The Euclidean radial model on a radian ball has the exact sphere
factor under logarithmic substitution. The scalar profile can be the soft
cutoff itself or its deficit. -/
theorem radian_log_model_integral {d s : ℕ} (hd : 0 < d) {α β v u₀ : ℝ}
    (hu₀ : 0 < u₀) (hdim : (d : ℝ) = α * s) (t : ℝ) (F : ℝ → ℝ) :
    let m := fun r : ℝ => v * r ^ α * (Real.log r⁻¹) ^ β
    (∫ k : Fin d → ℝ in {k | ‖WithLp.toLp 2 k‖ < Real.exp (-u₀)},
      (m ‖WithLp.toLp 2 k‖)⁻¹ ^ s * F (t / m ‖WithLp.toLp 2 k‖)) =
      (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * v⁻¹ ^ s) *
        ∫ u in Set.Ioi u₀, u ^ (-(β * s)) * F (t * (v⁻¹ * Real.exp (α * u) * u ^ (-β))) := by
  intro m
  rw [radian_ball_integral_radial hd (fun r => (m r)⁻¹ ^ s * F (t / m r)), mul_assoc]
  congr 1
  have he : (∫ r in Set.Ioo 0 (Real.exp (-u₀)), r ^ (d - 1) * ((m r)⁻¹ ^ s * F (t / m r))) =
      ∫ r in Set.Ioo 0 (Real.exp (-u₀)),
        v⁻¹ ^ s * (r⁻¹ * (Real.log r⁻¹) ^ (-(β * s)) * F (t / m r)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hr₀ : 0 < r := hr.1
    have hr₁ : r < 1 := hr.2.trans (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₀))
    have hm : (m r)⁻¹ ^ s =
        v⁻¹ ^ s * (r ^ (-(d : ℝ)) * (Real.log r⁻¹) ^ (-(β * s))) := by
      change (v * r ^ α * (Real.log r⁻¹) ^ β)⁻¹ ^ s = _
      rw [mul_assoc, mul_inv, mul_pow, critical_radial_power_eq hr₀ hr₁ hdim]
    have hw : r ^ (d - 1) * r ^ (-(d : ℝ)) = r⁻¹ := by
      rw [← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr₀, Nat.cast_sub
        (Nat.one_le_of_lt hd), Nat.cast_one, show (d : ℝ) - 1 + -(d : ℝ) = -1 by ring,
        Real.rpow_neg_one]
    dsimp only
    rw [hm]
    calc
      _ = v⁻¹ ^ s * ((r ^ (d - 1) * r ^ (-(d : ℝ))) *
          (Real.log r⁻¹) ^ (-(β * s)) * F (t / m r)) := by ring
      _ = _ := by rw [hw]
  rw [he, integral_const_mul, log_radial_integral_substitution (fun r => F (t / m r))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu_pos : 0 < u := hu₀.trans hu
  have hh : (m (Real.exp (-u)))⁻¹ = v⁻¹ * Real.exp (α * u) * u ^ (-β) := by
    dsimp only [m]
    rw [← Real.exp_neg, neg_neg, Real.log_exp, mul_inv, mul_inv,
      ← Real.rpow_neg hu_pos.le, Real.rpow_def_of_pos (Real.exp_pos _) α, Real.log_exp,
      ← Real.exp_neg]
    ring_nf
  simp only [div_eq_mul_inv, hh]

/-- A uniform equivalent of the symbol gives relative bounds with
arbitrarily small error on every sufficiently small Euclidean ball. -/
theorem radian_symbol_near_log_power {d : ℕ} {q : (Fin d → ℝ) → ℝ} {v α β ε : ℝ}
    (hv : 0 < v) (hε : 0 < ε)
    (h : q ~[𝓝[≠] 0]
      (fun k => v * ‖WithLp.toLp 2 k‖ ^ α * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ β)) :
    ∃ U > 0, ∀ u₀ ≥ U, ∀ k ≠ 0, ‖WithLp.toLp 2 k‖ < Real.exp (-u₀) →
      let m := ‖WithLp.toLp 2 k‖ ^ α * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ β
      0 < m ∧ (1 - ε) * v * m ≤ q k ∧ q k ≤ (1 + ε) * v * m := by
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (h.isLittleO.bound hε))
  let a := min δ (1 / 2)
  have ha : 0 < a := lt_min hδ (by norm_num)
  have ha₁ : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨-Real.log a, neg_pos.mpr (Real.log_neg ha ha₁), fun u₀ hu₀ k hk hkr => ?_⟩
  let r := ‖WithLp.toLp 2 k‖
  intro m
  have hr₀ : 0 < r := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hk)
  have hre : r < a := hkr.trans_le (by
    rw [← Real.exp_log ha, Real.exp_le_exp]
    linarith only [hu₀])
  have hg : 0 < Real.log r⁻¹ :=
    Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr₀, hre.trans ha₁⟩)
  have hm : 0 < m := mul_pos (Real.rpow_pos_of_pos hr₀ _) (Real.rpow_pos_of_pos hg _)
  have hnorm : ‖k‖ ≤ r := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 k) i
  have hb : k ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hnorm.trans_lt (hre.trans_le (min_le_left _ _))
  have he := hh k hb (by simpa using hk)
  change ‖q k - v * r ^ α * (Real.log r⁻¹) ^ β‖ ≤
    ε * ‖v * r ^ α * (Real.log r⁻¹) ^ β‖ at he
  simp only [mul_assoc] at he
  change ‖q k - v * m‖ ≤ ε * ‖v * m‖ at he
  rw [Real.norm_of_nonneg (mul_nonneg hv.le hm.le), Real.norm_eq_abs, abs_le] at he
  exact ⟨hm, by linarith only [he.1], by linarith only [he.2]⟩

/-- Changing to logarithmic killing (E=log(t/(1-t))) factors the
finite-killing diagram into (t^{-s}) times the shifted spectral integral. -/
theorem killed_diagram_eq_exponential_integral {d : ℕ} {p : (Fin d → ℤ) → ℝ}
    (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (s : ℕ) :
    let f := fun x => (p x : ℂ)
    let G : (Fin d → ℤ) → ℂ := fun x => ∑' n, (t : ℂ) ^ n * latticeConvolutionPow f n x
    let q := fun k => 1 - (latticeFourierRadians f k).re
    let E := Real.log (t / (1 - t))
    (latticeConvolutionPow G s 0).re =
      (t⁻¹ ^ s * ((2 * Real.pi) ^ d)⁻¹) *
        ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
          (Real.exp (-E) + q k)⁻¹ ^ s := by
  intro f G q E
  have h := killed_diagram_eq_radian_integral hp hp₀ hp₁ heven ht₀.le ht₁ s
  rw [h, Complex.ofReal_re]
  have hE : Real.exp (-E) = (1 - t) / t := by
    dsimp only [E]
    rw [Real.exp_neg, Real.exp_log (div_pos ht₀ (sub_pos.mpr ht₁)), inv_div]
  have hr (k : Fin d → ℝ) :
      (1 - t + t * q k)⁻¹ ^ s = t⁻¹ ^ s * (Real.exp (-E) + q k)⁻¹ ^ s := by
    have he : 1 - t + t * q k = t * (Real.exp (-E) + q k) := by
      rw [hE, mul_add, mul_div_cancel₀ _ ht₀.ne']
    rw [he, mul_inv, mul_pow]
  have heq : (∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
      (1 - t + t * q k)⁻¹ ^ s) =
      ∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        t⁻¹ ^ s * (Real.exp (-E) + q k)⁻¹ ^ s := by simp only [hr]
  rw [heq, integral_const_mul]
  ring

/-- Local upper and lower symbol bounds sandwich the shifted resolvent
integral. A positive lower bound on the complement gives a bounded error. -/
theorem resolvent_integral_local_comparison {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {B K : Set X} (hB : MeasurableSet B)
    (hK : MeasurableSet K) (hKB : K ⊆ B)
    {q l u : X → ℝ} (hq : Measurable q) (hl : Measurable l) (hu : Measurable u)
    (hq₀ : ∀ᵐ k ∂μ.restrict B, 0 ≤ q k)
    (hlocal : ∀ᵐ k ∂μ.restrict K, 0 < l k ∧ l k ≤ q k ∧ q k ≤ u k)
    {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (hfar : ∀ᵐ k ∂μ.restrict (B \ K), b ≤ q k) (s : ℕ) :
    (∫ k in K, (τ + u k)⁻¹ ^ s ∂μ) ≤ (∫ k in B, (τ + q k)⁻¹ ^ s ∂μ) ∧
      (∫ k in B, (τ + q k)⁻¹ ^ s ∂μ) ≤
        (∫ k in K, (τ + l k)⁻¹ ^ s ∂μ) + b⁻¹ ^ s * μ.real (B \ K) := by
  have hpos (v : ℝ) (hv : 0 ≤ v) : 0 < τ + v := add_pos_of_pos_of_nonneg hτ hv
  have hIntegrable {S : Set X} {f : X → ℝ} (hf : Measurable f)
      (hf₀ : ∀ᵐ k ∂μ.restrict S, 0 ≤ f k) :
      IntegrableOn (fun k => (τ + f k)⁻¹ ^ s) S μ := by
    apply (integrable_const (τ⁻¹ ^ s)).mono'
    · have hm : Measurable fun k => (τ + f k)⁻¹ ^ s := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [hf₀] with k hk
      have h : 0 ≤ (τ + f k)⁻¹ ^ s := pow_nonneg (inv_nonneg.mpr (hpos _ hk).le) _
      rw [Real.norm_of_nonneg h]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos _ hk).le)
        (inv_anti₀ hτ (le_add_of_nonneg_right hk)) _
  have hQi := hIntegrable hq hq₀
  have hLi := hIntegrable hl (hlocal.mono fun _ hk => hk.1.le)
  have hUi := hIntegrable hu (hlocal.mono fun _ hk => ((hk.1.trans_le hk.2.1).trans_le hk.2.2).le)
  have hQiK := hQi.mono_set hKB
  have hFar : (∫ k in B \ K, (τ + q k)⁻¹ ^ s ∂μ) ≤ b⁻¹ ^ s * μ.real (B \ K) := by
    calc
      _ ≤ ∫ k in B \ K, b⁻¹ ^ s ∂μ := by
        apply setIntegral_mono_ae_restrict (hQi.mono_set Set.sdiff_subset) (integrable_const _)
        filter_upwards [hfar] with k hk
        have hbe : b ≤ τ + q k := hk.trans (le_add_of_nonneg_left hτ.le)
        exact pow_le_pow_left₀ (inv_nonneg.mpr (hb.trans_le hbe).le) (inv_anti₀ hb hbe) _
      _ = _ := by simp [smul_eq_mul, mul_comm]
  have hsplit : (∫ k in B, (τ + q k)⁻¹ ^ s ∂μ) =
      (∫ k in K, (τ + q k)⁻¹ ^ s ∂μ) + ∫ k in B \ K, (τ + q k)⁻¹ ^ s ∂μ := by
    rw [← setIntegral_union Set.disjoint_sdiff_right (hB.diff hK) hQiK
      (hQi.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hKB]
  rw [hsplit]
  constructor
  · have hqu := setIntegral_mono_ae_restrict hUi hQiK
      (hlocal.mono fun k hk => (resolvent_power_comparison
        (hk.1.trans_le hk.2.1) hk.2.2 hτ.le s).1)
    exact hqu.trans (le_add_of_nonneg_right (integral_nonneg_of_ae
      (hfar.mono fun k hk => pow_nonneg (inv_nonneg.mpr (hpos _ (hb.le.trans hk)).le) _)))
  · have hql := setIntegral_mono_ae_restrict hQiK hLi
      (hlocal.mono fun _ hk => (resolvent_power_comparison hk.1 hk.2.1 hτ.le s).1)
    exact add_le_add hql hFar

/-- In the finite case, the same symbol bounds sandwich the deficit.
The complementary region contributes at most a constant times the shift. -/
theorem resolvent_deficit_integral_local_comparison {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {B K : Set X} (hB : MeasurableSet B)
    (hK : MeasurableSet K) (hKB : K ⊆ B)
    {q l u : X → ℝ} (hq : Measurable q) (hl : Measurable l) (hu : Measurable u)
    (hlocal : ∀ᵐ k ∂μ.restrict K, 0 < l k ∧ l k ≤ q k ∧ q k ≤ u k)
    {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (hfar : ∀ᵐ k ∂μ.restrict (B \ K), b ≤ q k) (s : ℕ)
    (hqI : IntegrableOn (fun k => (q k)⁻¹ ^ s) B μ)
    (hlI : IntegrableOn (fun k => (l k)⁻¹ ^ s) K μ) :
    let D := fun v k => (v k : ℝ)⁻¹ ^ s - (τ + v k)⁻¹ ^ s
    (∫ k in K, D u k ∂μ) ≤ (∫ k in B, D q k ∂μ) ∧
      (∫ k in B, D q k ∂μ) ≤
        (∫ k in K, D l k ∂μ) + ((s : ℝ) * τ * b⁻¹ ^ (s + 1)) * μ.real (B \ K) := by
  intro D
  have hD (v : X → ℝ) (hv : Measurable v) : Measurable (D v) := by dsimp only [D]; fun_prop
  have hDi {S : Set X} {v : X → ℝ} (hv : Measurable v)
      (hposit : ∀ᵐ k ∂μ.restrict S, 0 < v k)
      (hi : IntegrableOn (fun k => (v k)⁻¹ ^ s) S μ) :
      IntegrableOn (D v) S μ := by
    apply hi.mono' (hD v hv).aestronglyMeasurable
    filter_upwards [hposit] with k hk
    have h := resolvent_power_comparison hk (le_refl _) hτ.le s
    rw [Real.norm_of_nonneg h.2.1]
    exact sub_le_self _ (pow_nonneg (inv_nonneg.mpr (add_nonneg hτ.le hk.le)) _)
  have hLpos := hlocal.mono fun _ hk => hk.1
  have hQpos := hlocal.mono fun _ hk => hk.1.trans_le hk.2.1
  have hUpos := hlocal.mono fun _ hk => (hk.1.trans_le hk.2.1).trans_le hk.2.2
  have hUi : IntegrableOn (fun k => (u k)⁻¹ ^ s) K μ := by
    apply hlI.mono'
    · have hm : Measurable (fun k => (u k)⁻¹ ^ s) := by fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [hlocal] with k hk
      have h := hk.2.1.trans hk.2.2
      have hup := pow_nonneg (inv_nonneg.mpr (hk.1.trans_le h).le) s
      rw [Real.norm_of_nonneg hup]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hk.1.trans_le h).le) (inv_anti₀ hk.1 h) _
  have hsplit : (∫ k in B, D q k ∂μ) = (∫ k in K, D q k ∂μ) + ∫ k in B \ K, D q k ∂μ := by
    rw [← setIntegral_union Set.disjoint_sdiff_right (hB.diff hK)
      (hDi hq hQpos (hqI.mono_set hKB))
      (hDi hq (hfar.mono fun _ h => hb.trans_le h) (hqI.mono_set Set.sdiff_subset)),
      Set.union_sdiff_cancel hKB]
  rw [hsplit]
  constructor
  · have hqu := setIntegral_mono_ae_restrict (hDi hu hUpos hUi) (hDi hq hQpos (hqI.mono_set hKB))
      (hlocal.mono fun k hk => (resolvent_power_comparison
        (hk.1.trans_le hk.2.1) hk.2.2 hτ.le s).2.2.1)
    refine hqu.trans (le_add_of_nonneg_right (integral_nonneg_of_ae ?_))
    exact hfar.mono fun k hk => (resolvent_power_comparison
      (hb.trans_le hk) (le_refl _) hτ.le s).2.1
  · have hql := setIntegral_mono_ae_restrict (hDi hq hQpos (hqI.mono_set hKB)) (hDi hl hLpos hlI)
      (hlocal.mono fun k hk => (resolvent_power_comparison hk.1 hk.2.1 hτ.le s).2.2.1)
    apply add_le_add hql
    calc
      _ ≤ ∫ k in B \ K, (s : ℝ) * τ * b⁻¹ ^ (s + 1) ∂μ := by
        apply setIntegral_mono_ae_restrict
          (hDi hq (hfar.mono fun _ h => hb.trans_le h) (hqI.mono_set Set.sdiff_subset))
          (integrable_const _)
        filter_upwards [hfar] with k hk
        exact ((resolvent_power_comparison hb hk hτ.le s).2.2.1).trans
          (resolvent_power_comparison hb hk hτ.le s).2.2.2
      _ = _ := by simp [smul_eq_mul, mul_comm]

/-- The shifted-resolvent scale tends to infinity and is equivalent to
the logarithmic scale for the original killing parameter. -/
theorem log_killing_scale_equivalent :
    Tendsto (fun t : ℝ => Real.log ((1 - t)⁻¹)) (𝓝[<] 1) atTop ∧
      Tendsto (fun t : ℝ => Real.log (t / (1 - t))) (𝓝[<] 1) atTop ∧
      (fun t : ℝ => Real.log (t / (1 - t))) ~[𝓝[<] 1]
        (fun t => Real.log ((1 - t)⁻¹)) := by
  let l := 𝓝[<] (1 : ℝ)
  let e := fun t : ℝ => Real.log ((1 - t)⁻¹)
  let E := fun t : ℝ => Real.log (t / (1 - t))
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht₁ : ∀ᶠ t : ℝ in l, t < 1 := self_mem_nhdsWithin
  have hkill : Tendsto (fun t : ℝ => 1 - t) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ht₁.mono fun t h => sub_pos.mpr h⟩
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have he : Tendsto e l atTop := by
    have hl := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hkill)
    simpa only [e, Function.comp_def, Real.log_inv] using hl
  have hlog : Tendsto Real.log l (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp ht
  have hident : E =ᶠ[l] fun t => e t + Real.log t := by
    filter_upwards [ht₁, ht.eventually_const_lt zero_lt_one] with t ht₁ ht₀
    dsimp only [E, e]
    rw [Real.log_div ht₀.ne' (sub_pos.mpr ht₁).ne', Real.log_inv]
    ring
  have hEquiv : E ~[l] e := by
    rw [isEquivalent_iff_tendsto_one (he.eventually_ne_atTop 0)]
    have hratio := hlog.div_atTop he
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add hratio
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hident, he.eventually_ne_atTop 0] with t ht hne
    simp only [Pi.div_apply, ht, add_div, div_self hne]
  exact ⟨he, hEquiv.symm.tendsto_atTop he, hEquiv⟩


private theorem radian_log_model_profile_eq {d s : ℕ} (hd : 0 < d) {α β v u₀ : ℝ}
    (hv : 0 < v) (hu₀ : 0 < u₀) (hdim : (d : ℝ) = α * s) (t : ℝ) :
    let m := fun r : ℝ => v * r ^ α * (Real.log r⁻¹) ^ β
    let γ := β * s
    let f := fun z : ℝ => if 1 < γ then 1 - (1 + z)⁻¹ ^ s else (1 + z)⁻¹ ^ s
    (∫ k : Fin d → ℝ in {k | ‖WithLp.toLp 2 k‖ < Real.exp (-u₀)},
      let q := m ‖WithLp.toLp 2 k‖
      if 1 < γ then q⁻¹ ^ s - (t + q)⁻¹ ^ s else (t + q)⁻¹ ^ s) =
      (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * v⁻¹ ^ s) *
        ∫ u in Set.Ioi u₀, u ^ (-γ) * f (t * (v⁻¹ * Real.exp (α * u) * u ^ (-β))) := by
  intro m γ f
  rw [← radian_log_model_integral hd (v := v) hu₀ hdim t f]
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  apply integral_congr_ae
  let K : Set (Fin d → ℝ) := {k | ‖WithLp.toLp 2 k‖ < Real.exp (-u₀)}
  have hK : MeasurableSet K :=
    (isOpen_lt ((PiLp.continuous_toLp 2 _).norm) continuous_const).measurableSet
  filter_upwards [ae_restrict_mem hK, ae_restrict_of_ae (volume.ae_ne (0 : Fin d → ℝ))]
    with k hk hk₀
  let r := ‖WithLp.toLp 2 k‖
  have hr : 0 < r := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hk₀)
  have hr₁ : r < 1 := hk.trans (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₀))
  have hlog : 0 < Real.log r⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr, hr₁⟩)
  have hm : 0 < m r := mul_pos (mul_pos hv (Real.rpow_pos_of_pos hr _))
    (Real.rpow_pos_of_pos hlog _)
  change (if 1 < γ then (m r)⁻¹ ^ s - (t + m r)⁻¹ ^ s else (t + m r)⁻¹ ^ s) =
    (m r)⁻¹ ^ s * f (t / m r)
  by_cases hγ : 1 < γ
  · simpa only [f, hγ, ite_true] using resolvent_power_deficit_factor (τ := t) hm s
  · have h := resolvent_power_deficit_factor (τ := t) hm s
    rw [mul_sub, mul_one] at h
    simp only [f, hγ, ite_false]
    linarith only [h]

private theorem log_killing_normalization {α γ : ℝ} (hα : 0 < α) :
    let H := fun E : ℝ => if γ = 1 then Real.log E
      else (α ^ (γ - 1) / |1 - γ|) * E ^ (1 - γ)
    (∀ᶠ E in atTop, 0 < H E) ∧
      Tendsto (fun E => (if 1 < γ then Real.exp (-E) else 1) / H E) atTop (𝓝 0) := by
  intro H
  have hpos : ∀ᶠ E in atTop, 0 < H E := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with E hE
    by_cases hγ : γ = 1
    · simpa only [H, hγ, ite_true] using Real.log_pos hE
    · simp only [H, hγ, ite_false]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos hα _)
        (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hγ)))) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨hpos, ?_⟩
  rcases lt_trichotomy γ 1 with hγ | rfl | hγ
  · have hC : 0 < (α ^ (γ - 1) / |1 - γ|) :=
      div_pos (Real.rpow_pos_of_pos hα _) (abs_pos.mpr (sub_ne_zero.mpr hγ.ne'))
    simp only [H, hγ.ne, ite_false, not_lt_of_ge hγ.le]
    exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (sub_pos.mpr hγ)).const_mul_atTop hC)
  · simp only [H, ite_true, lt_irrefl, ite_false]
    exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  · have hC : (α ^ (γ - 1) / |1 - γ|) ≠ 0 :=
      (div_pos (Real.rpow_pos_of_pos hα _) (abs_pos.mpr (sub_ne_zero.mpr hγ.ne))).ne'
    simp only [H, hγ, hγ.ne', ite_true, ite_false]
    have h := (isLittleO_exp_neg_mul_rpow_atTop one_pos (1 - γ)).tendsto_div_nhds_zero
    simp only [neg_one_mul] at h
    have h' := h.div_const (α ^ (γ - 1) / |1 - γ|)
    rw [zero_div] at h'
    apply h'.congr
    intro E
    simp only [div_eq_mul_inv, mul_inv]
    ring

private theorem log_killing_model_normalized_limit {d s : ℕ} (hd : 0 < d) {α β v : ℝ}
    (hα : 0 < α) (hv : 0 < v) (hdim : (d : ℝ) = α * s) (hs : 0 < s) :
    let γ := β * s
    let H := fun E : ℝ => if γ = 1 then Real.log E
      else (α ^ (γ - 1) / |1 - γ|) * E ^ (1 - γ)
    let m := fun r : ℝ => v * (r ^ α * (Real.log r⁻¹) ^ β)
    ∃ U > 0, ∀ u₀ ≥ U,
      Tendsto (fun E : ℝ => (∫ k : Fin d → ℝ in
          {k | ‖WithLp.toLp 2 k‖ < Real.exp (-u₀)},
        let q := m ‖WithLp.toLp 2 k‖
        if 1 < γ then q⁻¹ ^ s - (Real.exp (-E) + q)⁻¹ ^ s
        else (Real.exp (-E) + q)⁻¹ ^ s) / H E) atTop
        (𝓝 (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * v⁻¹ ^ s)) := by
  intro γ H m
  let f := fun z : ℝ => if 1 < γ then 1 - (1 + z)⁻¹ ^ s else (1 + z)⁻¹ ^ s
  have hscl : ∃ U > (0 : ℝ), ∀ u₀ ≥ U,
      (fun E : ℝ => ∫ u in Set.Ioi u₀, u ^ (-γ) *
        f (Real.exp (-E) * (v⁻¹ * Real.exp (α * u) * u ^ (-β)))) ~[atTop] H := by
    rcases lt_trichotomy γ 1 with hγ | hγ | hγ
    · refine ⟨1, zero_lt_one, fun u₀ hu₀ => ?_⟩
      simpa only [f, H, hγ.ne, not_lt_of_ge hγ.le, ite_false, abs_of_pos (sub_pos.mpr hγ)]
        using log_killed_power_integral_equivalent hα hv (zero_lt_one.trans_le hu₀) hγ hs
    · refine ⟨1, zero_lt_one, fun u₀ hu₀ => ?_⟩
      simpa only [f, H, hγ, lt_irrefl, ite_false, ite_true, Real.rpow_neg_one] using
        log_killed_inverse_integral_equivalent (β := β) hα hv hu₀ hs
    · simpa only [f, H, hγ, hγ.ne', ite_true, ite_false,
        abs_of_neg (sub_neg.mpr hγ), neg_sub] using
        log_killed_deficit_integral_equivalent (β := β) hα hv hγ hs
  obtain ⟨U, hU, hconv⟩ := hscl
  refine ⟨U, hU, fun u₀ hu₀ => ?_⟩
  have hh := (isEquivalent_iff_tendsto_one
    ((log_killing_normalization (γ := γ) hα).1.mono fun _ h => h.ne')).mp (hconv u₀ hu₀)
  let C := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * v⁻¹ ^ s
  have ht := hh.const_mul C
  rw [mul_one] at ht
  apply ht.congr
  intro E
  simp only [m, ← mul_assoc]
  rw [radian_log_model_profile_eq hd hv (hU.trans_le hu₀) hdim, mul_div_assoc]
  simp only [Pi.div_apply, C, mul_assoc]
  rfl


private theorem tendsto_of_resolvent_model_bounds {F : ℝ → ℝ} {C v : ℝ} (hv : 0 < v) (s : ℕ)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ L U : ℝ → ℝ,
      (∀ᶠ E in atTop, L E ≤ F E ∧ F E ≤ U E) ∧
      Tendsto L atTop (𝓝 (C * (((1 + ε) * v)⁻¹) ^ s)) ∧
      Tendsto U atTop (𝓝 (C * (((1 - ε) * v)⁻¹) ^ s))) :
    Tendsto F atTop (𝓝 (C * v⁻¹ ^ s)) := by
  let f (ε : ℝ) := C * (((1 + ε) * v)⁻¹) ^ s
  let g (ε : ℝ) := C * (((1 - ε) * v)⁻¹) ^ s
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun ε : ℝ => (1 + ε) * v) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add ht).mul_const v
  have h₂ : Tendsto (fun ε : ℝ => (1 - ε) * v) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const v
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (C * v⁻¹ ^ s)) :=
    ((h₁.inv₀ hv.ne').pow s).const_mul C
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (C * v⁻¹ ^ s)) :=
    ((h₂.inv₀ hv.ne').pow s).const_mul C
  have hI : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) 1 :=
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      (ht.eventually_lt_const zero_lt_one)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨ε, he, hl⟩ := (hI.and (hf.eventually_const_lt ha)).exists
    obtain ⟨L, U, hLU, hL, _⟩ := h ε he
    filter_upwards [hLU, hL.eventually_const_lt hl] with E hh hE using hE.trans_le hh.1
  · intro b hb
    obtain ⟨ε, he, hu⟩ := (hI.and (hg.eventually_lt_const hb)).exists
    obtain ⟨L, U, hLU, _, hU⟩ := h ε he
    filter_upwards [hLU, hU.eventually_lt_const hu] with E hh hE using hh.2.trans_lt hE

private theorem radian_log_boundary_normalized_limit {d s : ℕ} (hd : 0 < d)
    {p : (Fin d → ℤ) → ℝ} (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤)
    {α β v : ℝ} (hα : 0 < α) (hv : 0 < v) (hdim : (d : ℝ) = α * s) (hs : 0 < s)
    (h : (fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re) ~[𝓝[≠] 0]
      (fun k => v * ‖WithLp.toLp 2 k‖ ^ α * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ β)) :
    let γ := β * s
    let H := fun E : ℝ => if γ = 1 then Real.log E
      else (α ^ (γ - 1) / |1 - γ|) * E ^ (1 - γ)
    let q := fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re
    Tendsto (fun E : ℝ =>
      (∫ k in Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi),
        if 1 < γ then (q k)⁻¹ ^ s - (Real.exp (-E) + q k)⁻¹ ^ s
        else (Real.exp (-E) + q k)⁻¹ ^ s) / H E) atTop
      (𝓝 (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) * v⁻¹ ^ s)) := by
  intro γ H q
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi)
  let r (k : Fin d → ℝ) := ‖WithLp.toLp 2 k‖
  let m (k : Fin d → ℝ) := r k ^ α * (Real.log (r k)⁻¹) ^ β
  let F (E a : ℝ) := if 1 < γ then a⁻¹ ^ s - (Real.exp (-E) + a)⁻¹ ^ s
    else (Real.exp (-E) + a)⁻¹ ^ s
  let C := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
  let err (E : ℝ) := if 1 < γ then Real.exp (-E) else 1
  have hH := log_killing_normalization (γ := γ) hα
  have hnorm : Summable fun x => ‖(p x : ℂ)‖ := by simpa only [Complex.norm_real] using hp.norm
  have hq : Continuous q := continuous_const.sub (Complex.continuous_re.comp
    (continuous_latticeFourierRadians hnorm))
  have hq₀ : 0 ≤ q := lattice_fourier_radian_defect_nonneg hp hp₀ hp₁
  have hr : Continuous r := (PiLp.continuous_toLp 2 _).norm
  have hm : Measurable m := by dsimp only [m]; fun_prop
  have hBC : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hBM := hBC.measurableSet
  let μ : Measure (Fin d → ℝ) := volume.restrict B
  have hμ : IsFiniteMeasure μ := ⟨by
    change volume.restrict B Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hBC.measure_lt_top⟩
  change Tendsto (fun E => (∫ k in B, F E (q k)) / H E) atTop (𝓝 (C * v⁻¹ ^ s))
  apply tendsto_of_resolvent_model_bounds hv
  intro ε hε
  let vLower := (1 - ε) * v
  let vUpper := (1 + ε) * v
  have hvLower : 0 < vLower := mul_pos (sub_pos.mpr hε.2) hv
  have hvUpper : 0 < vUpper := mul_pos (by linarith [hε.1]) hv
  obtain ⟨U₀, hU₀, hnear⟩ := radian_symbol_near_log_power hv hε.1 h
  obtain ⟨U₁, _, hlow⟩ := log_killing_model_normalized_limit (β := β) hd hα hvUpper hdim hs
  obtain ⟨U₂, _, hupp⟩ := log_killing_model_normalized_limit (β := β) hd hα hvLower hdim hs
  let u₀ := max U₀ (max U₁ U₂)
  have hu₀ : 0 < u₀ := hU₀.trans_le (le_max_left _ _)
  let K : Set (Fin d → ℝ) := {k | r k < Real.exp (-u₀)}
  have hK : IsOpen K := isOpen_lt hr continuous_const
  have hK₀ : 0 ∈ K := by simpa [K, r] using Real.exp_pos (-u₀)
  have hKB : K ⊆ B := by
    intro k hk i _
    have hnorm : |k i| ≤ r k := PiLp.norm_apply_le (WithLp.toLp 2 k) i
    have hR : r k < 1 := hk.trans (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₀))
    exact abs_le.mp (hnorm.trans (hR.le.trans (show 1 ≤ Real.pi by linarith [Real.two_le_pi])))
  let l := fun k => vLower * m k
  let u := fun k => vUpper * m k
  have hloc : ∀ᵐ k ∂volume.restrict K, 0 < l k ∧ l k ≤ q k ∧ q k ≤ u k := by
    filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae (volume.ae_ne 0)]
      with k hk hk₀
    have he := hnear u₀ (le_max_left _ _) k hk₀ hk
    exact ⟨mul_pos hvLower he.1, he.2.1, he.2.2⟩
  have hcompC : IsCompact (B \ K) := hBC.diff hK
  have hcomp₀ : 0 ∉ B \ K := fun h => h.2 hK₀
  obtain ⟨b, hb, hbq⟩ := lattice_fourier_radian_defect_uniform_lower hp hp₀ hp₁ heven hgen
    hcompC hcomp₀ (fun k hk i => hk.1 i (Set.mem_univ i))
  have hμB : μ.restrict B = volume.restrict B := Measure.restrict_restrict_of_subset (subset_refl B)
  have hμK : μ.restrict K = volume.restrict K := Measure.restrict_restrict_of_subset hKB
  have hfar : ∀ᵐ k ∂μ.restrict (B \ K), b ≤ q k :=
    (ae_restrict_mem hcompC.measurableSet).mono hbq
  have hl : Measurable l := measurable_const.mul hm
  have hu : Measurable u := measurable_const.mul hm
  let M := if 1 < γ then ((s : ℝ) * b⁻¹ ^ (s + 1)) * μ.real (B \ K)
    else b⁻¹ ^ s * μ.real (B \ K)
  have hineq (E : ℝ) :
      (∫ k in K, F E (u k)) ≤ (∫ k in B, F E (q k)) ∧
      (∫ k in B, F E (q k)) ≤ (∫ k in K, F E (l k)) + M * err E := by
    have hτ := Real.exp_pos (-E)
    have hloc' : ∀ᵐ k ∂μ.restrict K, 0 < l k ∧ l k ≤ q k ∧ q k ≤ u k := hμK.symm ▸ hloc
    by_cases hγ : 1 < γ
    · have hqI : IntegrableOn (fun k => (q k)⁻¹ ^ s) B μ := by
        change Integrable (fun k => (q k)⁻¹ ^ s) (μ.restrict B)
        rw [hμB, ← lintegral_ofReal_ne_top_iff_integrable]
        · exact (critical_radian_lintegral_ne_top_iff hd hp hp₀ hp₁ heven hgen hv hdim h).mpr hγ
        · exact (show Measurable (fun k => (q k)⁻¹ ^ s) by fun_prop).aestronglyMeasurable
        · exact ae_of_all _ fun k => pow_nonneg (inv_nonneg.mpr (hq₀ k)) _
      have hlI : IntegrableOn (fun k => (l k)⁻¹ ^ s) K μ := by
        change Integrable (fun k => (l k)⁻¹ ^ s) (μ.restrict K)
        rw [hμK]
        have hi := (critical_radial_power_integrable_iff hd (γ := γ) hu₀).mpr hγ
        refine (hi.const_mul (vLower⁻¹ ^ s)).congr ?_
        filter_upwards [ae_restrict_mem hK.measurableSet,
          ae_restrict_of_ae (volume.ae_ne 0)] with k hk hk₀
        have hr₀ : 0 < r k := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hk₀)
        have hr₁ : r k < 1 := hk.trans (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₀))
        change vLower⁻¹ ^ s * (r k ^ (-(d : ℝ)) * (Real.log (r k)⁻¹) ^ (-γ)) = (l k)⁻¹ ^ s
        rw [← critical_radial_power_eq (β := β) hr₀ hr₁ hdim]
        change vLower⁻¹ ^ s * (m k)⁻¹ ^ s = (vLower * m k)⁻¹ ^ s
        exact (congrArg (fun x : ℝ => x ^ s) (mul_inv vLower (m k))).trans
          (mul_pow _ _ _) |>.symm
      have hie := resolvent_deficit_integral_local_comparison μ hBM hK.measurableSet hKB
        hq.measurable hl hu hloc' hb hτ hfar s hqI hlI
      simp only [F, M, err, hγ, ite_true, hμK, hμB] at hie ⊢
      have herr : ((s : ℝ) * Real.exp (-E) * b⁻¹ ^ (s + 1)) * μ.real (B \ K) =
          ((s : ℝ) * b⁻¹ ^ (s + 1) * μ.real (B \ K)) * Real.exp (-E) := by ring
      rwa [herr] at hie
    · have hie := resolvent_integral_local_comparison μ hBM hK.measurableSet hKB
        hq.measurable hl hu (ae_of_all _ hq₀) hloc' hb hτ hfar s
      simpa only [F, M, err, hγ, ite_false, mul_one, hμK, hμB] using hie
  let L := fun E => (∫ k in K, F E (u k)) / H E
  let U := fun E => (∫ k in K, F E (l k)) / H E + M * (err E / H E)
  refine ⟨L, U, ?_, ?_, ?_⟩
  · filter_upwards [hH.1] with E hE
    have hi := hineq E
    refine ⟨div_le_div_of_nonneg_right hi.1 hE.le, ?_⟩
    change _ ≤ _ / H E + M * (err E / H E)
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hi.2 hE.le
  · exact hlow u₀ ((le_max_left _ _).trans (le_max_right _ _))
  · have hupp' := hupp u₀ ((le_max_right _ _).trans (le_max_right _ _))
    have herr := hH.2.const_mul M
    simpa only [mul_zero, add_zero] using hupp'.add herr

private theorem log_killing_normalization_equivalent (α γ : ℝ) :
    let H := fun E : ℝ => if γ = 1 then Real.log E
      else (α ^ (γ - 1) / |1 - γ|) * E ^ (1 - γ)
    (fun t : ℝ => H (Real.log (t / (1 - t)))) ~[𝓝[<] 1]
      (fun t : ℝ => H (Real.log ((1 - t)⁻¹))) := by
  intro H
  let e := fun t : ℝ => Real.log ((1 - t)⁻¹)
  let E := fun t : ℝ => Real.log (t / (1 - t))
  obtain ⟨he, _, hscale⟩ := log_killing_scale_equivalent
  by_cases hγ : γ = 1
  · simpa only [H, hγ, ite_true] using hscale.log he
  · have hclip : e =ᶠ[𝓝[<] 1] fun t => max (e t) 0 :=
      (he.eventually_ge_atTop 0).mono fun t ht => (max_eq_left ht).symm
    have hclip₀ : 0 ≤ (fun t => max (e t) 0) := fun _ => le_max_right _ _
    have hpower := (hscale.congr_right hclip).rpow (r := 1 - γ) hclip₀
    have hpower' := hpower.congr_right (hclip.symm.mono fun t ht =>
      congrArg (fun x : ℝ => x ^ (1 - γ)) ht)
    change (fun t => (E t) ^ (1 - γ)) ~[𝓝[<] 1] (fun t => (e t) ^ (1 - γ)) at hpower'
    have hm := (IsEquivalent.refl (u := fun _ : ℝ => α ^ (γ - 1) / |1 - γ|)).mul hpower'
    simp only [H, hγ, ite_false]
    exact hm

private theorem inverse_killing_power_error (s : ℕ) {α γ : ℝ}
    (hα : 0 < α) (hγ : 1 < γ) :
    let H := fun E : ℝ => if γ = 1 then Real.log E
      else (α ^ (γ - 1) / |1 - γ|) * E ^ (1 - γ)
    Tendsto (fun t : ℝ => (t⁻¹ ^ s - 1) / H (Real.log (t / (1 - t)))) (𝓝[<] 1) (𝓝 0) := by
  intro H
  let E := fun t : ℝ => Real.log (t / (1 - t))
  let l := 𝓝[<] (1 : ℝ)
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht₀ := ht.eventually_const_lt zero_lt_one
  have ht₁ : ∀ᶠ t : ℝ in l, t < 1 := self_mem_nhdsWithin
  have hE := log_killing_scale_equivalent.2.1
  have hInv : Tendsto (fun t : ℝ => t⁻¹ ^ s) l (𝓝 1) := by
    simpa only [inv_one, one_pow] using (ht.inv₀ one_ne_zero).pow s
  have hH := log_killing_normalization (γ := γ) hα
  have hsmall : Tendsto (fun t => Real.exp (-E t) / H (E t)) l (𝓝 0) := by
    have hh := hH.2.comp hE
    change Tendsto (fun t => (if 1 < γ then Real.exp (-E t) else 1) / H (E t)) l (𝓝 0) at hh
    simpa only [hγ, ite_true] using hh
  have hbound : Tendsto (fun t : ℝ => t⁻¹ ^ s * (s : ℝ) * (Real.exp (-E t) / H (E t)))
      l (𝓝 0) := by
    simpa only [mul_zero] using (hInv.mul_const (s : ℝ)).mul hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · filter_upwards [ht₀, ht₁, hE.eventually hH.1] with t ht₀ ht₁ hHE
    exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (one_le_inv₀ ht₀ |>.mpr ht₁.le))) hHE.le
  · filter_upwards [ht₀, ht₁, hE.eventually hH.1] with t ht₀ ht₁ hHE
    have hτ : Real.exp (-E t) = (1 - t) / t := by
      dsimp only [E]
      rw [Real.exp_neg, Real.exp_log (div_pos ht₀ (sub_pos.mpr ht₁)), inv_div]
    have hτt : (1 + Real.exp (-E t))⁻¹ = t := by
      have htau : 1 + Real.exp (-E t) = t⁻¹ := by
        rw [hτ]
        calc
          1 + (1 - t) / t = t / t + (1 - t) / t := by rw [div_self ht₀.ne']
          _ = 1 / t := by rw [← add_div, add_sub_cancel]
          _ = t⁻¹ := one_div _
      rw [htau, inv_inv]
    have hcut := (power_resolvent_cutoff_bounds (Real.exp_pos (-E t)).le s).2.2.1
    rw [hτt] at hcut
    have hmul := mul_le_mul_of_nonneg_left hcut (pow_nonneg (inv_nonneg.mpr ht₀.le) s)
    rw [mul_sub, mul_one, ← mul_pow, inv_mul_cancel₀ ht₀.ne', one_pow, ← mul_assoc] at hmul
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul hHE.le

private theorem killed_log_diagram_normalized_limit {d s : ℕ} (hd : 0 < d)
    {p : (Fin d → ℤ) → ℝ} (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤)
    {α β v : ℝ} (hα : 0 < α) (hv : 0 < v) (hdim : (d : ℝ) = α * s) (hs : 0 < s)
    (h : (fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re) ~[𝓝[≠] 0]
      (fun k => v * ‖WithLp.toLp 2 k‖ ^ α * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ β)) :
    let γ := β * s
    let H := fun E : ℝ => if γ = 1 then Real.log E
      else (α ^ (γ - 1) / |1 - γ|) * E ^ (1 - γ)
    let D (t : ℝ) := (latticeConvolutionPow (fun x => ∑' n, (t : ℂ) ^ n *
      latticeConvolutionPow (fun y => (p y : ℂ)) n x) s 0).re
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ g x => ∑' y, g y * ENNReal.ofReal (p (x - y)))
    let G := fun x => ∑' n, P n x
    let Dcrit := (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ g x => ∑' y, g y * G (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) 0
    Tendsto (fun t : ℝ => (if 1 < γ then Dcrit.toReal - D t else D t) /
        H (Real.log (t / (1 - t)))) (𝓝[<] 1)
      (𝓝 ((2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) /
        ((2 * Real.pi) ^ d * v ^ s))) := by
  intro γ H D P G Dcrit
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let l := 𝓝[<] (1 : ℝ)
  let q := fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi)
  let E := fun t : ℝ => Real.log (t / (1 - t))
  let a := ((2 * Real.pi) ^ d)⁻¹
  let C := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hT₀ := ht.eventually_const_lt zero_lt_one
  have hT₁ : ∀ᶠ t : ℝ in l, t < 1 := self_mem_nhdsWithin
  have hInv : Tendsto (fun t : ℝ => t⁻¹ ^ s * a) l (𝓝 a) := by
    simpa only [inv_one, one_pow, one_mul] using ((ht.inv₀ one_ne_zero).pow s).mul_const a
  have hE := log_killing_scale_equivalent.2.1
  have hnorm := radian_log_boundary_normalized_limit hd hp hp₀ hp₁ heven hgen hα hv hdim hs h
  have hlim := hInv.mul (hnorm.comp hE)
  have hac : a * (C * v⁻¹ ^ s) = C / ((2 * Real.pi) ^ d * v ^ s) := by
    simp only [a, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  rw [hac] at hlim
  change Tendsto _ l (𝓝 (C / ((2 * Real.pi) ^ d * v ^ s)))
  by_cases hγ : 1 < γ
  · have hnonneg : ∀ k, 0 ≤ (q k)⁻¹ ^ s := fun k =>
      pow_nonneg (inv_nonneg.mpr (lattice_fourier_radian_defect_nonneg hp hp₀ hp₁ k)) s
    have hnorm : Summable fun x => ‖(p x : ℂ)‖ := by simpa only [Complex.norm_real] using hp.norm
    have hq : Continuous q := continuous_const.sub (Complex.continuous_re.comp
      (continuous_latticeFourierRadians hnorm))
    have hmeas : Measurable fun k => (q k)⁻¹ ^ s := by fun_prop
    have hqI : IntegrableOn (fun k => (q k)⁻¹ ^ s) B := by
      rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
        (ae_of_all _ hnonneg)]
      exact (critical_radian_lintegral_ne_top_iff hd hp hp₀ hp₁ heven hgen hv hdim h).mpr hγ
    have hCrit : Dcrit.toReal = a * ∫ k in B, (q k)⁻¹ ^ s := by
      have hC := critical_diagram_eq_radian_lintegral hd hp hp₀ hp₁ heven hgen s
      change Dcrit = ENNReal.ofReal a * ∫⁻ k in B, ENNReal.ofReal ((q k)⁻¹ ^ s) at hC
      rw [hC, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hmeas.aestronglyMeasurable]
    have hqpos : ∀ᵐ k ∂volume.restrict B, 0 < q k := by
      have hBM : MeasurableSet B := (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
      filter_upwards [ae_restrict_mem hBM, ae_restrict_of_ae (volume.ae_ne 0)] with k hk hk₀
      exact lattice_fourier_radian_defect_pos hp hp₀ hp₁ heven hgen
        (fun i => hk i (Set.mem_univ i)) hk₀
    have hshift (t : ℝ) : IntegrableOn (fun k => (Real.exp (-E t) + q k)⁻¹ ^ s) B := by
      have hm : Measurable (fun k => (Real.exp (-E t) + q k)⁻¹ ^ s) := by fun_prop
      apply hqI.mono' hm.aestronglyMeasurable
      filter_upwards [hqpos] with k hk
      have hτ := Real.exp_pos (-E t)
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Real.exp (-E t) + q k)⁻¹ ^ s)]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hk (le_add_of_nonneg_left hτ.le)) _
    have herr := (inverse_killing_power_error s hα hγ).mul_const (-Dcrit.toReal)
    have hfull := hlim.add herr
    rw [zero_mul, add_zero] at hfull
    apply hfull.congr'
    filter_upwards [hT₀, hT₁] with t ht₀ ht₁
    simp only [Function.comp_apply, hγ, ite_true, γ] at *
    have hkill := killed_diagram_eq_exponential_integral hp hp₀ hp₁ heven ht₀ ht₁ s
    change D t = (t⁻¹ ^ s * a) * ∫ k in B, (Real.exp (-E t) + q k)⁻¹ ^ s at hkill
    change (t⁻¹ ^ s * a) * ((∫ k in B, (q k)⁻¹ ^ s -
        (Real.exp (-E t) + q k)⁻¹ ^ s) / H (E t)) +
        (t⁻¹ ^ s - 1) / H (E t) * (-Dcrit.toReal) = (Dcrit.toReal - D t) / H (E t)
    rw [integral_sub hqI (hshift t), hkill, hCrit]
    ring
  · apply hlim.congr'
    filter_upwards [hT₀, hT₁] with t ht₀ ht₁
    have hkill := killed_diagram_eq_exponential_integral hp hp₀ hp₁ heven ht₀ ht₁ s
    change D t = (t⁻¹ ^ s * a) * ∫ k in B, (Real.exp (-E t) + q k)⁻¹ ^ s at hkill
    change (t⁻¹ ^ s * a) * ((∫ k in B, if 1 < γ then (q k)⁻¹ ^ s -
        (Real.exp (-E t) + q k)⁻¹ ^ s else (Real.exp (-E t) + q k)⁻¹ ^ s) / H (E t)) =
        (if 1 < γ then Dcrit.toReal - D t else D t) / H (E t)
    simp only [hγ, ite_false, hkill, mul_div_assoc]

/-- At the critical dimension `d = α * s`, the logarithmic correction to the
Fourier defect determines whether the killed diagram diverges or approaches
a finite critical diagram. The latter is defined by nonnegative spatial
sums, and the asymptotic deficit uses its real value. -/
theorem killed_diagram_log_boundary_asymptotics {d s : ℕ} (hd : 0 < d)
    {p : (Fin d → ℤ) → ℝ} (hp : Summable p) (hp₀ : 0 ≤ p) (hp₁ : ∑' x, p x = 1)
    (heven : Function.Even p) (hgen : AddSubgroup.closure {x | 0 < p x} = ⊤)
    {α β v : ℝ} (hα : 0 < α) (_hα₂ : α ≤ 2) (hv : 0 < v)
    (hdim : (d : ℝ) = α * s) (hs : 0 < s)
    (h : (fun k => 1 - (latticeFourierRadians (fun x => (p x : ℂ)) k).re) ~[𝓝[≠] 0]
      (fun k => v * ‖WithLp.toLp 2 k‖ ^ α * (Real.log ‖WithLp.toLp 2 k‖⁻¹) ^ β)) :
    let γ := β * s
    let A := (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) /
      ((2 * Real.pi) ^ d * v ^ s)
    let e := fun t : ℝ => Real.log ((1 - t)⁻¹)
    let D (t : ℝ) := (latticeConvolutionPow (fun x => ∑' n, (t : ℂ) ^ n *
      latticeConvolutionPow (fun y => (p y : ℂ)) n x) s 0).re
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ g x => ∑' y, g y * ENNReal.ofReal (p (x - y)))
    let G := fun x => ∑' n, P n x
    let Dcrit := (Nat.rec (fun x => if x = 0 then 1 else 0)
      (fun _ g x => ∑' y, g y * G (x - y)) s : (Fin d → ℤ) → ℝ≥0∞) 0
    (Dcrit ≠ ⊤ ↔ 1 < γ) ∧
      (γ < 1 → D ~[𝓝[<] 1] (fun t => A * (α ^ (γ - 1) / (1 - γ)) * (e t) ^ (1 - γ))) ∧
      (γ = 1 → D ~[𝓝[<] 1] (fun t => A * Real.log (e t))) ∧
      (1 < γ → (fun t => Dcrit.toReal - D t) ~[𝓝[<] 1]
        (fun t => A * (α ^ (γ - 1) / (γ - 1)) * (e t) ^ (1 - γ))) := by
  intro γ A e D P G Dcrit
  let H := fun E : ℝ => if γ = 1 then Real.log E
    else (α ^ (γ - 1) / |1 - γ|) * E ^ (1 - γ)
  let E := fun t : ℝ => Real.log (t / (1 - t))
  let F := fun t : ℝ => if 1 < γ then Dcrit.toReal - D t else D t
  let l := 𝓝[<] (1 : ℝ)
  have hA : 0 < A := by
    dsimp only [A]
    exact div_pos (div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))) (by positivity)
  have hlim : Tendsto (fun t => F t / H (E t)) l (𝓝 A) :=
    killed_log_diagram_normalized_limit hd hp hp₀ hp₁ heven hgen hα hv hdim hs h
  have hH := log_killing_normalization (γ := γ) hα
  have hNE : ∀ᶠ t in l, A * H (E t) ≠ 0 :=
    (log_killing_scale_equivalent.2.1.eventually hH.1).mono
      fun _ ht => (mul_pos hA ht).ne'
  have hfirst : F ~[l] (fun t => A * H (E t)) := by
    rw [isEquivalent_iff_tendsto_one hNE]
    have ht := hlim.div_const A
    rw [div_self hA.ne'] at ht
    apply ht.congr
    intro t
    change F t / H (E t) / A = F t / (A * H (E t))
    rw [div_div, mul_comm (H (E t)) A]
  have hscale : (fun t => A * H (E t)) ~[l] (fun t => A * H (e t)) :=
    (IsEquivalent.refl (u := fun _ : ℝ => A)).mul (log_killing_normalization_equivalent α γ)
  have hfull := hfirst.trans hscale
  refine ⟨critical_diagram_ne_top_iff_log_power hd hp hp₀ hp₁ heven hgen hv hdim h, ?_, ?_, ?_⟩
  · intro hγ
    simpa only [F, H, not_lt_of_ge hγ.le, hγ.ne, ite_false, abs_of_pos (sub_pos.mpr hγ),
      mul_assoc] using hfull
  · intro hγ
    simpa only [F, H, hγ, lt_irrefl, ite_true, ite_false] using hfull
  · intro hγ
    simpa only [F, H, hγ, hγ.ne', ite_true, ite_false, abs_of_neg (sub_neg.mpr hγ),
      neg_sub, mul_assoc] using hfull

end PercLib.Analysis
