/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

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

end PercLib.Analysis
