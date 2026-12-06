/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeFourier.Basic
public import PercLib.Analysis.LatticePowerSums
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian tests for positive lattice Fourier coefficients

The Gaussian window has a nonnegative periodized Fourier kernel. The spatial
comparison needs only the positivity of the coefficient sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Finset Filter
open scoped Topology BigOperators Asymptotics ENNReal

namespace PercLib.Analysis

private theorem summable_shifted_gaussian (c θ : ℝ) (hc : 0 < c) :
    Summable fun j : ℤ => Real.exp (-c * ((j : ℝ) + θ) ^ 2) := by
  let f (x : ℝ) := Complex.exp (-(c : ℂ) * (x : ℂ) ^ 2 +
    (-2 * (c : ℂ) * (θ : ℂ)) * (x : ℂ))
  have hO : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    apply (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact ?_ _ (-2)).isBigO
    simpa using hc
  have hs : Summable (fun j : ℤ => f j) := summable_of_isBigO (Real.summable_abs_int_rpow
    (show (1 : ℝ) < 2 by norm_num)) (hO.comp_tendsto Int.tendsto_coe_cofinite)
  have hnorm (j : ℤ) : ‖f j‖ * Real.exp (-c * θ ^ 2) =
      Real.exp (-c * ((j : ℝ) + θ) ^ 2) := by
    dsimp only [f]
    have he : (-(c : ℂ) * ((j : ℝ) : ℂ) ^ 2 + -2 * (c : ℂ) * (θ : ℂ) *
        ((j : ℝ) : ℂ)) = ((-c * (j : ℝ) ^ 2 - 2 * c * θ * (j : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, Complex.norm_exp, Complex.ofReal_re, ← Real.exp_add]
    congr 1
    ring
  exact (hs.norm.mul_right _).congr hnorm

private theorem gaussian_fourier_circle (R : ℝ) (hR : 0 < R) (u : ℝ) :
    (∑' j : ℤ, (Real.exp (-Real.pi / R ^ 2 * (j : ℝ) ^ 2) : ℂ) *
      fourier (-j) (u : UnitAddCircle)) =
      (R * ∑' j : ℤ, Real.exp (-Real.pi * R ^ 2 * ((j : ℝ) + u) ^ 2) : ℝ) := by
  let a : ℝ := (R ^ 2)⁻¹
  have ha : 0 < a := inv_pos.mpr (pow_pos hR _)
  have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha)
    (-(u : ℂ) * Complex.I)
  have h₁ (j : ℤ) :
      (Real.exp (-Real.pi / R ^ 2 * (j : ℝ) ^ 2) : ℂ) *
        fourier (-j) (u : UnitAddCircle) =
      Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (j : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (-(u : ℂ) * Complex.I) * j) := by
    rw [fourier_coe_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [a]
    push_cast
    ring
  have h₂ (j : ℤ) :
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) *
        ((j : ℂ) + Complex.I * (-(u : ℂ) * Complex.I)) ^ 2) =
        (Real.exp (-Real.pi * R ^ 2 * ((j : ℝ) + u) ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have he : Complex.I * (-(u : ℂ) * Complex.I) = (u : ℂ) := by
      calc
        _ = -(u : ℂ) * Complex.I ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [he]
    dsimp [a]
    push_cast
    rw [div_inv_eq_mul]
  have hroot : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = (R : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow ha.le, ← Complex.ofReal_div]
    congr 1
    rw [one_div, ← Real.sqrt_eq_rpow, show a = (R⁻¹) ^ 2 by simp [a, inv_pow],
      Real.sqrt_sq (inv_nonneg.mpr hR.le), inv_inv]
  simp_rw [h₁]
  rw [h, hroot]
  simp_rw [h₂, ← Complex.ofReal_tsum, ← Complex.ofReal_mul]

private theorem gaussian_weight_summable {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Summable fun x : Fin d → ℤ => ∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2) := by
  let g (x : ℤ) := Real.exp (-Real.pi / R ^ 2 * (x : ℝ) ^ 2)
  have hg : Summable g := by
    simpa only [g, add_zero, neg_div] using
      summable_shifted_gaussian (Real.pi / R ^ 2) 0 (div_pos Real.pi_pos (pow_pos hR _))
  change Summable fun x : Fin d → ℤ => ∏ i, g (x i)
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
      rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).summable_iff]
      change Summable fun p : ℤ × (Fin d → ℤ) =>
        ∏ i, g ((Fin.consEquiv (fun _ : Fin (d + 1) => ℤ) p) i)
      simpa only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using
        hg.mul_of_nonneg ih (fun _ => Real.exp_nonneg _) (fun _ => prod_nonneg fun _ _ =>
          Real.exp_nonneg _)

private theorem tsum_prod_fin_gaussian {d : ℕ} {R : ℝ} (hR : 0 < R) (θ : UnitAddTorus (Fin d)) :
    latticeFourier (fun x => ((∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2) : ℝ) : ℂ)) θ =
      ∏ i, ∑' j : ℤ, (Real.exp (-Real.pi / R ^ 2 * (j : ℝ) ^ 2) : ℂ) * fourier j (θ i) := by
  let g (t : UnitAddCircle) (j : ℤ) := (Real.exp (-Real.pi / R ^ 2 * (j : ℝ) ^ 2) : ℂ) *
    fourier j t
  have hg {n : ℕ} (θ : UnitAddTorus (Fin n)) :
      Summable fun x : Fin n → ℤ => ‖∏ i, g (θ i) (x i)‖ := by
    simpa only [g, norm_prod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      TauCeti.norm_fourier_apply, mul_one] using gaussian_weight_summable (d := n) hR
  simp only [latticeFourier, mFourier, ContinuousMap.coe_mk, smul_eq_mul, Complex.ofReal_prod,
    ← prod_mul_distrib]
  change (∑' x : Fin d → ℤ, ∏ i, g (θ i) (x i)) = ∏ i, ∑' j, g (θ i) j
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).tsum_eq]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hs := (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).summable_iff.mpr (hg θ)
      have hprod : Summable fun p : ℤ × (Fin d → ℤ) =>
          g (θ 0) p.1 * ∏ i, g (θ i.succ) (p.2 i) := by
        apply Summable.of_norm
        change Summable (fun p : ℤ × (Fin d → ℤ) =>
          ‖∏ i, g (θ i) ((Fin.consEquiv (fun _ : Fin (d + 1) => ℤ) p) i)‖) at hs
        simpa only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using hs
      have hslice : Summable fun x : Fin d → ℤ => ∏ i, g (θ i.succ) (x i) :=
        (hg (fun i : Fin d => θ i.succ)).of_norm
      rw [hprod.tsum_prod' (fun j => hslice.mul_left (g (θ 0) j))]
      change (∑' j : ℤ, ∑' x : Fin d → ℤ, g (θ 0) j * ∏ i, g (θ i.succ) (x i)) = _
      simp_rw [tsum_mul_left, ih (fun i : Fin d => θ i.succ)]
      exact tsum_mul_right


/-- The Gaussian test has a positive periodized kernel in unit-period coordinates. -/
theorem lattice_fourier_gaussian_periodized {d : ℕ} {R : ℝ} (hR : 0 < R) (u : Fin d → ℝ) :
    let w := fun x : Fin d → ℤ => ∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)
    let θ : UnitAddTorus (Fin d) := fun i => u i
    latticeFourier (fun x => ((w x : ℝ) : ℂ)) θ =
      (∏ i, (R * ∑' j : ℤ,
        Real.exp (-Real.pi * R ^ 2 * ((j : ℝ) + u i) ^ 2)) : ℝ) := by
  intro w θ
  rw [tsum_prod_fin_gaussian hR, Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [← gaussian_fourier_circle R hR (u i)]
  rw [← (Equiv.neg ℤ).tsum_eq]
  simp [θ]

/-- The Gaussian-smoothed spatial mass is an actual integral against the lattice transform.
The inverse coefficient convention is (mFourier(-x)). Evenness of the Gaussian reconciles
the signs. -/
theorem integral_lattice_gaussian_mul_density {d : ℕ} {R : ℝ} (hR : 0 < R)
    (ρ : UnitAddTorus (Fin d) → ℝ) (hρ : Integrable ρ) (a : (Fin d → ℤ) → ℝ)
    (ha : ∀ x, mFourierCoeff (fun k => (ρ k : ℂ)) x = (a x : ℂ)) :
    let w := fun x : Fin d → ℤ => ∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)
    (Summable fun x => w x * a x) ∧
      ((∑' x, w x * a x : ℝ) : ℂ) =
        ∫ θ, latticeFourier (fun x => (w x : ℂ)) θ * (ρ θ : ℂ) := by
  intro w
  let H (x : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) := (w x : ℂ) *
    mFourier (-x) θ * (ρ θ : ℂ)
  have hw (x : Fin d → ℤ) : 0 ≤ w x := prod_nonneg fun _ _ => Real.exp_nonneg _
  have hws : Summable w := gaussian_weight_summable hR
  have hHabs (x : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) : ‖H x θ‖ = w x * ‖ρ θ‖ := by
    simp only [H, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x),
      norm_mFourier_apply, mul_one]
  have hm (x : Fin d → ℤ) : AEStronglyMeasurable (H x) volume := by
    exact (((mFourier (-x)).continuous.aestronglyMeasurable.const_mul (w x : ℂ)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.aestronglyMeasurable))
  have hnorm : Summable fun x => ∫ θ, ‖H x θ‖ := by
    simp_rw [hHabs, integral_const_mul]
    exact hws.mul_right _
  have hInt (x : Fin d → ℤ) : (∫ θ, H x θ) = ((w x * a x : ℝ) : ℂ) := by
    simp only [H, mul_assoc, integral_const_mul, Complex.ofReal_mul]
    rw [← ha x, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    rfl
  have hbound (x : Fin d → ℤ) : ‖w x * a x‖ ≤ ∫ θ, ‖H x θ‖ := by
    rw [← Complex.norm_real, ← hInt]
    exact norm_integral_le_integral_norm _
  have hr : Summable fun x => w x * a x :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hnorm).of_norm
  refine ⟨hr, ?_⟩
  rw [Complex.ofReal_tsum]
  simp_rw [← hInt]
  have hHInt (x : Fin d → ℤ) : Integrable (H x) :=
    (hρ.norm.const_mul (w x)).mono' (hm x) (Eventually.of_forall fun θ => (hHabs x θ).le)
  rw [(hasSum_integral_of_summable_integral_norm hHInt hnorm).tsum_eq]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  simp only [H, ← tsum_mul_right, latticeFourier, smul_eq_mul]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  have hwneg (x : Fin d → ℤ) : w (-x) = w x := by
    simp [w, Pi.neg_apply]
  simp [hwneg]

private theorem lattice_gaussian_weight_eq {d : ℕ} (R : ℝ) (x : Fin d → ℤ) :
    (∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)) =
      Real.exp (-Real.pi / R ^ 2 * ∑ i, (x i : ℝ) ^ 2) := by
  rw [← Real.exp_sum, mul_sum]

/-- Compare Gaussian smoothing and hard box truncation. The tail estimate
uses a second Gaussian with twice the smoothing radius. -/
theorem gaussian_box_mass_comparison {d : ℕ} (a : (Fin d → ℤ) → ℝ) (ha : 0 ≤ a)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hs : ∀ t > 0, Summable fun x => (∏ i, Real.exp (-Real.pi / t ^ 2 * (x i : ℝ) ^ 2)) * a x) :
    let A := ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x
    let S := fun t : ℝ => ∑' x, (∏ i, Real.exp (-Real.pi / t ^ 2 * (x i : ℝ) ^ 2)) * a x
    A ≤ Real.exp (Real.pi * d) * S R ∧
      S r ≤ A + Real.exp (-3 * Real.pi / 4 * (R / r) ^ 2) * S (2 * r) := by
  classical
  intro A S
  let B : Finset (Fin d → ℤ) := Icc (fun _ => -⌊R⌋) (fun _ => ⌊R⌋)
  let w := fun (t : ℝ) (x : Fin d → ℤ) => (∏ i, Real.exp (-Real.pi / t ^ 2 * (x i : ℝ) ^ 2))
  have hw (t : ℝ) (x : Fin d → ℤ) : 0 ≤ w t x := prod_nonneg fun _ _ => Real.exp_nonneg _
  have hw₁ (t : ℝ) (x : Fin d → ℤ) : w t x ≤ 1 := by
    simp only [w, lattice_gaussian_weight_eq]
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg t)) (sum_nonneg fun i _ => sq_nonneg (x i : ℝ))
  have hup (x : Fin d → ℤ) (hx : x ∈ B) : 1 ≤ Real.exp (Real.pi * d) * w R x := by
    have hb (i : Fin d) := mem_lattice_box_iff.mp hx i
    have hh : (∑ i, (x i : ℝ) ^ 2) ≤ d * R ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin d, R ^ 2 :=
          sum_le_sum fun i _ => by
            simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR.le).2 (hb i)
        _ = _ := by simp [nsmul_eq_mul]
    simp only [w, lattice_gaussian_weight_eq]
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have h := mul_le_mul_of_nonneg_left hh (div_nonneg Real.pi_pos.le (sq_nonneg R))
    have hh' : Real.pi / R ^ 2 * (d * R ^ 2) = Real.pi * d := by
      field_simp
    rw [hh'] at h
    rw [neg_div, neg_mul]
    linarith
  have htail (x : Fin d → ℤ) (hx : x ∉ B) :
      w r x ≤ Real.exp (-3 * Real.pi / 4 * (R / r) ^ 2) * w (2 * r) x := by
    have hnot : ¬ ∀ i : Fin d, |(x i : ℝ)| ≤ R := fun h => hx (mem_lattice_box_iff.mpr h)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    have hRi : R < |(x i : ℝ)| := lt_of_not_ge hi
    have hq : R ^ 2 ≤ ∑ j, (x j : ℝ) ^ 2 := by
      calc
        _ ≤ (x i : ℝ) ^ 2 := by
          simpa only [sq_abs] using (sq_le_sq₀ hR.le (abs_nonneg _)).2 hRi.le
        _ ≤ _ := single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (mem_univ i)
    simp only [w, lattice_gaussian_weight_eq]
    rw [← Real.exp_add, Real.exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ 3 * Real.pi / (4 * r ^ 2) by positivity)
    rw [div_pow, mul_pow]
    field_simp at hh ⊢
    nlinarith only [hh]
  let c := Real.exp (-3 * Real.pi / 4 * (R / r) ^ 2)
  have hB : Summable fun x => if x ∈ B then a x else 0 := by
    apply summable_of_hasFiniteSupport
    exact B.finite_toSet.subset fun x hx => by
      by_contra hn
      exact hx (ite_eq_right hn)
  have hBt : (∑' x, if x ∈ B then a x else 0) = A := by
    rw [tsum_eq_sum (s := B)]
    · exact sum_congr rfl fun x hx => ite_eq_left hx
    · intro x hx
      exact ite_eq_right hx
  constructor
  · change (∑ x ∈ B, a x) ≤ _
    calc
      _ ≤ ∑ x ∈ B, Real.exp (Real.pi * d) * (w R x * a x) := by
        refine sum_le_sum fun x hx => ?_
        rw [← mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hup x hx) (ha x)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((hs R hR).sum_le_tsum B fun x _ =>
          mul_nonneg (hw R x) (ha x)) (Real.exp_nonneg _)
  · change S r ≤ A + c * S (2 * r)
    have htwo : Summable fun x => w (2 * r) x * a x := hs _ (by positivity)
    rw [← hBt, ← htwo.tsum_mul_left c, ← hB.tsum_add (htwo.mul_left c)]
    apply (hs r hr).tsum_le_tsum _ (hB.add (htwo.mul_left c))
    intro x
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
      have h := mul_le_mul_of_nonneg_right (hw₁ r x) (ha x)
      rw [one_mul] at h
      exact h.trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (hw _ _) (ha x))))
    · rw [ite_eq_right hx, zero_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (htail x hx) (ha x)

private theorem abs_le_abs_int_add {u : ℝ} (hu : |u| ≤ 1 / 2) (j : ℤ) :
    |u| ≤ |(j : ℝ) + u| := by
  by_cases h : j = 0
  · simp [h]
  have hj : (1 : ℝ) ≤ |(j : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |j| from Int.one_le_abs h)
  have ht : |(j : ℝ)| ≤ |(j : ℝ) + u| + |u| := by
    simpa only [add_neg_cancel_right, abs_neg] using
      (abs_add_le ((j : ℝ) + u) (-u))
  linarith

private theorem half_abs_int_le_abs_int_add {u : ℝ} (hu : |u| ≤ 1 / 2) (j : ℤ) :
    |(j : ℝ)| / 2 ≤ |(j : ℝ) + u| := by
  by_cases h : j = 0
  · simp [h]
  have hj : (1 : ℝ) ≤ |(j : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |j| from Int.one_le_abs h)
  have ht : |(j : ℝ)| ≤ |(j : ℝ) + u| + |u| := by
    simpa only [add_neg_cancel_right, abs_neg] using
      (abs_add_le ((j : ℝ) + u) (-u))
  linarith

private theorem periodized_gaussian_bounds {R u : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ 1 / 2) :
    let g := ∑' j : ℤ, Real.exp (-Real.pi * R ^ 2 * ((j : ℝ) + u) ^ 2)
    let C := ∑' j : ℤ, Real.exp (-(Real.pi / 8) * (j : ℝ) ^ 2)
    Real.exp (-Real.pi * R ^ 2 * u ^ 2) ≤ g ∧
      g ≤ C * Real.exp (-(Real.pi / 2) * R ^ 2 * u ^ 2) := by
  intro g C
  have hRs : 1 ≤ R ^ 2 := by nlinarith
  have hsum : Summable fun j : ℤ => Real.exp (-Real.pi * R ^ 2 * ((j : ℝ) + u) ^ 2) := by
    simpa only [neg_mul] using summable_shifted_gaussian (Real.pi * R ^ 2) u (by positivity)
  have hC : Summable fun j : ℤ => Real.exp (-(Real.pi / 8) * (j : ℝ) ^ 2) := by
    simpa only [add_zero] using summable_shifted_gaussian (Real.pi / 8) 0 (by positivity)
  refine ⟨?_, ?_⟩
  · simpa [g] using hsum.le_tsum 0 (fun j _ => Real.exp_nonneg _)
  · rw [← hC.tsum_mul_right]
    apply hsum.tsum_le_tsum _ (hC.mul_right _)
    intro j
    rw [← Real.exp_add, Real.exp_le_exp]
    have huSq : u ^ 2 ≤ ((j : ℝ) + u) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2
        (abs_le_abs_int_add hu j)
    have hjSq : ((j : ℝ) / 2) ^ 2 ≤ ((j : ℝ) + u) ^ 2 := by
      have h := (sq_le_sq₀ (show 0 ≤ |(j : ℝ)| / 2 by positivity) (abs_nonneg _)).2
        (half_abs_int_le_abs_int_add hu j)
      simpa only [div_pow, sq_abs] using h
    have h₁ := mul_le_mul_of_nonneg_left huSq (mul_nonneg Real.pi_pos.le (sq_nonneg R))
    have h₂ := mul_le_mul_of_nonneg_left hjSq Real.pi_pos.le
    have h₃ := mul_le_mul_of_nonneg_right hRs
      (mul_nonneg Real.pi_pos.le (sq_nonneg ((j : ℝ) + u)))
    nlinarith only [h₁, h₂, h₃]

/-- Pointwise lower and upper Gaussian envelopes on a fundamental cube.
The estimates use unit-period coordinates, so (u=k/(2π)) in radians. -/
theorem lattice_fourier_gaussian_envelopes {d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (u : Fin d → ℝ) (hu : ∀ i, |u i| ≤ 1 / 2) :
    let C := ∑' j : ℤ, Real.exp (-(Real.pi / 8) * (j : ℝ) ^ 2)
    let w := fun x : Fin d → ℤ => ∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)
    let K := (latticeFourier (fun x => (w x : ℂ)) (fun i => (u i : UnitAddCircle))).re
    R ^ d * Real.exp (-Real.pi * R ^ 2 * ∑ i, u i ^ 2) ≤ K ∧
      K ≤ (R * C) ^ d * Real.exp (-(Real.pi / 2) * R ^ 2 * ∑ i, u i ^ 2) := by
  intro C w K
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have h := lattice_fourier_gaussian_periodized hR₀ u
  dsimp only at h
  dsimp only [K]
  rw [h, Complex.ofReal_re]
  have hp (c b : ℝ) : c ^ d * Real.exp (b * ∑ i, u i ^ 2) =
      ∏ i, c * Real.exp (b * u i ^ 2) := by
    rw [prod_mul_distrib, mul_sum, Real.exp_sum]
    simp
  rw [hp, hp]
  constructor
  · apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact mul_le_mul_of_nonneg_left (periodized_gaussian_bounds hR (hu i)).1 hR₀.le
  · apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg hR₀.le (tsum_nonneg fun _ => Real.exp_nonneg _)
    · intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (periodized_gaussian_bounds hR (hu i)).2 hR₀.le

/-- Two-sided power bounds for the Gaussian smoothing transfer to the hard
box of the same order of radius. -/
theorem lattice_box_mass_of_gaussian_power {d : ℕ} (a : (Fin d → ℤ) → ℝ) (ha : 0 ≤ a)
    {α : ℝ}
    (hs : ∀ t > 0, Summable fun x =>
      (∏ i, Real.exp (-Real.pi / t ^ 2 * (x i : ℝ) ^ 2)) * a x)
    (hb : ∃ c > 0, ∃ C > 0, ∀ᶠ R in atTop,
      let S := ∑' x, (∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)) * a x
      c * R ^ α ≤ S ∧ S ≤ C * R ^ α) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ R in atTop,
      let A := ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x
      c * R ^ α ≤ A ∧ A ≤ C * R ^ α := by
  obtain ⟨c, hc, C, hC, hb⟩ := hb
  let S := fun R : ℝ => ∑' x, (∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)) * a x
  have hlim : Tendsto (fun k : ℝ => Real.exp (-3 * Real.pi / 4 * k ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (3 * Real.pi / 4)
      (by positivity)).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))
    simpa only [Function.comp_def, Real.rpow_zero, one_mul, neg_div, neg_mul,
      Real.rpow_two] using h
  obtain ⟨k, hk, hkC⟩ : ∃ k : ℝ, 0 < k ∧
      Real.exp (-3 * Real.pi / 4 * k ^ 2) < c / (2 * C * (2 : ℝ) ^ α) :=
    ((eventually_gt_atTop 0).and (hlim.eventually_lt_const (by positivity))).exists
  have htail : Real.exp (-3 * Real.pi / 4 * k ^ 2) * (C * (2 : ℝ) ^ α) ≤ c / 2 := by
    have he := (lt_div_iff₀ (show 0 < 2 * C * (2 : ℝ) ^ α by positivity)).1 hkC
    linarith
  have hrLim : Tendsto (fun R : ℝ => R / k) atTop atTop := tendsto_id.atTop_div_const hk
  have h2rLim : Tendsto (fun R : ℝ => 2 * (R / k)) atTop atTop :=
    hrLim.const_mul_atTop (by norm_num)
  refine ⟨c / 2 / k ^ α, by positivity, Real.exp (Real.pi * d) * C, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb, hrLim.eventually hb,
    h2rLim.eventually hb] with R hR hSR hSr hS2r
  let r := R / k
  have hr : 0 < r := div_pos hR hk
  intro A
  have hcomp := gaussian_box_mass_comparison a ha hr hR hs
  change A ≤ Real.exp (Real.pi * d) * S R ∧
    S r ≤ A + Real.exp (-3 * Real.pi / 4 * (R / r) ^ 2) * S (2 * r) at hcomp
  refine ⟨?_, hcomp.1.trans ?_⟩
  · have hrel : R / r = k := by dsimp [r]; field_simp
    have htail' : Real.exp (-3 * Real.pi / 4 * (R / r) ^ 2) * S (2 * r) ≤
        (c / 2) * r ^ α := by
      rw [hrel]
      calc
        _ ≤ Real.exp (-3 * Real.pi / 4 * k ^ 2) * (C * (2 * r) ^ α) :=
          mul_le_mul_of_nonneg_left hS2r.2 (Real.exp_nonneg _)
        _ = (Real.exp (-3 * Real.pi / 4 * k ^ 2) * (C * (2 : ℝ) ^ α)) * r ^ α := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hr.le]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hr.le _)
    have hslo : c * r ^ α ≤ S r := hSr.1
    have hlo : c / 2 * r ^ α ≤ A := by linarith only [hslo, htail', hcomp.2]
    convert hlo using 1
    rw [show r ^ α = R ^ α / k ^ α from Real.div_rpow hR.le hk.le α]
    ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSR.2 (Real.exp_nonneg _)

/-- Different lower and upper powers transfer to hard boxes with an arbitrarily
small loss in the lower exponent, by cutting off beyond the smoothing radius. -/
theorem lattice_box_mass_of_gaussian_power_bounds {d : ℕ} (a : (Fin d → ℤ) → ℝ) (ha : 0 ≤ a)
    {α β κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hs : ∀ t > 0, Summable fun x =>
      (∏ i, Real.exp (-Real.pi / t ^ 2 * (x i : ℝ) ^ 2)) * a x)
    (hb : ∃ c > 0, ∃ C > 0, ∀ᶠ R in atTop,
      let S := ∑' x, (∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)) * a x
      c * R ^ α ≤ S ∧ S ≤ C * R ^ β) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ R in atTop,
      let A := ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x
      c * R ^ (κ * α) ≤ A ∧ A ≤ C * R ^ β := by
  obtain ⟨c, hc, C, hC, hb⟩ := hb
  let S := fun R : ℝ => ∑' x, (∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)) * a x
  let η := 2 * (1 - κ)
  have hη : 0 < η := by dsimp [η]; linarith
  have hexp : Tendsto (fun R : ℝ => R ^ (κ * (β - α)) *
      Real.exp (-3 * Real.pi / 4 * R ^ η)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (κ * (β - α) / η)
      (3 * Real.pi / 4) (by positivity)).comp (tendsto_rpow_atTop hη)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Function.comp_def, ← Real.rpow_mul hR.le, neg_div, neg_mul]
    rw [mul_comm η, div_mul_cancel₀ _ hη.ne']
  have hε : 0 < c / (2 * C * (2 : ℝ) ^ β) := by positivity
  have hκ := tendsto_rpow_atTop hκ₀
  refine ⟨c / 2, by positivity, Real.exp (Real.pi * d) * C, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb, hκ.eventually hb,
    (hκ.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually hb,
    hexp.eventually_lt_const hε] with R hR hSR hSr hS2r he
  let r := R ^ κ
  have hr : 0 < r := Real.rpow_pos_of_pos hR _
  intro A
  have hcomp := gaussian_box_mass_comparison a ha hr hR hs
  change A ≤ Real.exp (Real.pi * d) * S R ∧
    S r ≤ A + Real.exp (-3 * Real.pi / 4 * (R / r) ^ 2) * S (2 * r) at hcomp
  refine ⟨?_, hcomp.1.trans ?_⟩
  · have hrel : (R / r) ^ 2 = R ^ η := by
      rw [show R / r = R ^ (1 - κ) by rw [Real.rpow_sub hR, Real.rpow_one],
        ← Real.rpow_two, ← Real.rpow_mul hR.le]
      congr 1
      dsimp [η]
      ring
    have htail : Real.exp (-3 * Real.pi / 4 * (R / r) ^ 2) * S (2 * r) ≤
        (c / 2) * r ^ α := by
      rw [hrel]
      have he' := (lt_div_iff₀ (show 0 < 2 * C * (2 : ℝ) ^ β by positivity)).1 he
      have htwo : Real.exp (-3 * Real.pi / 4 * R ^ η) * (C * (2 : ℝ) ^ β * r ^ β) =
          (R ^ (κ * (β - α)) * Real.exp (-3 * Real.pi / 4 * R ^ η) *
            (C * (2 : ℝ) ^ β)) * r ^ α := by
        have hrpow : R ^ (κ * (β - α)) = r ^ β / r ^ α := by
          rw [Real.rpow_mul hR.le, Real.rpow_sub hr]
        rw [hrpow]
        field_simp
      calc
        _ ≤ Real.exp (-3 * Real.pi / 4 * R ^ η) * (C * (2 * r) ^ β) :=
          mul_le_mul_of_nonneg_left hS2r.2 (Real.exp_nonneg _)
        _ = (R ^ (κ * (β - α)) * Real.exp (-3 * Real.pi / 4 * R ^ η) *
            (C * (2 : ℝ) ^ β)) * r ^ α := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hr.le, ← mul_assoc C, htwo]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
          calc
            _ = (R ^ (κ * (β - α)) * Real.exp (-3 * Real.pi / 4 * R ^ η) *
                (2 * C * (2 : ℝ) ^ β)) / 2 := by ring
            _ ≤ c / 2 := by linarith only [he']
    have hslo : c * r ^ α ≤ S r := hSr.1
    rw [Real.rpow_mul hR.le]
    linarith only [hslo, htail, hcomp.2]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSR.2 (Real.exp_nonneg _)

private theorem radial_gaussian_power_integrable {d : ℕ} (hd : 0 < d) {α b : ℝ}
    (hα : α < d) (hb : 0 < b) :
    Integrable (fun u : Fin d → ℝ => ‖u‖ ^ (-α) * Real.exp (-b * ‖u‖ ^ 2)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  apply (integrable_fun_norm_addHaar (volume : Measure (Fin d → ℝ))
    (f := fun r : ℝ => r ^ (-α) * Real.exp (-b * r ^ 2))).2
  have hd₁ : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd.ne'
  have he : (-1 : ℝ) < ((d - 1 : ℕ) : ℝ) - α := by
    rw [Nat.cast_sub hd₁, Nat.cast_one]
    linarith
  apply (integrableOn_rpow_mul_exp_neg_mul_sq hb he).congr_fun _ measurableSet_Ioi
  intro r hr
  have hr₀ : 0 < r := hr
  simp only [Module.finrank_pi, Fintype.card_fin]
  change r ^ (((d - 1 : ℕ) : ℝ) - α) * _ = r ^ (d - 1) • (r ^ (-α) * _)
  rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast r (d - 1), ← Real.rpow_add hr₀]
  rfl

private theorem radial_gaussian_power_integral_scale {d : ℕ} {α b R : ℝ} (hR : 0 < R) :
    (∫ u : Fin d → ℝ, ‖u‖ ^ (-α) * Real.exp (-b * R ^ 2 * ‖u‖ ^ 2)) =
      (R ^ α / R ^ d) * ∫ u : Fin d → ℝ, ‖u‖ ^ (-α) * Real.exp (-b * ‖u‖ ^ 2) := by
  let f := fun u : Fin d → ℝ => ‖u‖ ^ (-α) * Real.exp (-b * ‖u‖ ^ 2)
  have h : (∫ u : Fin d → ℝ, f (R • u)) = (R ^ d)⁻¹ * ∫ u, f u := by
    simpa only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul,
      abs_of_nonneg (show 0 ≤ (R ^ d)⁻¹ by positivity)] using
      Measure.integral_comp_smul volume f R
  have hpt (u : Fin d → ℝ) :
      ‖u‖ ^ (-α) * Real.exp (-b * R ^ 2 * ‖u‖ ^ 2) = R ^ α * f (R • u) := by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_pow,
      Real.mul_rpow hR.le (norm_nonneg _), Real.rpow_neg hR.le]
    rw [show -b * (R ^ 2 * ‖u‖ ^ 2) = -b * R ^ 2 * ‖u‖ ^ 2 by ring]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne', one_mul]
  simp_rw [hpt]
  rw [integral_const_mul, h, div_eq_mul_inv, mul_assoc]

private theorem integrableOn_unit_cube_of_torus {d : ℕ} {F : UnitAddTorus (Fin d) → ℝ}
    (hF : Integrable F) :
    IntegrableOn (fun u : Fin d → ℝ => F (fun i => (u i : UnitAddCircle)))
      {u | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} := by
  let b : Fin d → ℝ := fun _ => -1 / 2
  have hb : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [← hb]
  have hS : MeasurableSet {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (b i) (b i + 1)} :=
    MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  rw [integrableOn_iff_comap_subtypeVal hS]
  have hm : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc b).symm
      (volume.comap Subtype.val) (Measure.pi fun _ => AddCircle.haarAddCircle) := by
    with_unfolding_all exact (UnitAddTorus.measurePreserving_equivPiIoc b).symm
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] at hF
  exact (hm.integrable_comp_emb
    (UnitAddTorus.measurableEquivPiIoc b).symm.measurableEmbedding).2 hF

/-- The smoothed mass is a real integral over the open-left unit cube,
with the positive Fourier kernel calculated by Poisson summation. -/
theorem gaussian_smoothed_mass_eq_unit_cube_integral {d : ℕ} {R : ℝ} (hR : 0 < R)
    (ρ : UnitAddTorus (Fin d) → ℝ) (hρ : Integrable ρ) (a : (Fin d → ℤ) → ℝ)
    (ha : ∀ x, mFourierCoeff (fun k => (ρ k : ℂ)) x = (a x : ℂ)) :
    let w := fun x : Fin d → ℤ => ∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)
    let f := fun θ => (latticeFourier (fun x => (w x : ℂ)) θ).re * ρ θ
    let Q := {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)}
    (∑' x, w x * a x) = ∫ u in Q, f (fun i => (u i : UnitAddCircle)) := by
  intro w f Q
  have h := (integral_lattice_gaussian_mul_density hR ρ hρ a ha).2
  dsimp only [Q]
  rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num]
  have hpre : (∫ θ, f θ) =
      ∫ u in {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        f (fun i => (u i : UnitAddCircle)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    with_unfolding_all exact UnitAddTorus.integral_preimage f (fun _ => -1 / 2)
  rw [← hpre]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, h]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  let u := (UnitAddTorus.measurableEquivPiIoc (fun _ => -1 / 2) θ).1
  have hθ : (fun i => (u i : UnitAddCircle)) = θ :=
    (UnitAddTorus.measurableEquivPiIoc (fun _ => -1 / 2)).symm_apply_apply θ
  have hK := lattice_fourier_gaussian_periodized hR u
  dsimp only at hK
  rw [hθ] at hK
  have hKw : latticeFourier (fun x => (w x : ℂ)) θ = _ := hK
  change latticeFourier (fun x => (w x : ℂ)) θ * (ρ θ : ℂ) = (f θ : ℂ)
  simp only [f, hKw, Complex.ofReal_re, Complex.ofReal_mul]

private theorem norm_sq_le_sum_sq {d : ℕ} (u : Fin d → ℝ) :
    ‖u‖ ^ 2 ≤ ∑ i, u i ^ 2 := by
  have hn : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hx : ‖u‖ ≤ Real.sqrt (∑ i, u i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hn, Real.norm_eq_abs, sq_abs]
    exact single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)
  simpa only [Real.sq_sqrt hn] using
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hx

private theorem sum_sq_le_dim_mul_norm_sq {d : ℕ} (u : Fin d → ℝ) :
    ∑ i, u i ^ 2 ≤ (d : ℝ) * ‖u‖ ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin d, ‖u‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg (u i)) (norm_nonneg u)).2 (norm_le_pi_norm u i)
    _ = _ := by simp [nsmul_eq_mul]

private theorem unit_cube_gaussian_bounds {d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {u : Fin d → ℝ} (hu : ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    let C := ∑' j : ℤ, Real.exp (-(Real.pi / 8) * (j : ℝ) ^ 2)
    let w := fun x : Fin d → ℤ => ∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)
    let K := (latticeFourier (fun x => (w x : ℂ)) (fun i => (u i : UnitAddCircle))).re
    R ^ d * Real.exp (-Real.pi * R ^ 2 * (d : ℝ) * ‖u‖ ^ 2) ≤ K ∧
      K ≤ (R * C) ^ d * Real.exp (-(Real.pi / 2) * R ^ 2 * ‖u‖ ^ 2) := by
  intro C w K
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hC : 0 ≤ C := tsum_nonneg fun _ => Real.exp_nonneg _
  have habs (i : Fin d) : |u i| ≤ 1 / 2 := abs_le.mpr
    ⟨by simpa only [neg_div] using (hu i).1.le, (hu i).2⟩
  have h := lattice_fourier_gaussian_envelopes hR u habs
  constructor
  · apply le_trans _ h.1
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR₀.le _)
    apply Real.exp_le_exp.mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonpos_left (sum_sq_le_dim_mul_norm_sq u)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg R))
  · apply h.2.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mul_nonneg hR₀.le hC) _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (norm_sq_le_sum_sq u)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg R)))

/-- Power bounds for the density on a unit-period neighborhood of zero give
the corresponding bounds for Gaussian-smoothed positive Fourier coefficients. -/
theorem gaussian_mass_of_spectral_power_bounds {d : ℕ} (hd : 0 < d)
    (ρ : UnitAddTorus (Fin d) → ℝ) (hρ : Integrable ρ) (a : (Fin d → ℤ) → ℝ)
    (ha : ∀ x, mFourierCoeff (fun k => (ρ k : ℂ)) x = (a x : ℂ))
    {α β c C δ : ℝ} (hα : 0 < α) (hβ : β < d) (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ)
    (hnear : ∀ᵐ u : Fin d → ℝ ∂volume.restrict
        {u | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)},
      let f := ρ (fun i => (u i : UnitAddCircle))
      0 ≤ f ∧ (0 < ‖u‖ → ‖u‖ < δ → c * ‖u‖ ^ (-α) ≤ f ∧ f ≤ C * ‖u‖ ^ (-β))) :
    ∃ b > 0, ∃ B > 0, ∀ᶠ R in atTop,
      let S := ∑' x, (∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)) * a x
      b * R ^ α ≤ S ∧ S ≤ B * R ^ β := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let T := ∑' j : ℤ, Real.exp (-(Real.pi / 8) * (j : ℝ) ^ 2)
  let Q : Set (Fin d → ℝ) := {u | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)}
  let f : (Fin d → ℝ) → ℝ := fun u => ρ (fun i => (u i : UnitAddCircle))
  let M := ∫ u : Fin d → ℝ, ‖u‖ ^ (-β) * Real.exp (-(Real.pi / 2) * ‖u‖ ^ 2)
  let N := ∫ u in Q, f u
  have hfi : IntegrableOn f Q := integrableOn_unit_cube_of_torus hρ
  have hT : 0 ≤ T := tsum_nonneg fun _ => Real.exp_nonneg _
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  have hN : 0 ≤ N := integral_nonneg_of_ae (hnear.mono fun _ hu => hu.1)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have haez : ∀ᵐ u : Fin d → ℝ, 0 < ‖u‖ :=
    (volume.ae_ne (0 : Fin d → ℝ)).mono fun _ hz => norm_pos_iff.mpr hz
  have hfar : Tendsto (fun R : ℝ => R ^ ((d : ℝ) - β) *
      Real.exp (-(Real.pi / 2 * δ ^ 2) * R ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((d : ℝ) - β) / 2)
      (Real.pi / 2 * δ ^ 2) (by positivity)).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Function.comp_def]
    rw [← Real.rpow_two, ← Real.rpow_mul hR.le]
    rw [show 2 * (((d : ℝ) - β) / 2) = (d : ℝ) - β by ring, Real.rpow_two]
    simp only [Real.rpow_two]
  refine ⟨2 ^ d * Real.exp (-Real.pi * d) * c, by positivity,
    T ^ d * (C * M + N) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (2 : ℝ),
    eventually_gt_atTop δ⁻¹, hfar.eventually_lt_const (zero_lt_one' ℝ)] with R hR hR₂ hRδ hdec
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let w := fun x : Fin d → ℤ => ∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)
  let K₀ : UnitAddTorus (Fin d) → ℝ := fun θ =>
    (latticeFourier (fun x => (w x : ℂ)) θ).re
  let K : (Fin d → ℝ) → ℝ := fun u => K₀ (fun i => (u i : UnitAddCircle))
  let P : Set (Fin d → ℝ) := Metric.ball 0 R⁻¹
  let G : (Fin d → ℝ) → ℝ :=
    fun u => ‖u‖ ^ (-β) * Real.exp (-(Real.pi / 2) * R ^ 2 * ‖u‖ ^ 2)
  have hws : Summable w := gaussian_weight_summable (d := d) hR₀
  have hwn (x : Fin d → ℤ) : ‖(w x : ℂ)‖ = w x := by
    rw [Complex.norm_real, Real.norm_of_nonneg (prod_nonneg fun _ _ => Real.exp_nonneg _)]
  have hw : Summable fun x => ‖(w x : ℂ)‖ := by simpa only [hwn] using hws
  have hKF : IntegrableOn (fun u => K u * f u) Q := by
    apply integrableOn_unit_cube_of_torus (F := fun θ => K₀ θ * ρ θ)
    have hcont := Complex.continuous_re.comp (continuous_latticeFourier hw)
    apply hρ.bdd_mul hcont.aestronglyMeasurable
    exact Eventually.of_forall fun θ =>
      (Complex.abs_re_le_norm _).trans (norm_latticeFourier_le hw θ)
  have hKP : P ⊆ Q := by
    intro u hu i
    have hnorm : ‖u‖ < R⁻¹ := by simpa only [P, Metric.mem_ball, dist_zero_right] using hu
    have hi := (norm_le_pi_norm u i).trans_lt hnorm
    have hinv : R⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hR₂
    have h := abs_lt.mp (hi.trans hinv)
    exact ⟨by simpa only [neg_div] using h.1, h.2.le⟩
  have hPδ : R⁻¹ < δ := by rwa [inv_lt_comm₀ hR₀ hδ]
  have hvol : volume.real P = (2 / R) ^ d := by
    dsimp only [P]
    rw [Measure.real, Real.volume_pi_ball _ (inv_pos.mpr hR₀), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]
  have hg : Integrable G := by
    dsimp only [G]
    simpa only [neg_mul] using
      radial_gaussian_power_integrable hd hβ (show 0 < Real.pi / 2 * R ^ 2 by positivity)
  have hG₀ : 0 ≤ G := fun _ => by dsimp [G]; positivity
  have hGeq : (∫ u, G u) = (R ^ β / R ^ d) * M :=
    radial_gaussian_power_integral_scale hR₀
  have hK (u : Fin d → ℝ) (hu : u ∈ Q) :=
    unit_cube_gaussian_bounds hR hu
  have hK₀ (u : Fin d → ℝ) (hu : u ∈ Q) : 0 ≤ K u :=
    (by positivity : 0 ≤ R ^ d * Real.exp (-Real.pi * R ^ 2 * d * ‖u‖ ^ 2)).trans (hK u hu).1
  have hnonneg : ∀ᵐ u ∂volume.restrict Q, 0 ≤ K u * f u := by
    filter_upwards [ae_restrict_mem hQ, hnear] with u hu hh
    exact mul_nonneg (hK₀ u hu) hh.1
  dsimp only
  rw [gaussian_smoothed_mass_eq_unit_cube_integral hR₀ ρ hρ a ha]
  change _ ≤ (∫ u in Q, K u * f u) ∧ (∫ u in Q, K u * f u) ≤ _
  constructor
  · let L := R ^ d * Real.exp (-Real.pi * d) * (c * R ^ α)
    have hLp : ∀ᵐ u ∂volume.restrict P, L ≤ K u * f u := by
      filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet),
        ae_mono (Measure.restrict_mono hKP le_rfl) hnear,
        ae_restrict_of_ae haez] with u hu hn huz
      have hur : ‖u‖ < R⁻¹ := by simpa only [P, Metric.mem_ball, dist_zero_right] using hu
      have huR : R * ‖u‖ ≤ 1 := by
        rw [mul_comm]
        exact (le_div_iff₀ hR₀).mp (by simpa only [one_div] using hur.le)
      have huα : R ^ α ≤ ‖u‖ ^ (-α) := by
        have heq : R⁻¹ ^ (-α) = R ^ α := by
          rw [Real.rpow_neg (inv_nonneg.mpr hR₀.le), Real.inv_rpow hR₀.le, inv_inv]
        rw [← heq]
        exact Real.rpow_le_rpow_of_nonpos huz hur.le (neg_nonpos.mpr hα.le)
      have hKp : R ^ d * Real.exp (-Real.pi * d) ≤ K u := by
        apply le_trans _ (hK u (hKP hu)).1
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR₀.le _)
        apply Real.exp_le_exp.mpr
        have hs := (sq_le_sq₀ (by positivity : 0 ≤ R * ‖u‖) zero_le_one).2 huR
        rw [mul_pow, one_pow] at hs
        have hp := mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.pi * d by positivity)
        linarith only [hp]
      exact mul_le_mul hKp
        ((mul_le_mul_of_nonneg_left huα hc.le).trans (hn.2 huz (hur.trans hPδ)).1)
        (by positivity) (hK₀ u (hKP hu))
    have hint := setIntegral_mono_ae_restrict
      (integrableOn_const (ne_of_lt (measure_ball_lt_top : volume P < ⊤)))
      (hKF.mono_set hKP) hLp
    have hm := setIntegral_mono_set hKF hnonneg (Eventually.of_forall hKP)
    calc
      _ = L * volume.real P := by
        rw [hvol, div_pow]
        dsimp [L]
        field_simp
      _ = ∫ u in P, L := by simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ u in P, K u * f u := hint
      _ ≤ ∫ u in Q, K u * f u := hm
  · let k := Real.exp (-(Real.pi / 2 * δ ^ 2) * R ^ 2)
    have hmaj : ∀ᵐ u ∂volume.restrict Q,
        K u * f u ≤ (R * T) ^ d * (C * G u + k * f u) := by
      filter_upwards [ae_restrict_mem hQ, hnear, ae_restrict_of_ae haez] with u hu hfu hz
      have hnon : 0 ≤ (R * T) ^ d := pow_nonneg (mul_nonneg hR₀.le hT) _
      calc
        _ ≤ ((R * T) ^ d * Real.exp (-(Real.pi / 2) * R ^ 2 * ‖u‖ ^ 2)) * f u :=
          mul_le_mul_of_nonneg_right (hK u hu).2 hfu.1
        _ = (R * T) ^ d * (Real.exp (-(Real.pi / 2) * R ^ 2 * ‖u‖ ^ 2) * f u) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hnon
          by_cases hδu : ‖u‖ < δ
          · have h := mul_le_mul_of_nonneg_left (hfu.2 hz hδu).2
              (Real.exp_nonneg (-(Real.pi / 2) * R ^ 2 * ‖u‖ ^ 2))
            calc
              _ ≤ C * G u := by
                change Real.exp _ * f u ≤ C * (‖u‖ ^ (-β) * Real.exp _)
                simpa only [mul_assoc, mul_left_comm, mul_comm] using h
              _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) hfu.1)
          · have he : Real.exp (-(Real.pi / 2) * R ^ 2 * ‖u‖ ^ 2) ≤ k := by
              apply Real.exp_le_exp.mpr
              have hs := (sq_le_sq₀ hδ.le (norm_nonneg u)).2 (le_of_not_gt hδu)
              have hp := mul_le_mul_of_nonneg_left hs
                (show 0 ≤ Real.pi / 2 * R ^ 2 by positivity)
              linarith only [hp]
            exact (mul_le_mul_of_nonneg_right he hfu.1).trans
              (le_add_of_nonneg_left (mul_nonneg hC.le (hG₀ u)))
    have hCeq : (∫ u in Q, C * G u + k * f u) ≤ C * (R ^ β / R ^ d) * M + k * N := by
      rw [integral_add (hg.integrableOn.const_mul C) (hfi.const_mul k), integral_const_mul,
        integral_const_mul, mul_assoc, ← hGeq]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hg (Eventually.of_forall hG₀)) hC.le) _
    have hRpow : 0 < R ^ β := Real.rpow_pos_of_pos hR₀ _
    have hkn : R ^ d * k ≤ R ^ β := by
      rw [← one_mul (R ^ β)]
      apply (div_le_iff₀ hRpow).mp
      rw [mul_div_right_comm, ← Real.rpow_natCast, ← Real.rpow_sub hR₀]
      exact hdec.le
    have htmp := setIntegral_mono_ae_restrict hKF
      (((hg.integrableOn.const_mul C).add (hfi.const_mul k)).const_mul ((R * T) ^ d)) hmaj
    calc
      _ ≤ (R * T) ^ d * (C * (R ^ β / R ^ d) * M + k * N) := by
        rw [integral_const_mul] at htmp
        exact htmp.trans (mul_le_mul_of_nonneg_left hCeq (by positivity))
      _ = T ^ d * (C * M * R ^ β + (R ^ d * k) * N) := by
        rw [mul_pow]
        field_simp
      _ ≤ T ^ d * (C * M * R ^ β + R ^ β * N) := by
        gcongr
      _ ≤ _ := by
        rw [show T ^ d * (C * M * R ^ β + R ^ β * N) =
          T ^ d * (C * M + N) * R ^ β by ring, add_mul, one_mul]
        exact le_add_of_nonneg_right hRpow.le

private theorem ae_of_torus_ae_on_unit_cube {d : ℕ} {p : UnitAddTorus (Fin d) → Prop}
    (hp : ∀ᵐ θ, p θ) :
    ∀ᵐ u : Fin d → ℝ ∂volume.restrict {u | ∀ i, u i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)},
      p (fun i => (u i : UnitAddCircle)) := by
  let b : Fin d → ℝ := fun _ => -1 / 2
  rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num]
  have hS : MeasurableSet {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (b i) (b i + 1)} :=
    MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  rw [ae_restrict_iff_subtype hS]
  have hm : MeasurePreserving (UnitAddTorus.measurableEquivPiIoc b).symm
      (volume.comap Subtype.val) (Measure.pi fun _ => AddCircle.haarAddCircle) := by
    with_unfolding_all exact (UnitAddTorus.measurePreserving_equivPiIoc b).symm
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] at hp
  exact hm.quasiMeasurePreserving.ae hp

private theorem gaussian_mass_of_radian_power_bounds {d : ℕ} (hd : 0 < d)
    (ρ : UnitAddTorus (Fin d) → ℝ) (hρ : Integrable ρ) (hρ₀ : ∀ᵐ θ, 0 ≤ ρ θ)
    (a : (Fin d → ℤ) → ℝ) (ha : ∀ x, mFourierCoeff (fun k => (ρ k : ℂ)) x = (a x : ℂ))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβd : β < d)
    (hnear : ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ᵐ k : Fin d → ℝ,
      let r := ‖WithLp.toLp 2 k‖
      let f := ρ (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
      0 < r → r < δ → c * r ^ (-α) ≤ f ∧ f ≤ C * r ^ (-β)) :
    ∃ b > 0, ∃ B > 0, ∀ᶠ R in atTop,
      let S := ∑' x, (∏ i, Real.exp (-Real.pi / R ^ 2 * (x i : ℝ) ^ 2)) * a x
      b * R ^ α ≤ S ∧ S ≤ B * R ^ β := by
  obtain ⟨c, hc, C, hC, δ, hδ, h⟩ := hnear
  let τ := 2 * Real.pi
  let L := Real.sqrt d * τ
  have hτ : 0 < τ := Real.two_pi_pos
  have hL : 0 < L :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hτ
  have h' := (Measure.quasiMeasurePreserving_smul (volume : Measure (Fin d → ℝ)) hτ.ne').ae h
  apply gaussian_mass_of_spectral_power_bounds hd ρ hρ a ha hα hβd
    (show 0 < c * L ^ (-α) by positivity) (show 0 < C * τ ^ (-β) by positivity)
    (div_pos hδ hL)
  filter_upwards [ae_of_torus_ae_on_unit_cube (p := fun θ => 0 ≤ ρ θ) hρ₀,
    ae_restrict_of_ae h'] with u hu hh
  refine ⟨hu, fun huz hud => ?_⟩
  have hnorm (v : Fin d → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, v i ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hlo : τ * ‖u‖ ≤ ‖WithLp.toLp 2 (τ • u)‖ := by
    have h := norm_sq_le_sum_sq (τ • u)
    rw [norm_smul, Real.norm_of_nonneg hτ.le, ← hnorm] at h
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h
  have hup : ‖WithLp.toLp 2 (τ • u)‖ ≤ L * ‖u‖ := by
    have h := sum_sq_le_dim_mul_norm_sq (τ • u)
    rw [← hnorm, norm_smul, Real.norm_of_nonneg hτ.le] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [show (L * ‖u‖) ^ 2 = d * (τ * ‖u‖) ^ 2 by
      dsimp [L]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
    exact h
  have hpos := (mul_pos hτ huz).trans_le hlo
  have hsmall : ‖WithLp.toLp 2 (τ • u)‖ < δ :=
    hup.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hL).1 hud)
  have hh' := hh hpos hsmall
  have heq : (fun i => ((((τ • u) i) / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
      (fun i => (u i : UnitAddCircle)) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hτ.ne']
  change c * ‖WithLp.toLp 2 (τ • u)‖ ^ (-α) ≤ ρ _ ∧ ρ _ ≤
    C * ‖WithLp.toLp 2 (τ • u)‖ ^ (-β) at hh'
  rw [heq] at hh'
  refine ⟨le_trans ?_ hh'.1, hh'.2.trans ?_⟩
  · rw [mul_assoc, ← Real.mul_rpow hL.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hpos hup (neg_nonpos.mpr hα.le)) hc.le
  · rw [mul_assoc, ← Real.mul_rpow hτ.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos hτ huz) hlo (neg_nonpos.mpr hβ.le)) hC.le

/-- A positive spectral density with two-sided Euclidean power bounds in
radian coordinates gives the corresponding lattice box-mass bounds. The
Fourier coefficients use normalized Haar measure. -/
theorem lattice_box_mass_of_spectral_power {d : ℕ} (hd : 0 < d)
    (ρ : UnitAddTorus (Fin d) → ℝ) (hρ : Integrable ρ) (hρ₀ : ∀ᵐ θ, 0 ≤ ρ θ)
    (a : (Fin d → ℤ) → ℝ) (ha : ∀ x, mFourierCoeff (fun k => (ρ k : ℂ)) x = (a x : ℂ))
    (ha₀ : 0 ≤ a) {α : ℝ} (hα : 0 < α) (hαd : α < d)
    (hnear : ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ᵐ k : Fin d → ℝ,
      let r := ‖WithLp.toLp 2 k‖
      let f := ρ (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
      0 < r → r < δ → c * r ^ (-α) ≤ f ∧ f ≤ C * r ^ (-α)) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ R in atTop,
      let A := ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x
      c * R ^ α ≤ A ∧ A ≤ C * R ^ α :=
  lattice_box_mass_of_gaussian_power a ha₀
    (fun _ hR => (integral_lattice_gaussian_mul_density hR ρ hρ a ha).1)
    (gaussian_mass_of_radian_power_bounds hd ρ hρ hρ₀ a ha hα hα hαd hnear)

/-- Bounds of exponent (-α) up to arbitrarily small exponent errors
give box-mass exponent (α) in the same sense. -/
theorem lattice_box_mass_of_spectral_power_exponent {d : ℕ} (hd : 0 < d)
    (ρ : UnitAddTorus (Fin d) → ℝ) (hρ : Integrable ρ) (hρ₀ : ∀ᵐ θ, 0 ≤ ρ θ)
    (a : (Fin d → ℤ) → ℝ) (ha : ∀ x, mFourierCoeff (fun k => (ρ k : ℂ)) x = (a x : ℂ))
    (ha₀ : 0 ≤ a) {α : ℝ} (hα : 0 < α) (hαd : α < d)
    (hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ c > 0, ∃ C > 0, ∃ δ > 0, ∀ᵐ k : Fin d → ℝ,
      let r := ‖WithLp.toLp 2 k‖
      let f := ρ (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
      0 < r → r < δ → c * r ^ (-(α - ε)) ≤ f ∧ f ≤ C * r ^ (-(α + ε))) :
    ∀ η > (0 : ℝ), ∀ᶠ R in atTop,
      let A := ∑ x ∈ Icc (fun _ : Fin d => -⌊R⌋) (fun _ => ⌊R⌋), a x
      R ^ (α - η) ≤ A ∧ A ≤ R ^ (α + η) := by
  intro η hη
  have hεaux : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ε < min (min α (d - α)) (η / 2) := by
    have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have hm : 0 < min (min α (d - α)) (η / 2) :=
      lt_min (lt_min hα (sub_pos.mpr hαd)) (by positivity)
    exact hp.and (nhdsWithin_le_nhds (eventually_lt_nhds hm))
  obtain ⟨ε, hεnear, hε₀, he⟩ := (hnear.and hεaux).exists
  have heα := (lt_min_iff.mp (lt_min_iff.mp he).1).1
  have hed := (lt_min_iff.mp (lt_min_iff.mp he).1).2
  have heη := (lt_min_iff.mp he).2
  let κ := 1 - ε / α
  have hκ₀ : 0 < κ := by
    dsimp [κ]
    exact sub_pos.mpr ((div_lt_one hα).mpr heα)
  have hκ₁ : κ < 1 := sub_lt_self _ (div_pos hε₀ hα)
  have hgap : α - η < κ * (α - ε) := by
    have h : κ * (α - ε) = α - 2 * ε + ε ^ 2 / α := by dsimp [κ]; field_simp; ring
    rw [h]
    linarith only [heη, div_nonneg (sq_nonneg ε) hα.le]
  have hupper : α + ε < α + η := by linarith
  obtain ⟨c, hc, C, hC, hB⟩ := lattice_box_mass_of_gaussian_power_bounds a ha₀ hκ₀ hκ₁
    (fun _ hR => (integral_lattice_gaussian_mul_density hR ρ hρ a ha).1)
    (gaussian_mass_of_radian_power_bounds hd ρ hρ hρ₀ a ha (sub_pos.mpr heα)
      (by positivity) (by linarith) hεnear)
  have hL := (tendsto_rpow_atTop (sub_pos.mpr hgap)).eventually_ge_atTop c⁻¹
  have hU := (tendsto_rpow_atTop (sub_pos.mpr hupper)).eventually_ge_atTop C
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB, hL, hU] with R hR hb hl hu
  intro A
  refine ⟨le_trans ?_ hb.1, hb.2.trans ?_⟩
  · have hp := mul_le_mul_of_nonneg_left hl hc.le
    rw [mul_inv_cancel₀ hc.ne', Real.rpow_sub hR, ← mul_div_assoc] at hp
    simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mp hp
  · rw [Real.rpow_sub hR] at hu
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mp hu

end PercLib.Analysis
