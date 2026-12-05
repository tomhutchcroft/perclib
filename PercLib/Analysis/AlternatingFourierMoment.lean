/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.PNat.Equiv
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # An alternating Fourier moment example

## Main results

* `alternating_fourier_kernel_absolute` gives evenness, absolute summability,
  and divergence of the absolute second moment.
* `alternating_fourier_kernel_defect` computes the quadratic defect with a fourth-order error.
* `alternating_fourier_kernel_add_mass` adjusts the mass while preserving those properties.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology

namespace PercLib.Analysis

/-- The alternating inverse-cube kernel is even and absolutely summable, with an infinite
absolute second moment. Real division by zero gives the value zero at the origin. -/
theorem alternating_fourier_kernel_absolute :
    let f := fun n : ℤ => (-1 : ℝ) ^ n.natAbs / (n.natAbs : ℝ) ^ 3
    f 0 = 0 ∧ f.Even ∧ (Summable fun n => |f n|) ∧
      (∑' n, ENNReal.ofReal ((n.natAbs : ℝ) ^ 2 * |f n|)) = ⊤ := by
  intro f
  have hform (n : ℤ) : |f n| = 1 / (n.natAbs : ℝ) ^ 3 := by
    simp [f, abs_div, abs_pow]
  refine ⟨by simp [f], fun n => by simp [f], ?_, ?_⟩
  · refine (Real.summable_abs_int_rpow (b := 3) (by norm_num)).congr fun n => ?_
    rw [hform, Nat.cast_natAbs, Real.rpow_neg (abs_nonneg _), one_div]
    simp only [Int.cast_abs]
    exact congrArg Inv.inv (Real.rpow_natCast _ 3)
  · by_contra h
    have hs := ENNReal.summable_toReal h
    have hnat := hs.comp_injective (Nat.cast_injective (R := ℤ))
    apply Real.not_summable_one_div_natCast
    refine hnat.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (abs_nonneg _)), hform,
      Int.natAbs_natCast]
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp

private theorem norm_damped_coefficient_le (r : ℝ) (hr : 0 ≤ r) (n j : ℕ) :
    |(-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1) ^ j| ≤ r ^ (n + 1) := by
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg hr, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private theorem damped_series_derivatives {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    let c := fun (j n : ℕ) => (-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1) ^ j
    let F := fun k => ∑' n, c 3 n * Real.cos (k * ((n : ℝ) + 1))
    let D := fun k => ∑' n, -c 2 n * Real.sin (k * ((n : ℝ) + 1))
    ∀ k, HasDerivAt F (D k) k ∧
      HasDerivAt D (∑' n, -c 1 n * Real.cos (k * ((n : ℝ) + 1))) k := by
  intro c F D k
  have hsum : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr hr₁)
  have hc (n j : ℕ) : |c j n| ≤ r ^ (n + 1) := norm_damped_coefficient_le r hr n j
  have hcos (n j : ℕ) (x : ℝ) :
      ‖c j n * Real.cos (x * ((n : ℝ) + 1))‖ ≤ r ^ (n + 1) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hc n j)
  have hsin (n j : ℕ) (x : ℝ) :
      ‖-c j n * Real.sin (x * ((n : ℝ) + 1))‖ ≤ r ^ (n + 1) := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hc n j)
  have hcstep (j n : ℕ) : c (j + 1) n * ((n : ℝ) + 1) = c j n := by
    dsimp only [c]
    rw [pow_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    rw [pow_succ]
    ring
  have hcosD (n : ℕ) (x : ℝ) :
      HasDerivAt (fun x => c 3 n * Real.cos (x * ((n : ℝ) + 1)))
        (-c 2 n * Real.sin (x * ((n : ℝ) + 1))) x := by
    have h := ((Real.hasDerivAt_cos (x * ((n : ℝ) + 1))).comp x
      ((hasDerivAt_id x).mul_const ((n : ℝ) + 1))).const_mul (c 3 n)
    convert h using 1
    · funext y
      simp only [Function.comp_apply, id_eq]
    · rw [← hcstep 2 n]
      ring
  have hsinD (n : ℕ) (x : ℝ) :
      HasDerivAt (fun x => -c 2 n * Real.sin (x * ((n : ℝ) + 1)))
        (-c 1 n * Real.cos (x * ((n : ℝ) + 1))) x := by
    have h := ((Real.hasDerivAt_sin (x * ((n : ℝ) + 1))).comp x
      ((hasDerivAt_id x).mul_const ((n : ℝ) + 1))).const_mul (-c 2 n)
    convert h using 1
    · funext y
      simp only [Function.comp_apply, id_eq]
    · rw [← hcstep 1 n]
      ring
  refine ⟨hasDerivAt_tsum hsum hcosD (fun n x => hsin n 2 x)
    (hsum.of_norm_bounded fun n => hcos n 3 0) k, ?_⟩
  refine hasDerivAt_tsum hsum hsinD (fun n x => ?_)
    (hsum.of_norm_bounded fun n => hsin n 2 0) k
  simpa only [Real.norm_eq_abs, abs_mul, abs_neg] using hcos n 1 x

private theorem damped_second_derivative_series {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (k : ℝ) :
    (∑' n : ℕ, -((-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1)) *
      Real.cos (k * ((n : ℝ) + 1))) =
      Real.log ‖1 + (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I)‖ := by
  let z : ℂ := (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I)
  have hz : ‖-z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr] using hr₁
  have h := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)).neg
  have hterm (n : ℕ) :
      (-((-z) ^ (n + 1) / ((n : ℂ) + 1))).re =
        -((-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1)) *
          Real.cos (k * ((n : ℝ) + 1)) := by
    have hi : ↑(n + 1 : ℕ) * ((k : ℂ) * Complex.I) =
        ((k * ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show -z = ((-r : ℝ) : ℂ) * Complex.exp ((k : ℂ) * Complex.I) by simp [z],
      mul_pow, ← Complex.exp_nat_mul, hi, ← Complex.ofReal_pow]
    rw [show ((n : ℂ) + 1) = ((n : ℝ) + 1 : ℝ) by push_cast; rfl]
    simp only [Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    rw [neg_eq_neg_one_mul r, mul_pow]
    ring
  have hsum := h.congr_fun (fun n => (hterm n).symm)
  rw [hsum.tsum_eq]
  simp [z, Complex.log_re]

private theorem log_clock_norm_le_quadratic {r k : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hk : |k| ≤ 1) :
    |Real.log ‖1 + (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I)‖ - Real.log (1 + r)| ≤ k ^ 2 := by
  let w := ‖1 + (r : ℂ) * Complex.exp ((k : ℂ) * Complex.I)‖
  have hw : w ^ 2 = (1 + r) ^ 2 - 2 * r * (1 - Real.cos k) := by
    dsimp only [w]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, sub_zero, zero_add]
    calc
      _ = 1 + 2 * r * Real.cos k + r ^ 2 * (Real.sin k ^ 2 + Real.cos k ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  have hk₂ : k ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hk
  have hcos₀ : 0 ≤ 1 - Real.cos k := sub_nonneg.2 (Real.cos_le_one _)
  have hcos₂ : 1 - Real.cos k ≤ k ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := k)]
  have hsmall : 2 * r * (1 - Real.cos k) ≤ k ^ 2 := by
    calc
      _ ≤ 2 * (1 - Real.cos k) :=
        mul_le_mul_of_nonneg_right (by linarith) hcos₀
      _ ≤ _ := by linarith
  have hw₁ : 1 ≤ w ^ 2 := by
    rw [hw]
    have h : 2 * r * (1 - Real.cos k) ≤ r := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * (1 - Real.cos k) ≤ 1 by linarith) hr]
    nlinarith [sq_nonneg r]
  have hwpos : 0 < w := by
    have h : 0 ≤ w := norm_nonneg _
    by_contra! hn
    have hz : w = 0 := le_antisymm hn h
    norm_num [hz] at hw₁
  have hwle : w ≤ 1 + r := by
    apply (sq_le_sq₀ hwpos.le (by positivity)).1
    rw [hw]
    exact sub_le_self _ (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hwpos hwle))]
  have hratio : (1 + r) ^ 2 / w ^ 2 - 1 ≤ k ^ 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < w ^ 2)]
    have hprod : k ^ 2 ≤ k ^ 2 * w ^ 2 := le_mul_of_one_le_right (sq_nonneg k) hw₁
    nlinarith only [hw, hsmall, hprod]
  have hlog := (Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + r) ^ 2 / w ^ 2)).trans hratio
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith [sq_nonneg k]

private theorem damped_defect_remainder {r k : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hk : |k| ≤ 1) :
    let c := fun n : ℕ => (-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1) ^ 3
    let F := fun k => ∑' n, c n * Real.cos (k * ((n : ℝ) + 1))
    |F 0 - F k + Real.log (1 + r) * k ^ 2 / 2| ≤ |k| ^ 4 := by
  intro c F
  let L := Real.log (1 + r)
  let D (x : ℝ) := ∑' n : ℕ, -((-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1) ^ 2) *
    Real.sin (x * ((n : ℝ) + 1))
  let V (x : ℝ) := F x - L * x ^ 2 / 2
  let W (x : ℝ) := D x - L * x
  have hV (x : ℝ) : HasDerivAt V (W x) x := by
    have hF : HasDerivAt F (D x) x := (damped_series_derivatives hr hr₁ x).1
    have h := hF.sub (((hasDerivAt_id x).pow 2).const_mul L |>.div_const 2)
    convert h using 1
    · funext y
      simp only [V, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [W, id_eq, Nat.cast_two, mul_one]
      ring
  have hW (x : ℝ) :
      HasDerivAt W (Real.log ‖1 + (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ - L) x := by
    have hD := (damped_series_derivatives hr hr₁ x).2
    simp only [pow_one] at hD
    change HasDerivAt D (∑' n : ℕ,
      -((-1 : ℝ) ^ (n + 1) * r ^ (n + 1) / ((n : ℝ) + 1)) *
        Real.cos (x * ((n : ℝ) + 1))) x at hD
    rw [damped_second_derivative_series hr hr₁] at hD
    convert hD.sub ((hasDerivAt_id x).const_mul L) using 1
    · funext y
      simp only [W, Pi.sub_apply, id_eq]
    · rw [mul_one]
  have hW0 : W 0 = 0 := by simp [W, D]
  let I := Icc (-|k|) |k|
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr (abs_nonneg k), abs_nonneg k⟩
  have hki : k ∈ I := ⟨neg_abs_le k, le_abs_self k⟩
  have hconv : Convex ℝ I := convex_Icc _ _
  have hWbd (x : ℝ) (hx : x ∈ I) : ‖W x‖ ≤ |k| ^ 3 := by
    have hx' : |x| ≤ |k| := abs_le.2 hx
    have hbound (u : ℝ) (hu : u ∈ I) :
        ‖Real.log ‖1 + (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ - L‖ ≤ |k| ^ 2 := by
      rw [Real.norm_eq_abs]
      have hu' : |u| ≤ |k| := abs_le.2 hu
      refine (log_clock_norm_le_quadratic hr hr₁.le (hu'.trans hk)).trans ?_
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) hu' _
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hW u).hasDerivWithinAt) hbound h0 hx
    rw [hW0, sub_zero, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hx' (sq_nonneg _))
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hV u).hasDerivWithinAt) hWbd h0 hki
  rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, ← pow_succ] at h
  have hrewrite : F 0 - F k + Real.log (1 + r) * k ^ 2 / 2 = -(V k - V 0) := by
    dsimp only [V, L]
    ring
  rw [hrewrite, abs_neg]
  exact h

private theorem undamped_defect_remainder {k : ℝ} (hk : |k| ≤ 1) :
    let U := fun x : ℝ => ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 3 *
      Real.cos (x * ((n : ℝ) + 1))
    |U 0 - U k + Real.log 2 * k ^ 2 / 2| ≤ |k| ^ 4 := by
  intro U
  let r (m : ℕ) := 1 - 1 / ((m : ℝ) + 1)
  have hr (m : ℕ) : 0 ≤ r m :=
    sub_nonneg.mpr (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hr₁ (m : ℕ) : r m < 1 := sub_lt_self _ (by positivity)
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have h := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
    simpa [r] using (h.const_div_atTop (1 : ℝ)).const_sub (1 : ℝ)
  let A (m : ℕ) (x : ℝ) (n : ℕ) :=
    (-1 : ℝ) ^ (n + 1) * r m ^ (n + 1) / ((n : ℝ) + 1) ^ 3 *
      Real.cos (x * ((n : ℝ) + 1))
  have hU (x : ℝ) : Tendsto (fun m => ∑' n, A m x n) atTop (𝓝 (U x)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) ?_ ?_ ?_
    · simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < (3 : ℕ)))
    · intro n
      have hc : Continuous (fun t : ℝ =>
          (-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / ((n : ℝ) + 1) ^ 3 *
            Real.cos (x * ((n : ℝ) + 1))) := by fun_prop
      simpa only [A, Function.comp_def, one_pow, mul_one, U] using
        hc.continuousAt.tendsto.comp hrlim
    · refine Eventually.of_forall fun m n => ?_
      dsimp only [A]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_of_nonneg (hr m),
        abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ 3)]
      have hrpow : 0 ≤ r m ^ (n + 1) / ((n : ℝ) + 1) ^ 3 :=
        div_nonneg (pow_nonneg (hr m) _) (by positivity)
      refine (mul_le_of_le_one_right hrpow (Real.abs_cos_le_one _)).trans ?_
      exact div_le_div_of_nonneg_right (pow_le_one₀ (hr m) (hr₁ m).le) (by positivity)
  have hlog : Tendsto (fun m => Real.log (1 + r m)) atTop (𝓝 (Real.log 2)) := by
    have hsum : Tendsto (fun m => 1 + r m) atTop (𝓝 2) := by
      simpa only [one_add_one_eq_two] using hrlim.const_add (1 : ℝ)
    exact ((Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hsum)
  apply le_of_tendsto (((hU 0).sub (hU k)).add
    ((hlog.mul tendsto_const_nhds).div_const 2)).abs
  exact Eventually.of_forall fun m => damped_defect_remainder (hr m) (hr₁ m) hk

open scoped Asymptotics in
/-- The cosine-transform defect of the alternating inverse-cube kernel has a quadratic term
with coefficient `-Real.log 2`, with a two-sided error of order four. -/
theorem alternating_fourier_kernel_defect :
    let f := fun n : ℤ => (-1 : ℝ) ^ n.natAbs / (n.natAbs : ℝ) ^ 3
    let F := fun k : ℝ => ∑' n : ℤ, f n * Real.cos (k * (n : ℝ))
    (fun k => F 0 - F k + Real.log 2 * k ^ 2) =O[𝓝 0] (fun k => k ^ 4) := by
  intro f F
  obtain ⟨hf0, hfe, hfs, _⟩ := alternating_fourier_kernel_absolute
  change f 0 = 0 at hf0
  change f.Even at hfe
  let U (x : ℝ) := ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 3 *
    Real.cos (x * ((n : ℝ) + 1))
  have hF (k : ℝ) : F k = 2 * U k := by
    let g (n : ℤ) := f n * Real.cos (k * (n : ℝ))
    have hge : g.Even := by
      intro n
      simp only [g, hfe n, Int.cast_neg, mul_neg, Real.cos_neg]
    have hgs : Summable g := hfs.of_norm_bounded fun n => by
      rw [show g n = f n * Real.cos (k * (n : ℝ)) by rfl, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    change (∑' n, g n) = _
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hge hgs]
    have hg0 : g 0 = 0 := by simp [g, hf0]
    rw [hg0, zero_add, two_nsmul, ← two_mul]
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => g (n : ℤ))]
    congr 1
    apply tsum_congr
    intro n
    change (-1 : ℝ) ^ ((n + 1 : ℕ) : ℤ).natAbs / (((n + 1 : ℕ) : ℤ).natAbs : ℝ) ^ 3 *
      Real.cos (k * (((n + 1 : ℕ) : ℤ) : ℝ)) = _
    rw [Int.natAbs_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with k hk
  have hk' : |k| ≤ 1 := (show |k| < 1 by simpa [Metric.mem_ball, Real.dist_eq] using hk).le
  have h := undamped_defect_remainder hk'
  change |U 0 - U k + Real.log 2 * k ^ 2 / 2| ≤ |k| ^ 4 at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hF 0, hF k, abs_pow]
  rw [show 2 * U 0 - 2 * U k + Real.log 2 * k ^ 2 =
    2 * (U 0 - U k + Real.log 2 * k ^ 2 / 2) by ring, abs_mul, abs_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Adding a point mass at zero sets the total mass of the kernel to any prescribed value and
leaves both its cosine-transform defect and its absolute second moment unchanged. -/
theorem alternating_fourier_kernel_add_mass (mass : ℝ) :
    let f := fun n : ℤ => (-1 : ℝ) ^ n.natAbs / (n.natAbs : ℝ) ^ 3
    let g := fun n : ℤ => f n + if n = 0 then mass - ∑' i, f i else 0
    let F := fun k : ℝ => ∑' n : ℤ, f n * Real.cos (k * (n : ℝ))
    let G := fun k : ℝ => ∑' n : ℤ, g n * Real.cos (k * (n : ℝ))
    g.Even ∧ (Summable fun n => |g n|) ∧ (∑' n, g n) = mass ∧
      (∑' n, ENNReal.ofReal ((n.natAbs : ℝ) ^ 2 * |g n|)) = ⊤ ∧
      ∀ k, G 0 - G k = F 0 - F k := by
  intro f g F G
  obtain ⟨_, hfe, hfs, hfm⟩ := alternating_fourier_kernel_absolute
  change f.Even at hfe
  change Summable (fun n => |f n|) at hfs
  change (∑' n, ENNReal.ofReal ((n.natAbs : ℝ) ^ 2 * |f n|)) = ⊤ at hfm
  let c := mass - ∑' i, f i
  let d (n : ℤ) := if n = 0 then c else 0
  have hd (n : ℤ) (hn : n ≠ 0) : d n = 0 := by simp [d, hn]
  have hds : Summable d := summable_of_ne_finset_zero (s := {0}) fun n hn =>
    hd n (by simpa using hn)
  have hdf : (∑' n, d n) = c := by
    rw [tsum_eq_single 0 hd]
    simp [d]
  have hG (k : ℝ) : G k = F k + c := by
    have hFsum : Summable (fun n : ℤ => f n * Real.cos (k * (n : ℝ))) :=
      hfs.of_norm_bounded fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hDsum : Summable (fun n : ℤ => d n * Real.cos (k * (n : ℝ))) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by rw [hd n (by simpa using hn), zero_mul])
    have hD : (∑' n : ℤ, d n * Real.cos (k * (n : ℝ))) = c := by
      rw [tsum_eq_single 0 (fun n hn => by rw [hd n hn, zero_mul])]
      simp [d]
    change (∑' n : ℤ, (f n + d n) * Real.cos (k * (n : ℝ))) = _
    simp only [add_mul]
    rw [hFsum.tsum_add hDsum, hD]
  refine ⟨fun n => ?_, ?_, ?_, ?_, fun k => ?_⟩
  · change f (-n) + d (-n) = f n + d n
    simp [hfe n, d]
  · exact hfs.of_abs.add hds |>.abs
  · change (∑' n, (f n + d n)) = mass
    rw [hfs.of_abs.tsum_add hds, hdf]
    dsimp [c]
    ring
  · rw [← hfm]
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · change ENNReal.ofReal ((n.natAbs : ℝ) ^ 2 * |f n + d n|) = _
      rw [hd n hn, add_zero]
  · rw [hG 0, hG k]
    ring

end PercLib.Analysis
