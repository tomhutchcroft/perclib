/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.SpreadOutWalk.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Fourier symbol of the punctured box walk

## Main results

* `boxStep_symbol_eq_prod`: the product formula.
* `one_sub_boxStep_symbol_ge` and `one_sub_boxStep_symbol_le`: the two bounds on the gap.
* `abs_boxStep_symbol_le`: the absolute symbol bound away from the exceptional period-two walk.
* `tsum_boxStep_mul_sum_sq` and `abs_boxStep_symbol_taylor_le`: the exact second moment and
  the fourth-order Taylor remainder.
-/

@[expose] public section

namespace PercLib.Analysis

private theorem sum_exp_int_box (L : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Complex.exp (((t * (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ((∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Real.cos (t * (n : ℝ)) : ℝ) : ℂ) := by
  classical
  let s := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hneg : ∑ n ∈ s, Real.sin (t * (n : ℝ)) =
      ∑ n ∈ s, Real.sin (t * ((-n : ℤ) : ℝ)) := by
    refine Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [s, Finset.mem_Icc] at hn ⊢
      omega
    · intro a _ b _ h
      omega
    · intro n hn
      have hmem : -n ∈ s := by
        simp only [s, Finset.mem_Icc] at hn ⊢
        omega
      exact ⟨-n, hmem, neg_neg n⟩
    · intro n hn
      simp
  have hsin : ∑ n ∈ s, Real.sin (t * (n : ℝ)) = 0 := by
    simp only [Int.cast_neg, mul_neg, Real.sin_neg, Finset.sum_neg_distrib] at hneg
    linarith
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  · simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] using hsin

private theorem sum_int_box_eq_range (L : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f n =
      ∑ n ∈ Finset.range (2 * L + 1), f ((n : ℤ) - L) := by
  have h : ((L : ℤ) + 1 - (-(L : ℤ))).toNat = 2 * L + 1 := by omega
  rw [Int.Icc_eq_finset_map, h, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro n _
  change f (-(L : ℤ) + n) = f ((n : ℤ) - L)
  congr 1
  omega

private theorem sum_range_sub_sq (n : ℕ) (a : ℝ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) - a) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 -
        a * (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * a ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The sum of the squared integers in the symmetric interval. -/
theorem sum_sq_int_box (L : ℕ) :
    ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (n : ℝ) ^ 2 =
      (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 3 := by
  rw [sum_int_box_eq_range]
  simp_rw [Int.cast_sub, Int.cast_natCast, sum_range_sub_sq]
  push_cast
  ring

private theorem sin_mul_sum_cos_int_box (L : ℕ) (t : ℝ) :
    Real.sin (t / 2) * (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Real.cos (t * (n : ℝ))) =
      Real.sin ((2 * (L : ℝ) + 1) * t / 2) := by
  rw [sum_int_box_eq_range]
  simp_rw [Int.cast_sub, Int.cast_natCast, mul_sub, sub_eq_add_neg]
  rw [Real.sin_mul_sum_cos]
  push_cast
  rw [show (2 * (L : ℝ) + 1 - 1) * t / 2 + -(t * (L : ℝ)) = 0 by ring]
  simp

private theorem abs_sum_cos_int_box_and_lower (L : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (htπ : t ≤ Real.pi) :
    let B := 2 * (L : ℝ) + 1
    let S := ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Real.cos (t * (n : ℝ))
    |S| ≤ B * (1 - min ((L : ℝ) ^ 2 * t ^ 2) 1 / 24) ∧ -(B / 2) ≤ S := by
  dsimp only
  set B := 2 * (L : ℝ) + 1
  set s := Finset.Icc (-(L : ℤ)) (L : ℤ)
  set S := ∑ n ∈ s, Real.cos (t * (n : ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : (s.card : ℝ) = B := by
    have hn : s.card = 2 * L + 1 := by dsimp [s]; rw [Int.card_Icc]; omega
    rw [hn]
    push_cast
    rfl
  have hsin := sin_mul_sum_cos_int_box L t
  change Real.sin (t / 2) * S = Real.sin (B * t / 2) at hsin
  by_cases hsmall : B * t / 2 ≤ Real.pi
  · have hS : 0 ≤ S := by
      rcases ht.eq_or_lt with ht₀ | ht₀
      · simp [S, ← ht₀]
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < t / 2)
          (by linarith [Real.pi_pos])
        exact nonneg_of_mul_nonneg_right (hsin ▸ Real.sin_nonneg_of_nonneg_of_le_pi
          (by positivity) hsmall) hpos
    rw [abs_of_nonneg hS]
    refine ⟨?_, by linarith⟩
    have hLt : (L : ℝ) * t ≤ Real.pi := by
      dsimp [B] at hsmall
      linarith
    have hbound : S ≤ ∑ n ∈ s, (1 - (t * (n : ℝ)) ^ 2 / 8) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : |(n : ℝ)| ≤ (L : ℝ) := by
        exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hn)
      have hadd : |t * (n : ℝ)| ≤ Real.pi := by
        rw [abs_mul, abs_of_nonneg ht]
        exact (mul_le_mul_of_nonneg_left hn' ht).trans (by simpa only [mul_comm] using hLt)
      have hcoef : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
        nlinarith [Real.pi_lt_four, sq_nonneg (Real.pi - 4)]
      exact (Real.cos_le_one_sub_mul_cos_sq hadd).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (t * (n : ℝ)))])
    simp_rw [mul_pow, div_eq_mul_inv, mul_assoc] at hbound
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, mul_one,
      ← Finset.mul_sum, show s = Finset.Icc (-(L : ℤ)) (L : ℤ) from rfl,
      ← Finset.sum_mul, sum_sq_int_box] at hbound
    have hquad : (L : ℝ) ^ 2 * t ^ 2 ≤ (L : ℝ) * ((L : ℝ) + 1) * t ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sq_nonneg t)]
    have hmin := (min_le_left ((L : ℝ) ^ 2 * t ^ 2) (1 : ℝ)).trans hquad
    have hmul := mul_le_mul_of_nonneg_left hmin hB.le
    dsimp [B] at *
    nlinarith
  · have hlow : 2 ≤ B * Real.sin (t / 2) := by
      have hsinlb := Real.mul_le_sin (x := t / 2) (by positivity) (by linarith)
      calc
        2 ≤ B * (2 / Real.pi * (t / 2)) := by
          field_simp [Real.pi_ne_zero]
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hsinlb hB.le
    have hpos : 0 < Real.sin (t / 2) := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hB.le h]
    have habs : |S| ≤ B / 2 := by
      have h₁ : Real.sin (t / 2) * |S| ≤ 1 := by
        rw [← abs_of_pos hpos, ← abs_mul, hsin]
        exact Real.abs_sin_le_one _
      have h₂ := mul_le_mul_of_nonneg_right hlow (abs_nonneg S)
      nlinarith [mul_le_mul_of_nonneg_left h₁ hB.le]
    refine ⟨habs.trans ?_, (abs_le.mp habs).1⟩
    exact le_trans (show B / 2 ≤ B * (1 / 2) by ring_nf; rfl) (mul_le_mul_of_nonneg_left
      (by linarith [min_le_right ((L : ℝ) ^ 2 * t ^ 2) (1 : ℝ)]) hB.le)

/-- The box symbol is the product of one-dimensional cosine sums, with the origin removed. -/
theorem boxStep_symbol_eq_prod (d L : ℕ) (k : Fin d → ℝ) :
    (∑' z, boxStep d L z * Real.cos (∑ i, k i * (z i : ℝ))) =
      ((∏ i, ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Real.cos (k i * (n : ℝ))) - 1) /
        (((2 * L + 1) ^ d - 1 : ℕ) : ℝ) := by
  classical
  let s := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let box := Fintype.piFinset (fun _ : Fin d ↦ s)
  have hbox (z : Fin d → ℤ) : z ∈ box ↔ ∀ i, |z i| ≤ (L : ℤ) := by
    simp only [box, s, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hzero : 0 ∈ box := (hbox 0).2 (by simp)
  have hprod :
      ∑ z ∈ box, Real.cos (∑ i, k i * (z i : ℝ)) =
        ∏ i, ∑ n ∈ s, Real.cos (k i * (n : ℝ)) := by
    have heq :
        ∑ z ∈ box, Complex.exp (((∑ i, k i * (z i : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((∏ i, ∑ n ∈ s, Real.cos (k i * (n : ℝ)) : ℝ) : ℂ) := by
      calc
        _ = ∑ z ∈ box, ∏ i, Complex.exp (((k i * (z i : ℝ) : ℝ) : ℂ) * Complex.I) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
        _ = _ := by
          rw [show box = Fintype.piFinset (fun _ : Fin d ↦ s) from rfl]
          rw [Finset.sum_prod_piFinset s
            (fun i n ↦ Complex.exp (((k i * (n : ℝ) : ℝ) : ℂ) * Complex.I))]
          simp_rw [show s = Finset.Icc (-(L : ℤ)) (L : ℤ) from rfl,
            sum_exp_int_box L, ← Complex.ofReal_prod]
    simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using
      congrArg Complex.re heq
  rw [tsum_eq_sum (s := box.erase 0) (fun z hz ↦ by
    rw [boxStep_apply, ite_eq_right (fun h ↦ hz (Finset.mem_erase.mpr
      ⟨h.1, (hbox z).2 h.2⟩)), zero_mul])]
  calc
    _ = ∑ z ∈ box.erase 0,
        (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ * Real.cos (∑ i, k i * (z i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
      rw [boxStep_apply, ite_eq_left ⟨hne, (hbox z).1 hmem⟩]
    _ = _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm, ← hprod]
      congr 1
      have h := Finset.sum_erase_add box
        (fun z : Fin d → ℤ ↦ Real.cos (∑ i, k i * (z i : ℝ))) hzero
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
        Real.cos_zero] at h
      linarith

private theorem abs_prod_le_abs_factor {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ i, |v i| ≤ 1) (j : Fin d) : |∏ i, v i| ≤ |v j| := by
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
    (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hv i))

private theorem boxStep_symbol_bounds {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (k : Fin d → ℝ) (hk : ∀ i, |k i| ≤ Real.pi) :
    let q := min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1
    let symbol := ∑' z, boxStep d L z * Real.cos (∑ i, k i * (z i : ℝ))
    q / (24 * (d : ℝ)) ≤ 1 - symbol ∧ (d ≠ 1 ∨ L ≠ 1 → -(7 / 8 : ℝ) ≤ symbol) := by
  classical
  dsimp only
  set B := 2 * (L : ℝ) + 1
  set v : Fin d → ℝ := fun i ↦
    (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Real.cos (k i * (n : ℝ))) / B
  set q := min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1
  have hd₀ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hL₀ : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hB : 1 < B := by dsimp [B]; linarith
  have hN : 1 < B ^ d := one_lt_pow₀ hB (by omega)
  have hv (i : Fin d) :
      |v i| ≤ 1 - min ((L : ℝ) ^ 2 * k i ^ 2) 1 / 24 ∧ -(1 / 2 : ℝ) ≤ v i := by
    have h := abs_sum_cos_int_box_and_lower L |k i| (abs_nonneg _) (hk i)
    have hcos (n : ℤ) : Real.cos (|k i| * (n : ℝ)) = Real.cos (k i * (n : ℝ)) := by
      rcases le_total 0 (k i) with hi | hi
      · rw [abs_of_nonneg hi]
      · rw [abs_of_nonpos hi, neg_mul, Real.cos_neg]
    simp only [hcos, sq_abs] at h
    refine ⟨?_, ?_⟩
    · dsimp only [v]
      rw [abs_div, abs_of_pos (zero_lt_one.trans hB), div_le_iff₀ (zero_lt_one.trans hB)]
      simpa only [B, mul_comm] using h.1
    · exact (le_div_iff₀ (zero_lt_one.trans hB)).2 (by linarith [h.2])
  have hv₁ (i : Fin d) : |v i| ≤ 1 := (hv i).1.trans (by
    have : 0 ≤ min ((L : ℝ) ^ 2 * k i ^ 2) 1 := by positivity
    linarith)
  have hsym :
      (∑' z, boxStep d L z * Real.cos (∑ i, k i * (z i : ℝ))) =
        (B ^ d * (∏ i, v i) - 1) / (B ^ d - 1) := by
    rw [boxStep_symbol_eq_prod]
    have hcast : (((2 * L + 1) ^ d - 1 : ℕ) : ℝ) = B ^ d - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
      push_cast
      rfl
    rw [hcast]
    congr 2
    rw [show B ^ d = ∏ _i : Fin d, B by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [v]
    field_simp
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ k i ^ 2) hne
  have hs : ∑ i, k i ^ 2 ≤ (d : ℝ) * k j ^ 2 := by
    simpa using Finset.sum_le_sum (fun i hi ↦ hj i hi)
  have hqj : q / (d : ℝ) ≤ min ((L : ℝ) ^ 2 * k j ^ 2) 1 := by
    rw [le_min_iff, div_le_iff₀ (zero_lt_one.trans_le hd₀), div_le_iff₀
      (zero_lt_one.trans_le hd₀)]
    constructor
    · have h := mul_le_mul_of_nonneg_left hs (sq_nonneg (L : ℝ))
      have hq := min_le_left ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) (1 : ℝ)
      dsimp only [q]
      convert hq.trans h using 1; ring
    · rw [one_mul]
      exact (min_le_right ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) (1 : ℝ)).trans hd₀
  have hP : (∏ i, v i) ≤ 1 - q / (24 * (d : ℝ)) := by
    have hh := (le_abs_self (∏ i, v i)).trans ((abs_prod_le_abs_factor v hv₁ j).trans
      (hv j).1)
    have hqj' : q / (24 * (d : ℝ)) = q / (d : ℝ) / 24 := by ring
    rw [hqj']
    linarith
  rw [hsym]
  constructor
  · rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr hN)]
    have h := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ B ^ d)
    have hq : 0 ≤ q / (24 * (d : ℝ)) := by dsimp [q]; positivity
    nlinarith
  · intro hex
    have hPlower : -(1 / 2 : ℝ) ≤ ∏ i, v i := by
      by_cases hneg : ∃ j, v j < 0
      · obtain ⟨j, hj⟩ := hneg
        have ha := abs_prod_le_abs_factor v hv₁ j
        rw [abs_of_neg hj] at ha
        exact ((abs_le.mp (ha.trans (by linarith [(hv j).2] : -v j ≤ 1 / 2))).1)
      · push Not at hneg
        exact (by norm_num : -(1 / 2 : ℝ) ≤ 0).trans (Finset.prod_nonneg fun i _ ↦ hneg i)
    have hN₅ : 5 ≤ B ^ d := by
      rcases hex with h | h
      · have hB₃ : 3 ≤ B := by dsimp [B]; linarith
        have hpow : B ^ 2 ≤ B ^ d := pow_le_pow_right₀ hB.le (by omega)
        nlinarith
      · have hL₂ : 2 ≤ (L : ℝ) := by exact_mod_cast (show 2 ≤ L by omega)
        have hpow : B ^ 1 ≤ B ^ d := pow_le_pow_right₀ hB.le hd
        rw [pow_one] at hpow
        dsimp [B] at hpow
        linarith
    rw [le_div_iff₀ (sub_pos.mpr hN)]
    have hh := mul_le_mul_of_nonneg_left hPlower (by positivity : 0 ≤ B ^ d)
    nlinarith

/-- A quadratic lower bound on the spectral gap, uniform over box radii. -/
theorem one_sub_boxStep_symbol_ge (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > 0, ∀ L : ℕ, 1 ≤ L → ∀ k : Fin d → ℝ, (∀ i, |k i| ≤ Real.pi) →
      c * min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1
        ≤ 1 - ∑' z, boxStep d L z * Real.cos (∑ i, k i * (z i : ℝ)) := by
  refine ⟨(24 * (d : ℝ))⁻¹, by positivity, ?_⟩
  intro L hL k hk
  simpa only [div_eq_mul_inv, mul_comm] using (boxStep_symbol_bounds hd hL k hk).1

/-- The absolute symbol has a uniform quadratic gap for every non-bipartite box walk. -/
theorem abs_boxStep_symbol_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ c > 0, ∀ L : ℕ, 1 ≤ L → (d ≠ 1 ∨ L ≠ 1) →
      ∀ k : Fin d → ℝ, (∀ i, |k i| ≤ Real.pi) →
        |∑' z, boxStep d L z * Real.cos (∑ i, k i * (z i : ℝ))|
          ≤ 1 - c * min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1 := by
  refine ⟨(24 * (d : ℝ))⁻¹, by positivity, ?_⟩
  intro L hL hex k hk
  have h := boxStep_symbol_bounds hd hL k hk
  rw [abs_le]
  have hd₀ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hq : min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1 / (24 * (d : ℝ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [min_le_right ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) (1 : ℝ)]
  constructor
  · rw [mul_comm, ← div_eq_mul_inv]
    linarith [h.2 hex]
  · rw [mul_comm, ← div_eq_mul_inv]
    linarith [h.1]

/-- The Fourier symbol gap is bounded above by a quadratic, uniformly in the box radius. -/
theorem one_sub_boxStep_symbol_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (k : Fin d → ℝ) :
    1 - ∑' z, boxStep d L z * Real.cos (∑ i, k i * (z i : ℝ))
      ≤ ((d : ℝ) / 2) * (L : ℝ) ^ 2 * ∑ i, k i ^ 2 := by
  classical
  let box := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hbox (z : Fin d → ℤ) : z ∈ box ↔ ∀ i, |z i| ≤ (L : ℤ) := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hout (z : Fin d → ℤ) (hz : z ∉ box) : boxStep d L z = 0 := by
    rw [boxStep_apply, ite_eq_right]
    exact fun h ↦ hz ((hbox z).2 h.2)
  have hmass : ∑ z ∈ box, boxStep d L z = 1 := by
    exact (tsum_eq_sum hout).symm.trans (tsum_boxStep hd hL)
  rw [tsum_eq_sum (s := box) (fun z hz ↦ by rw [hout z hz, zero_mul]), ← hmass,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ box, boxStep d L z *
        (((d : ℝ) / 2) * (L : ℝ) ^ 2 * ∑ i, k i ^ 2) := by
      apply Finset.sum_le_sum
      intro z hz
      have hzsq (i : Fin d) : (z i : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
        have hi : |(z i : ℝ)| ≤ (L : ℝ) := by exact_mod_cast (hbox z).1 hz i
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      have hsum : ∑ i, (z i : ℝ) ^ 2 ≤ (d : ℝ) * (L : ℝ) ^ 2 := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hzsq i)
      have hdot := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k
        (fun i ↦ (z i : ℝ))).trans
        (mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      rw [← mul_one_sub]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.one_sub_sq_div_two_le_cos (x := ∑ i, k i * (z i : ℝ))])
        (boxStep_nonneg d L z)
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

private theorem tsum_boxStep_mul_eq_full_box {d L : ℕ} (f : (Fin d → ℤ) → ℝ)
    (hf : f 0 = 0) :
    ∑' z, boxStep d L z * f z =
      (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ *
        ∑ z ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)), f z := by
  classical
  let box := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ))
  have hbox (z : Fin d → ℤ) : z ∈ box ↔ ∀ i, |z i| ≤ (L : ℤ) := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  rw [tsum_eq_sum (s := box) (fun z hz ↦ by
    rw [boxStep_apply, ite_eq_right (fun h ↦ hz ((hbox z).2 h.2)), zero_mul]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : z = 0
  · simp [h, hf]
  · rw [boxStep_apply, ite_eq_left ⟨h, (hbox z).1 hz⟩]

private theorem sum_box_coordinate_sq {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (i : Fin d) :
    (∑ z ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)), (z i : ℝ) ^ 2) =
      (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) ^ d / 3 := by
  let s := Finset.Icc (-(L : ℤ)) (L : ℤ)
  change ∑ z ∈ Fintype.piFinset (fun _ : Fin d ↦ s), (z i : ℝ) ^ 2 = _
  have hcard : s.card = 2 * L + 1 := by dsimp [s]; rw [Int.card_Icc]; omega
  rw [Fintype.sum_piFinset_apply (fun n : ℤ ↦ (n : ℝ) ^ 2), Fintype.card_fin,
    nsmul_eq_mul, hcard, show s = Finset.Icc (-(L : ℤ)) (L : ℤ) from rfl, sum_sq_int_box]
  push_cast
  conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  ring

private theorem sum_box_cross {d L : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∑ z ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)),
      (z i : ℝ) * (z j : ℝ) = 0 := by
  classical
  let box := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ))
  let flip : (Fin d → ℤ) → (Fin d → ℤ) := fun z l ↦ if l = i then -z l else z l
  have hflip (z : Fin d → ℤ) : flip (flip z) = z := by
    funext l
    by_cases hl : l = i <;> simp [flip, hl]
  have hmem (z : Fin d → ℤ) (hz : z ∈ box) : flip z ∈ box := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le] at hz ⊢
    intro l
    by_cases hl : l = i <;> simpa [flip, hl] using hz l
  have heq : ∑ z ∈ box, (z i : ℝ) * (z j : ℝ) =
      ∑ z ∈ box, -((z i : ℝ) * (z j : ℝ)) := by
    refine Finset.sum_bij (fun z _ ↦ flip z) hmem ?_ ?_ ?_
    · intro a _ b _ h
      simpa only [hflip] using congrArg flip h
    · exact fun z hz ↦ ⟨flip z, hmem z hz, hflip z⟩
    · intro z _
      simp [flip, hij.symm]
  rw [Finset.sum_neg_distrib] at heq
  linarith

private theorem sum_box_dot_sq {d : ℕ} (hd : 1 ≤ d) (L : ℕ) (k : Fin d → ℝ) :
    (∑ z ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)),
      (∑ i, k i * (z i : ℝ)) ^ 2) =
      ((L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) ^ d / 3) * ∑ i, k i ^ 2 := by
  classical
  let box := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ))
  change ∑ z ∈ box, (∑ i, k i * (z i : ℝ)) ^ 2 = _
  calc
    _ = ∑ z ∈ box, ∑ i, ∑ j, (k i * k j) * ((z i : ℝ) * (z j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (k i * k j) * ∑ z ∈ box, (z i : ℝ) * (z j : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        rw [sum_box_coordinate_sq hd L i]
        ring
      · intro j _ hji
        rw [sum_box_cross hji.symm, mul_zero]
      · simp

/-- The exact second moment of the punctured box step law. -/
theorem tsum_boxStep_mul_sum_sq {d : ℕ} (hd : 1 ≤ d) (L : ℕ) :
    (∑' z, boxStep d L z * ∑ i, (z i : ℝ) ^ 2) =
      (d : ℝ) * L * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) ^ d /
        (3 * (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)) := by
  rw [tsum_boxStep_mul_eq_full_box _ (by simp), Finset.sum_comm]
  simp_rw [sum_box_coordinate_sq hd L]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem abs_one_sub_cos_sub_sq_div_two_le (x : ℝ) :
    |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 24 := by
  let y := x / 2
  have hcos : Real.cos x = 1 - 2 * Real.sin y ^ 2 := by
    rw [show x = 2 * y by dsimp [y]; ring, Real.cos_two_mul_eq_one_sub]
  rw [hcos, show 1 - (1 - 2 * Real.sin y ^ 2) - x ^ 2 / 2 =
    2 * (Real.sin y - y) * (Real.sin y + y) by dsimp [y]; ring]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm (Real.sin y) y]
  have hadd : |Real.sin y + y| ≤ 2 * |y| := by
    linarith [(abs_add_le (Real.sin y) y).trans
      (add_le_add_left (Real.abs_sin_le_abs (x := y)) _)]
  calc
    _ ≤ (2 * (|y| ^ 3 / 6)) * (2 * |y|) := by
      gcongr
      exact Real.abs_sub_sin_le _
    _ = _ := by
      -- Convert the even power of the absolute value back to an ordinary power.
      have heven : |y| ^ 4 = y ^ 4 := by simp only [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
      calc
        _ = |y| ^ 4 * (2 / 3) := by ring
        _ = _ := by rw [heven]; dsimp [y]; ring

/-- The fourth-order error after subtracting the isotropic quadratic part of the symbol. -/
theorem abs_boxStep_symbol_taylor_le {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (k : Fin d → ℝ) :
    |1 - (∑' z, boxStep d L z * Real.cos (∑ i, k i * (z i : ℝ))) -
      (∑' z, boxStep d L z * ∑ i, (z i : ℝ) ^ 2) / (2 * (d : ℝ)) * (∑ i, k i ^ 2)|
      ≤ ((d : ℝ) ^ 2 / 24) * (L : ℝ) ^ 4 * (∑ i, k i ^ 2) ^ 2 := by
  classical
  let box := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ))
  let t : (Fin d → ℤ) → ℝ := fun z ↦ ∑ i, k i * (z i : ℝ)
  have hbox (z : Fin d → ℤ) : z ∈ box ↔ ∀ i, |z i| ≤ (L : ℤ) := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hout (z : Fin d → ℤ) (hz : z ∉ box) : boxStep d L z = 0 := by
    rw [boxStep_apply, ite_eq_right]
    exact fun h ↦ hz ((hbox z).2 h.2)
  have hsum (f : (Fin d → ℤ) → ℝ) :
      (∑' z, boxStep d L z * f z) = ∑ z ∈ box, boxStep d L z * f z :=
    tsum_eq_sum (fun z hz ↦ by rw [hout z hz, zero_mul])
  have hmass : ∑ z ∈ box, boxStep d L z = 1 :=
    (tsum_eq_sum hout).symm.trans (tsum_boxStep hd hL)
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hquad : (∑ z ∈ box, boxStep d L z * (t z ^ 2 / 2)) =
      (∑' z, boxStep d L z * ∑ i, (z i : ℝ) ^ 2) / (2 * (d : ℝ)) * (∑ i, k i ^ 2) := by
    rw [← hsum, tsum_boxStep_mul_eq_full_box _ (by simp [t]), tsum_boxStep_mul_sum_sq hd]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change _ * ((∑ z ∈ box, t z ^ 2) * (2 : ℝ)⁻¹) = _
    rw [show (∑ z ∈ box, t z ^ 2) = _ from sum_box_dot_sq hd L k]
    field_simp
  change |1 - (∑' z, boxStep d L z * Real.cos (t z)) - _| ≤ _
  rw [hsum, ← hquad, ← hmass, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ box, |boxStep d L z * (1 - Real.cos (t z) - t z ^ 2 / 2)| := by
      simp_rw [mul_sub, mul_one]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ box, boxStep d L z *
        (((d : ℝ) ^ 2 / 24) * (L : ℝ) ^ 4 * (∑ i, k i ^ 2) ^ 2) := by
      apply Finset.sum_le_sum
      intro z hz
      have hzsq (i : Fin d) : (z i : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
        have hi : |(z i : ℝ)| ≤ (L : ℝ) := by exact_mod_cast (hbox z).1 hz i
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      have hsum_z : ∑ i, (z i : ℝ) ^ 2 ≤ (d : ℝ) * (L : ℝ) ^ 2 := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hzsq i)
      have hdot := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k
        (fun i ↦ (z i : ℝ))).trans
        (mul_le_mul_of_nonneg_left hsum_z (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hfour := pow_le_pow_left₀ (sq_nonneg _) hdot 2
      rw [abs_mul, abs_of_nonneg (boxStep_nonneg d L z)]
      refine mul_le_mul_of_nonneg_left ((abs_one_sub_cos_sub_sq_div_two_le _).trans ?_)
        (boxStep_nonneg d L z)
      dsimp only [t]
      nlinarith
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

/-- In the exceptional one-dimensional unit box the walk alternates parity. -/
theorem boxStep_symbol_one_one_pi :
    (∑' z, boxStep 1 1 z * Real.cos (∑ i : Fin 1, Real.pi * (z i : ℝ))) = -1 := by
  rw [boxStep_symbol_eq_prod]
  have h : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  norm_num [Fin.prod_univ_one, h, Real.cos_neg, Real.cos_pi]

end PercLib.Analysis
