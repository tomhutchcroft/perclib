/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeStepCovariance
public import PercLib.Analysis.LatticeTiltFourierNearZero
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor bounds for lattice cosine transforms

This file gives a fourth-order Taylor bound for the cosine and applies it to
weighted Fourier sums on `ℤ^d`.
-/

@[expose] public section

open Finset Set
open scoped BigOperators

namespace PercLib.Analysis

/-- The fourth-order Taylor remainder for the cosine, with no restriction on the input. -/
theorem abs_cos_sub_one_sub_sq_div_two_le (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24 := by
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
  have hu : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc ht.symm
  obtain ⟨u, -, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (x := t) (x₀ := 0) (n := 3) ht.symm
      Real.contDiff_cos.contDiffOn
  have hpoly : taylorWithinEval Real.cos 3 (uIcc 0 t) 0 t = 1 - t ^ 2 / 2 := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv hu Real.contDiff_cos.contDiffAt left_mem_uIcc]
    norm_num [Real.iteratedDeriv_even_cos, Real.iteratedDeriv_odd_cos]
    ring
  rw [hpoly] at hrem
  rw [hrem, abs_div, abs_mul, abs_pow]
  have hderiv := Real.abs_iteratedDeriv_cos_le_one 4 u
  norm_num at hderiv ⊢
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have hpow : |t| ^ 4 = t ^ 4 := by
    rw [← abs_pow, abs_of_nonneg ht4]
  rw [hpow]
  nlinarith

private theorem dot_sq_le {d : ℕ} (k : Fin d → ℝ) (x : Fin d → ℤ) :
    (∑ i, k i * (x i : ℝ)) ^ 2 ≤
      (∑ i, k i ^ 2) * ∑ i, ((x i : ℤ) : ℝ) ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k fun i ↦ (x i : ℝ)

private theorem dot_pow_four_le {d : ℕ} (k : Fin d → ℝ) (x : Fin d → ℤ) :
    (∑ i, k i * (x i : ℝ)) ^ 4 ≤
      (∑ i, k i ^ 2) ^ 2 * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2 := by
  have h := dot_sq_le k x
  have hk : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx : 0 ≤ ∑ i, ((x i : ℤ) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg ((∑ i, k i ^ 2) * ∑ i, ((x i : ℤ) : ℝ) ^ 2 -
    (∑ i, k i * (x i : ℝ)) ^ 2)]

private theorem update_neg_involutive {d : ℕ} (j : Fin d) :
    Function.Involutive fun x : Fin d → ℤ => Function.update x j (-x j) := by
  intro x
  funext i
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Function.update_of_ne hij]

private def coordinatePerm {d : ℕ} (e : Equiv.Perm (Fin d)) :
    (Fin d → ℤ) ≃ (Fin d → ℤ) :=
  e.symm.arrowCongr (Equiv.refl ℤ)

@[simp]
private theorem coordinatePerm_apply {d : ℕ} (e : Equiv.Perm (Fin d)) (x : Fin d → ℤ) :
    coordinatePerm e x = x ∘ e := rfl

private theorem summable_abs_mul_coord_mul {d : ℕ} (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (h2 : Summable fun x => w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2) (i j : Fin d) :
    Summable fun x => |w x * ((x i : ℤ) : ℝ) * (x j : ℝ)| := by
  refine h2.of_nonneg_of_le (fun x ↦ abs_nonneg _) fun x ↦ ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hw x)]
  have hi : ((x i : ℤ) : ℝ) ^ 2 ≤ ∑ m, ((x m : ℤ) : ℝ) ^ 2 :=
    Finset.single_le_sum (fun m _ ↦ sq_nonneg (((x m : ℤ) : ℝ))) (Finset.mem_univ i)
  have hj : ((x j : ℤ) : ℝ) ^ 2 ≤ ∑ m, ((x m : ℤ) : ℝ) ^ 2 :=
    Finset.single_le_sum (fun m _ ↦ sq_nonneg (((x m : ℤ) : ℝ))) (Finset.mem_univ j)
  have habs : |((x i : ℤ) : ℝ)| * |((x j : ℤ) : ℝ)| ≤
      ∑ m, ((x m : ℤ) : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (|((x i : ℤ) : ℝ)| - |((x j : ℤ) : ℝ)|),
      sq_abs (((x i : ℤ) : ℝ)), sq_abs (((x j : ℤ) : ℝ))]
  calc
    w x * |((x i : ℤ) : ℝ)| * |((x j : ℤ) : ℝ)| =
        w x * (|((x i : ℤ) : ℝ)| * |((x j : ℤ) : ℝ)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left habs (hw x)

private theorem tsum_mul_dot_sq_eq_sum_matrix {d : ℕ} (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (h2 : Summable fun x => w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2) (k : Fin d → ℝ) :
    (∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 2) =
      ∑ i, ∑ j, (k i * k j) * ∑' x, w x * (x i : ℝ) * (x j : ℝ) := by
  have hs (i j : Fin d) : Summable fun x => w x * (x i : ℝ) * (x j : ℝ) :=
    (summable_abs_mul_coord_mul w hw h2 i j).of_abs
  have hterm (x : Fin d → ℤ) :
      w x * (∑ i, k i * (x i : ℝ)) ^ 2 =
        ∑ i, ∑ j, (k i * k j) * (w x * (x i : ℝ) * (x j : ℝ)) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun j _ ↦ (hs i j).mul_left _)]
    simp_rw [tsum_mul_left]
  · intro i _
    exact summable_sum fun j _ ↦ (hs i j).mul_left _

/-- Summing the scalar cosine remainder gives a fourth-order transform bound. -/
theorem abs_tsum_one_sub_cos_sub_half_tsum_sq_le {d : ℕ} (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : Summable w)
    (h4 : Summable fun x => w x * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2) (k : Fin d → ℝ) :
    |(∑' x, w x * (1 - Real.cos (∑ i, k i * (x i : ℝ)))) -
        (1 / 2) * ∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 2| ≤
      (1 / 24) * ∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 4 := by
  let q : ℝ := ∑ i, k i ^ 2
  let dot (x : Fin d → ℤ) : ℝ := ∑ i, k i * (x i : ℝ)
  let radius (x : Fin d → ℤ) : ℝ := ∑ i, ((x i : ℤ) : ℝ) ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hradius (x : Fin d → ℤ) : 0 ≤ radius x :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdot4le (x : Fin d → ℤ) :
      w x * dot x ^ 4 ≤ q ^ 2 * (w x * radius x ^ 2) := by
    dsimp only [q, dot, radius]
    calc
      _ ≤ w x * ((∑ i, k i ^ 2) ^ 2 *
          (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (dot_pow_four_le k x) (hw x)
      _ = _ := by ring
  have hdot4 : Summable fun x => w x * dot x ^ 4 :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hw x) (by positivity)) hdot4le
      (h4.mul_left (q ^ 2))
  have hdot2le (x : Fin d → ℤ) :
      w x * dot x ^ 2 ≤ q * (w x + w x * radius x ^ 2) := by
    have hd := dot_sq_le k x
    change dot x ^ 2 ≤ q * radius x at hd
    have hr : radius x ≤ 1 + radius x ^ 2 := by nlinarith [sq_nonneg (radius x - 1 / 2)]
    calc
      _ ≤ w x * (q * radius x) := mul_le_mul_of_nonneg_left hd (hw x)
      _ ≤ w x * (q * (1 + radius x ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hq) (hw x)
      _ = _ := by ring
  have hdot2 : Summable fun x => w x * dot x ^ 2 :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hw x) (sq_nonneg _)) hdot2le
      ((hsum.add h4).mul_left q)
  have hcosle (x : Fin d → ℤ) : w x * (1 - Real.cos (dot x)) ≤ 2 * w x := by
    have hc := Real.neg_one_le_cos (dot x)
    nlinarith [hw x]
  have hcos : Summable fun x => w x * (1 - Real.cos (dot x)) :=
    Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (hw x) (sub_nonneg.mpr (Real.cos_le_one _))) hcosle
      (hsum.mul_left 2)
  have hhalf : Summable fun x => (1 / 2) * (w x * dot x ^ 2) := hdot2.mul_left _
  have herror : Summable fun x =>
      w x * (1 - Real.cos (dot x)) - (1 / 2) * (w x * dot x ^ 2) := hcos.sub hhalf
  have hpoint (x : Fin d → ℤ) :
      |w x * (1 - Real.cos (dot x)) - (1 / 2) * (w x * dot x ^ 2)| ≤
        (1 / 24) * (w x * dot x ^ 4) := by
    have hscalar := abs_cos_sub_one_sub_sq_div_two_le (dot x)
    have heq : w x * (1 - Real.cos (dot x)) - (1 / 2) * (w x * dot x ^ 2) =
        -w x * (Real.cos (dot x) - (1 - dot x ^ 2 / 2)) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (hw x)]
    calc
      _ ≤ w x * (dot x ^ 4 / 24) := mul_le_mul_of_nonneg_left hscalar (hw x)
      _ = _ := by ring
  change |(∑' x, w x * (1 - Real.cos (dot x))) -
      (1 / 2) * ∑' x, w x * dot x ^ 2| ≤
    (1 / 24) * ∑' x, w x * dot x ^ 4
  rw [← tsum_mul_left, ← hcos.tsum_sub hhalf, ← tsum_mul_left, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm herror.norm).trans
    (Summable.tsum_le_tsum (fun x ↦ by simpa only [Real.norm_eq_abs] using hpoint x)
      herror.norm (hdot4.mul_left _))

/-- Reflection and permutation symmetry make the second-moment matrix a scalar matrix. -/
theorem tsum_mul_dot_sq_of_symmetric {d : ℕ} (w : (Fin d → ℤ) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h2 : Summable fun x => w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2)
    (hrefl : ∀ (j : Fin d) (x : Fin d → ℤ), w (Function.update x j (-x j)) = w x)
    (hperm : ∀ (e : Equiv.Perm (Fin d)) (x : Fin d → ℤ), w (x ∘ e) = w x)
    (k : Fin d → ℝ) :
    (∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 2) =
      (∑ i, k i ^ 2) / d * ∑' x, w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
  cases d with
  | zero => simp
  | succ n =>
      let i₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
      let M (i j : Fin (n + 1)) : ℝ := ∑' x, w x * (x i : ℝ) * (x j : ℝ)
      have hs (i j : Fin (n + 1)) : Summable fun x => w x * (x i : ℝ) * (x j : ℝ) :=
        (summable_abs_mul_coord_mul w hw h2 i j).of_abs
      have hcross (i j : Fin (n + 1)) (hij : i ≠ j) : M i j = 0 := by
        let ρ : Equiv.Perm (Fin (n + 1) → ℤ) := (update_neg_involutive i).toPerm _
        let f : (Fin (n + 1) → ℤ) → ℝ := fun x => w x * (x i : ℝ) * (x j : ℝ)
        have hρ := ρ.tsum_eq f
        have hρ_apply (x : Fin (n + 1) → ℤ) : f (ρ x) = -f x := by
          simp only [ρ, f, Function.Involutive.coe_toPerm, hrefl]
          simp [Ne.symm hij]
        simp_rw [hρ_apply, tsum_neg] at hρ
        change (∑' x, f x) = 0
        linarith
      have hdiag (i j : Fin (n + 1)) : M i i = M j j := by
        have hρ := (coordinatePerm (Equiv.swap i j)).tsum_eq
          (fun x : Fin (n + 1) → ℤ => w x * (x i : ℝ) ^ 2)
        have hρ' : M j j = M i i := by
          simpa only [coordinatePerm_apply, Function.comp_apply, hperm, Equiv.swap_apply_left,
            M, pow_two, mul_assoc] using hρ
        exact hρ'.symm
      have hradius :
          (∑' x, w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2) = ∑ i, M i i := by
        calc
          _ = ∑' x, ∑ i, w x * (x i : ℝ) ^ 2 := by
            apply tsum_congr
            intro x
            rw [Finset.mul_sum]
          _ = ∑ i, ∑' x, w x * (x i : ℝ) ^ 2 := by
            rw [Summable.tsum_finsetSum]
            intro i _
            simpa only [pow_two, mul_assoc] using hs i i
          _ = _ := by simp only [M, pow_two, mul_assoc]
      have hradius₀ :
          (∑' x, w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2) = (n + 1 : ℝ) * M i₀ i₀ := by
        rw [hradius]
        calc
          ∑ i, M i i = ∑ _i : Fin (n + 1), M i₀ i₀ :=
            Finset.sum_congr rfl fun i _ ↦ hdiag i i₀
          _ = _ := by simp
      have hexpand := tsum_mul_dot_sq_eq_sum_matrix w hw h2 k
      have hmatrix :
          (∑ i, ∑ j, (k i * k j) * M i j) = (∑ i, k i ^ 2) * M i₀ i₀ := by
        calc
          _ = ∑ i, (k i * k i) * M i i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_eq_single i]
            · intro j _ hji
              rw [hcross i j (Ne.symm hji), mul_zero]
            · simp
          _ = ∑ i, k i ^ 2 * M i₀ i₀ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hdiag i i₀]
            ring
          _ = _ := by rw [Finset.sum_mul]
      rw [hexpand, show (∑ i, ∑ j, (k i * k j) *
        ∑' x, w x * (x i : ℝ) * (x j : ℝ)) =
          ∑ i, ∑ j, (k i * k j) * M i j by rfl, hmatrix, hradius₀]
      field_simp
      norm_num [Nat.cast_add, Nat.cast_one]

/-- A fourth lattice moment controls the fourth moment of every linear projection. -/
theorem tsum_mul_dot_pow_four_le {d : ℕ} (w : (Fin d → ℤ) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h4 : Summable fun x => w x * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2) (k : Fin d → ℝ) :
    (∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 4) ≤
      (∑ i, k i ^ 2) ^ 2 * ∑' x, w x * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2 := by
  have hnonneg (x : Fin d → ℤ) : 0 ≤ w x * (∑ i, k i * (x i : ℝ)) ^ 4 :=
    mul_nonneg (hw x) (by positivity)
  have hle (x : Fin d → ℤ) :
      w x * (∑ i, k i * (x i : ℝ)) ^ 4 ≤
        (∑ i, k i ^ 2) ^ 2 * (w x * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2) := by
    calc
      _ ≤ w x * ((∑ i, k i ^ 2) ^ 2 *
          (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (dot_pow_four_le k x) (hw x)
      _ = _ := by ring
  have hright := h4.mul_left ((∑ i, k i ^ 2) ^ 2)
  have hleft : Summable fun x => w x * (∑ i, k i * (x i : ℝ)) ^ 4 :=
    Summable.of_nonneg_of_le hnonneg hle hright
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hleft hright

end PercLib.Analysis
