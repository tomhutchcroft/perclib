/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# A monotonicity counterexample for formal elimination

The two fair-bit fibres have increasing nonnegative input coefficients. After eliminating
the second bit, the coefficient of degree five decreases when the first bit is added.

## Main results

* `six_le_order_binomialSeries_half_subst_neg_sub`: the square root truncation.
* `formal_elimination_degree_five_counterexample`: the input and the two eliminated fibres.
-/

@[expose] public section

noncomputable section

open PowerSeries

namespace PercLib.Analysis

private theorem choose_half_two : Ring.choose (1 / 2 : ℚ) 2 = -(1 / 8 : ℚ) := by
  have h := Ring.choose_smul_choose (1 / 2 : ℚ) (n := 2) (k := 1) (by decide)
  norm_num [Ring.choose_one_right, nsmul_eq_mul] at h
  linarith

/-- Substituting the negative of a series of order at least two in the half-power
binomial series leaves the quadratic approximation exact through degree five. -/
theorem six_le_order_binomialSeries_half_subst_neg_sub {u : ℚ⟦X⟧} (hu : 2 ≤ u.order) :
    6 ≤ ((binomialSeries ℚ (1 / 2 : ℚ)).subst (-u) -
      (1 - C (1 / 2) * u - C (1 / 8) * u ^ 2)).order := by
  let p : ℚ⟦X⟧ := 1 + C (1 / 2) * X - C (1 / 8) * X ^ 2
  let b := binomialSeries ℚ (1 / 2 : ℚ)
  have hp : 3 ≤ (b - p).order := by
    apply nat_le_order
    intro n hn
    interval_cases n <;>
      norm_num [p, b, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow, Ring.choose_one_right,
        choose_half_two]
  have hneg : 2 ≤ (-u).order := by simpa only [order_neg] using hu
  have hz : u.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_of_lt_order 0 (lt_of_lt_of_le (by norm_num) hu)
  have hs : HasSubst (-u) := HasSubst.of_constantCoeff_zero (by
    rw [map_neg, ← PowerSeries.constantCoeff.eq_def, hz, neg_zero])
  have hsub : 6 ≤ PowerSeries.order ((b - p).subst (-u)) := by
    have hbound := PowerSeries.le_order_subst (-u) hs (b - p)
    rw [← order_eq_order, ← order_eq_order] at hbound
    exact (show (6 : ℕ∞) ≤ (-u).order * (b - p).order from
      (show (6 : ℕ∞) = 2 * 3 by decide) ▸ mul_le_mul' hneg hp).trans
      hbound
  rw [← coe_substAlgHom hs, map_sub] at hsub
  have hp' : substAlgHom hs p = 1 - C (1 / 2) * u - C (1 / 8) * u ^ 2 := by
    simp only [p, map_sub, map_add, map_one, map_mul, map_pow, substAlgHom_X]
    rw [show (substAlgHom hs : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧) (C (1 / 2)) = C (1 / 2) from
      (substAlgHom hs).commutes _, show (substAlgHom hs : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧)
        (C (1 / 8)) = C (1 / 8) from (substAlgHom hs).commutes _]
    ring
  simpa only [hp', coe_substAlgHom, b, order_eq_order] using hsub

private theorem coeff_five_elimination_eq_truncation {u v : ℚ⟦X⟧}
    (hu : 2 ≤ u.order) (hv : 2 ≤ v.order) :
    coeff 5 (1 - (binomialSeries ℚ (1 / 2 : ℚ)).subst (-u) *
      (binomialSeries ℚ (1 / 2 : ℚ)).subst (-v)) =
      coeff 5 (1 - (1 - C (1 / 2) * u - C (1 / 8) * u ^ 2) *
        (1 - C (1 / 2) * v - C (1 / 8) * v ^ 2)) := by
  let b := binomialSeries ℚ (1 / 2 : ℚ)
  let s := fun w : ℚ⟦X⟧ => b.subst (-w)
  let t := fun w : ℚ⟦X⟧ => 1 - C (1 / 2) * w - C (1 / 8) * w ^ 2
  change coeff 5 (1 - s u * s v) = coeff 5 (1 - t u * t v)
  have hd (w : ℚ⟦X⟧) (hw : 2 ≤ w.order) : (X : ℚ⟦X⟧) ^ 6 ∣ s w - t w := by
    rw [X_pow_dvd_iff]
    intro n hn
    have hbound := six_le_order_binomialSeries_half_subst_neg_sub hw
    rw [← order_eq_order] at hbound
    exact coeff_of_lt_order n ((show (n : ℕ∞) < 6 by exact_mod_cast hn).trans_le hbound)
  have hm : (X : ℚ⟦X⟧) ^ 6 ∣ (1 - s u * s v) - (1 - t u * t v) := by
    rw [show (1 - s u * s v) - (1 - t u * t v) =
      -((s u - t u) * s v + (s v - t v) * t u) by ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left (hd u hu) _)
      (dvd_mul_of_dvd_left (hd v hv) _))
  have h := X_pow_dvd_iff.mp hm 5 (by decide)
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

private theorem order_two_le_X_sq_add_X_cube :
    2 ≤ (((X : ℚ⟦X⟧) ^ 2) + X ^ 3).order := by
  exact (le_min (by simp [order_X_pow]) (by norm_num [order_X_pow])).trans
    (min_order_le_order_add _ _)

/-- The input on the Boolean square has nonnegative, increasing coefficients. With both
bits fair, eliminating bit two pairs `∅` with `{2}` and `{1}` with `{1,2}`.
The two resulting coefficients are respectively one quarter and zero. -/
theorem formal_elimination_degree_five_counterexample :
    let F (S : Finset (Fin 2)) : ℚ⟦X⟧ :=
      if 1 ∈ S then X ^ 2 + X ^ 3 else if 0 ∈ S then X ^ 2 else 0
    let root (u : ℚ⟦X⟧) := (binomialSeries ℚ (1 / 2 : ℚ)).subst (-u)
    let eliminated (S : Finset (Fin 2)) := 1 - root (F S) * root (F (insert 1 S))
    (∀ n S, 0 ≤ coeff n (F S)) ∧
      (∀ n, Monotone (fun S => coeff n (F S))) ∧
      coeff 5 (eliminated ∅) = 1 / 4 ∧
      coeff 5 (eliminated {0}) = 0 ∧
      coeff 5 (eliminated {0}) - coeff 5 (eliminated ∅) = -(1 / 4 : ℚ) := by
  intro F root eliminated
  have hx (n k : ℕ) : 0 ≤ coeff n ((X : ℚ⟦X⟧) ^ k) := by
    rw [coeff_X_pow]
    split <;> positivity
  refine ⟨?_, ?_, ?_⟩
  · intro n S
    by_cases h₁ : (1 : Fin 2) ∈ S
    · simpa only [F, h₁, ite_true, map_add] using add_nonneg (hx n 2) (hx n 3)
    by_cases h₀ : (0 : Fin 2) ∈ S
    · simpa only [F, h₁, h₀, ite_false, ite_true] using hx n 2
    · simp [F, h₁, h₀]
  · intro n S T hST
    by_cases h₁ : (1 : Fin 2) ∈ S
    · simp [F, h₁, hST h₁]
    by_cases h₀ : (0 : Fin 2) ∈ S
    · by_cases hT : (1 : Fin 2) ∈ T
      · simp only [F, h₀, h₁, hT, ite_true, ite_false, map_add]
        exact le_add_of_nonneg_right (hx n 3)
      · simp [F, h₀, h₁, hT, hST h₀]
    · simp only [F, h₁, h₀, ite_false, map_zero]
      split_ifs <;> try simp only [map_add, map_zero]
      all_goals first | exact add_nonneg (hx n 2) (hx n 3) | exact hx n 2 | rfl
  · have hen : coeff 5 (eliminated ∅) = 1 / 4 := by
      have he : eliminated ∅ = 1 - root 0 * root (X ^ 2 + X ^ 3) := by
        simp [eliminated, F]
      rw [he, coeff_five_elimination_eq_truncation (by simp) order_two_le_X_sq_add_X_cube]
      norm_num [pow_two, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, coeff_X, coeff_X_pow, coeff_one]
    have hin : coeff 5 (eliminated {0}) = 0 := by
      have he : eliminated {0} = 1 - root (X ^ 2) * root (X ^ 2 + X ^ 3) := by
        simp [eliminated, F]
      rw [he, coeff_five_elimination_eq_truncation (by simp [order_X_pow])
        order_two_le_X_sq_add_X_cube]
      norm_num [pow_two, coeff_C_mul, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, coeff_X, coeff_X_pow, coeff_one]
    exact ⟨hen, hin, by rw [hen, hin, zero_sub]⟩

end PercLib.Analysis
