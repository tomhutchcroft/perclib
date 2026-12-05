/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniform steps on a punctured integer box

The step weight is constant on the nonzero lattice points of the sup-norm box and zero
elsewhere.

## Main results

* `boxStep_nonneg` and `tsum_boxStep`: nonnegativity and normalization.
* `boxStep_comp_perm` and `boxStep_sign`: coordinate symmetry.
-/

@[expose] public section

namespace PercLib.Analysis

/-- The uniform step weight on the nonzero points of the integer box of radius `L`.
For a box with no nonzero points the weight is identically zero. -/
noncomputable def boxStep (d L : ℕ) (z : Fin d → ℤ) : ℝ := by
  classical
  exact if z ≠ 0 ∧ ∀ i, |z i| ≤ (L : ℤ) then (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ else 0

open Classical in
theorem boxStep_apply (d L : ℕ) (z : Fin d → ℤ) :
    boxStep d L z =
      (if z ≠ 0 ∧ ∀ i, |z i| ≤ (L : ℤ) then (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹
        else 0 : ℝ) := by
  classical
  rfl

@[simp] theorem boxStep_zero (d L : ℕ) : boxStep d L 0 = 0 := by
  classical
  simp [boxStep_apply]

theorem boxStep_nonneg (d L : ℕ) (z : Fin d → ℤ) : 0 ≤ boxStep d L z := by
  classical
  rw [boxStep_apply]
  split_ifs <;> positivity

theorem boxStep_comp_perm (d L : ℕ) (z : Fin d → ℤ) (e : Equiv.Perm (Fin d)) :
    boxStep d L (z ∘ e) = boxStep d L z := by
  classical
  have hzero : z ∘ e = 0 ↔ z = 0 := by
    constructor
    · intro h
      funext i
      obtain ⟨j, rfl⟩ := e.surjective i
      exact congrFun h j
    · rintro rfl
      rfl
  have hbox : (∀ i, |(z ∘ e) i| ≤ (L : ℤ)) ↔ ∀ i, |z i| ≤ (L : ℤ) := by
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := e.surjective i
      exact h j
    · exact fun h i ↦ h (e i)
  simp only [boxStep_apply, ne_eq, hzero, hbox]

theorem boxStep_sign (d L : ℕ) (z : Fin d → ℤ) (s : Fin d → Bool) :
    boxStep d L (fun i ↦ if s i then -z i else z i) = boxStep d L z := by
  classical
  have hzero : (fun i ↦ if s i then -z i else z i) = 0 ↔ z = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    exact forall_congr' fun i ↦ by cases s i <;> simp
  have habs (i : Fin d) : |(if s i then -z i else z i)| = |z i| := by
    cases s i <;> simp
  simp only [boxStep_apply, ne_eq, hzero, habs]

@[simp] theorem boxStep_neg (d L : ℕ) (z : Fin d → ℤ) :
    boxStep d L (-z) = boxStep d L z := by
  exact boxStep_sign d L z (fun _ ↦ true)

theorem tsum_boxStep {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ∑' z, boxStep d L z = 1 := by
  classical
  let interval := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let box := Fintype.piFinset (fun _ : Fin d ↦ interval)
  have hbox (z : Fin d → ℤ) : z ∈ box ↔ ∀ i, |z i| ≤ (L : ℤ) := by
    simp only [box, interval, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have hcard : interval.card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  have hzero : 0 ∈ box := (hbox 0).2 (by simp)
  have hcount : (box.erase 0).card = (2 * L + 1) ^ d - 1 := by
    rw [Finset.card_erase_of_mem hzero, Fintype.card_piFinset_const, hcard]
  have hpos : 0 < (2 * L + 1) ^ d - 1 := by
    have := one_lt_pow₀ (show 1 < 2 * L + 1 by omega) (show d ≠ 0 by omega)
    omega
  rw [tsum_eq_sum (s := box.erase 0) (fun z hz ↦ by
    exact ite_eq_right (fun h ↦ hz (Finset.mem_erase.mpr ⟨h.1, (hbox z).2 h.2⟩)))]
  calc
    _ = ∑ _z ∈ box.erase 0, (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
      exact ite_eq_left ⟨hne, (hbox z).1 hmem⟩
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcount]
      exact mul_inv_cancel₀ (by exact_mod_cast hpos.ne')

end PercLib.Analysis
