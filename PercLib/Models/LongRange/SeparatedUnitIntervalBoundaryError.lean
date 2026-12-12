/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary error for separated unit intervals

The right endpoints account for `2R + 1` pairs in the closed lattice product
that the left-endpoint sum omits.

## Main results

* `card_separated_unit_interval_boundary` counts the omitted pairs.
* `separated_unit_interval_normalized_sum_error` bounds the error for a bounded kernel.
* `separated_unit_interval_inv_sq_normalized_sum_error` gives the inverse-square case.
-/

@[expose] public section

open scoped BigOperators

namespace PercLib.Models.LongRange

/-- The left-endpoint lattice product is contained in the closed lattice product. -/
theorem separated_unit_interval_left_subset_closed (R : ℕ) :
    Finset.Ico 0 R ×ˢ Finset.Ico (2 * R) (3 * R) ⊆
      Finset.Icc 0 R ×ˢ Finset.Icc (2 * R) (3 * R) :=
  Finset.product_subset_product Finset.Ico_subset_Icc_self Finset.Ico_subset_Icc_self

/-- The left-endpoint product omits exactly `2R + 1` pairs from the closed product. -/
theorem card_separated_unit_interval_boundary (R : ℕ) :
    ((Finset.Icc 0 R ×ˢ Finset.Icc (2 * R) (3 * R)) \
      (Finset.Ico 0 R ×ˢ Finset.Ico (2 * R) (3 * R))).card = 2 * R + 1 := by
  rw [Finset.card_sdiff_of_subset (separated_unit_interval_left_subset_closed R),
    Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc,
    Nat.card_Ico, Nat.card_Ico, Nat.sub_zero, Nat.sub_zero]
  have hclosed : 3 * R + 1 - 2 * R = R + 1 := by omega
  have hleft : 3 * R - 2 * R = R := by omega
  rw [hclosed, hleft, show (R + 1) * (R + 1) = R * R + (2 * R + 1) by ring]
  omega

/-- The omitted pairs contribute a nonnegative normalized error of at most
their number divided by `R²` for a kernel bounded between zero and one on the closed product. -/
theorem separated_unit_interval_normalized_sum_error {R : ℕ} (hR : 0 < R)
    (K : ℕ × ℕ → ℝ)
    (hK : ∀ z ∈ Finset.Icc 0 R ×ˢ Finset.Icc (2 * R) (3 * R), 0 ≤ K z ∧ K z ≤ 1) :
    let C := Finset.Icc 0 R ×ˢ Finset.Icc (2 * R) (3 * R)
    let L := Finset.Ico 0 R ×ˢ Finset.Ico (2 * R) (3 * R)
    let E := (∑ z ∈ C, K z) / (R : ℝ) ^ 2 - (∑ z ∈ L, K z) / (R : ℝ) ^ 2
    0 ≤ E ∧ E ≤ (2 * (R : ℝ) + 1) / (R : ℝ) ^ 2 := by
  intro C L E
  have hsub : L ⊆ C := separated_unit_interval_left_subset_closed R
  have hcard : (C \ L).card = 2 * R + 1 := card_separated_unit_interval_boundary R
  have hsplit : (∑ z ∈ C \ L, K z) + (∑ z ∈ L, K z) = ∑ z ∈ C, K z :=
    Finset.sum_sdiff hsub
  have hdiff : (∑ z ∈ C, K z) - (∑ z ∈ L, K z) = ∑ z ∈ C \ L, K z := by
    linarith only [hsplit]
  have hnonneg : 0 ≤ ∑ z ∈ C \ L, K z :=
    Finset.sum_nonneg fun z hz => (hK z (Finset.mem_sdiff.mp hz).1).1
  have hle : (∑ z ∈ C \ L, K z) ≤ 2 * (R : ℝ) + 1 := by
    calc
      (∑ z ∈ C \ L, K z) ≤ ∑ _z ∈ C \ L, (1 : ℝ) :=
        Finset.sum_le_sum fun z hz => (hK z (Finset.mem_sdiff.mp hz).1).2
      _ = _ := by simp [hcard]
  have hr : 0 < (R : ℝ) ^ 2 := pow_pos (by exact_mod_cast hR) _
  change 0 ≤ E ∧ E ≤ _
  dsimp only [E]
  rw [← sub_div, hdiff]
  exact ⟨div_nonneg hnonneg hr.le, div_le_div_of_nonneg_right hle hr.le⟩

/-- Rescaled distances between the two closed lattice intervals are at least one. -/
theorem one_le_separated_unit_interval_distance {R : ℕ} (hR : 0 < R) {z : ℕ × ℕ}
    (hz : z ∈ Finset.Icc 0 R ×ˢ Finset.Icc (2 * R) (3 * R)) :
    1 ≤ ((z.2 : ℝ) - (z.1 : ℝ)) / (R : ℝ) := by
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
  have hx' : (z.1 : ℝ) ≤ R := by exact_mod_cast (Finset.mem_Icc.mp hx).2
  have hy' : 2 * (R : ℝ) ≤ z.2 := by exact_mod_cast (Finset.mem_Icc.mp hy).1
  rw [le_div_iff₀ (by exact_mod_cast hR : 0 < (R : ℝ))]
  linarith only [hx', hy']

/-- The inverse-square kernel satisfies the same finite normalized boundary bound. -/
theorem separated_unit_interval_inv_sq_normalized_sum_error {R : ℕ} (hR : 0 < R) :
    let K (z : ℕ × ℕ) := (((z.2 : ℝ) - (z.1 : ℝ)) / (R : ℝ))⁻¹ ^ 2
    let C := Finset.Icc 0 R ×ˢ Finset.Icc (2 * R) (3 * R)
    let L := Finset.Ico 0 R ×ˢ Finset.Ico (2 * R) (3 * R)
    let E := (∑ z ∈ C, K z) / (R : ℝ) ^ 2 - (∑ z ∈ L, K z) / (R : ℝ) ^ 2
    0 ≤ E ∧ E ≤ (2 * (R : ℝ) + 1) / (R : ℝ) ^ 2 := by
  intro K
  apply separated_unit_interval_normalized_sum_error hR K
  intro z hz
  have hd := one_le_separated_unit_interval_distance hR hz
  have hdpos : 0 < ((z.2 : ℝ) - (z.1 : ℝ)) / (R : ℝ) := zero_lt_one.trans_le hd
  exact ⟨sq_nonneg _, pow_le_one₀ (inv_nonneg.mpr hdpos.le) ((inv_le_one₀ hdpos).2 hd)⟩

end PercLib.Models.LongRange
