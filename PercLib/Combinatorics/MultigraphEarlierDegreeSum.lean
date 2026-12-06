/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
The earlier-vertex degree count in the wiki article “Multipoint trees”, in the argument
summing the regular multigraph bound.
-/
module

public import PercLib.Percolation.Bond.Basic
public import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Earlier-vertex degree sums in a finite multigraph

An enumeration assigns each edge, with its full multiplicity, to its later endpoint.

## Main results

* `two_mul_sum_earlierMultiplicity`: the full ordered-pair sum counts each multiplicity twice.
* `rowSum_natCast_multiplicity_eq_iff`: regularity in the bond row-sum interface is equivalent to
  regularity of the finite natural-valued sum.
* `sum_earlierMultiplicity_div_eq`: at positive regular degree, the sum of the normalized
  earlier-vertex degrees is half the number of vertices.
* `earlierMultiplicity_pos_le`: a positive earlier multiplicity makes the earlier-vertex degree
  positive, and the full row bounds it above.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace PercLib.Percolation.Bond

variable {V : Type*} {n : ℕ}

/-- A loopless multiplicity has the same row sum in the bond interface as in the full finite row. -/
theorem rowSum_natCast_multiplicity_eq_iff [Fintype V] (q : Sym2 V →₀ ℕ)
    (hdiag : ∀ x, q s(x, x) = 0) (x : V) (D : ℕ) :
    rowSum (fun edge => (q edge : ℝ≥0∞)) x = (D : ℝ≥0∞) ↔
      ∑ y : V, q s(x, y) = D := by
  classical
  have hrow : rowSum (fun edge => (q edge : ℝ≥0∞)) x =
      (↑(∑ y : V, q s(x, y)) : ℝ≥0∞) := by
    rw [rowSum_def, tsum_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y = x <;> simp [h, hdiag]
  rw [hrow, Nat.cast_inj]

/-- The first vertex has only an empty sum of earlier edge multiplicities. -/
theorem sum_earlierMultiplicity_zero (e : Fin (n + 1) ≃ V) (q : Sym2 V →₀ ℕ) :
    ∑ i ∈ Iio (0 : Fin (n + 1)), q s(e i, e 0) = 0 := by
  change ∑ i ∈ Iio (⊥ : Fin (n + 1)), q s(e i, e 0) = 0
  rw [Iio_bot, sum_empty]

/-- Each unordered edge contributes its entire multiplicity at exactly one later index. -/
theorem two_mul_sum_earlierMultiplicity [Fintype V] (e : Fin n ≃ V) (q : Sym2 V →₀ ℕ)
    (hdiag : ∀ x, q s(x, x) = 0) :
    2 * (∑ j : Fin n, ∑ i ∈ Iio j, q s(e i, e j)) = ∑ x : V, ∑ y : V, q s(x, y) := by
  let f : Fin n × Fin n → ℕ := fun p => q s(e p.1, e p.2)
  have hswap (p : Fin n × Fin n) : f p.swap = f p :=
    congrArg (fun edge => q edge) Sym2.eq_swap
  have hfold := TauCeti.sum_univ_prod_eq_sum_lt_add_swap f (fun i => hdiag (e i))
  simp_rw [hswap, ← two_mul, ← Finset.mul_sum] at hfold
  have htriangle :
      (∑ p ∈ {p : Fin n × Fin n | p.1 < p.2}, f p) =
        ∑ j : Fin n, ∑ i ∈ Iio j, q s(e i, e j) := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type, f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  calc
    2 * (∑ j : Fin n, ∑ i ∈ Iio j, q s(e i, e j)) = ∑ p : Fin n × Fin n, f p := by
      rw [hfold, htriangle]
    _ = ∑ i : Fin n, ∑ y : V, q s(e i, y) := by
      simp only [Fintype.sum_prod_type, f]
      exact Finset.sum_congr rfl fun i _ => e.sum_comp fun y => q s(e i, y)
    _ = ∑ x : V, ∑ y : V, q s(x, y) :=
      e.sum_comp fun x => ∑ y : V, q s(x, y)

/-- The doubled earlier-vertex count of a regular multigraph is its size times its degree. -/
theorem two_mul_sum_earlierMultiplicity_of_regular [Fintype V] (e : Fin n ≃ V)
    (q : Sym2 V →₀ ℕ) (hdiag : ∀ x, q s(x, x) = 0) (D : ℕ)
    (hreg : ∀ x, rowSum (fun edge => (q edge : ℝ≥0∞)) x = (D : ℝ≥0∞)) :
    2 * (∑ j : Fin n, ∑ i ∈ Iio j, q s(e i, e j)) = n * D := by
  rw [two_mul_sum_earlierMultiplicity e q hdiag]
  simp_rw [fun x => (rowSum_natCast_multiplicity_eq_iff q hdiag x D).mp (hreg x)]
  simp [← Fintype.card_congr e]

/-- The earlier-vertex multiplicities normalized by the positive degree sum to half the size. -/
theorem sum_earlierMultiplicity_div_eq [Fintype V] (e : Fin n ≃ V) (q : Sym2 V →₀ ℕ)
    (hdiag : ∀ x, q s(x, x) = 0) (D : ℕ)
    (hreg : ∀ x, rowSum (fun edge => (q edge : ℝ≥0∞)) x = (D : ℝ≥0∞)) (hD : 0 < D) :
    (∑ j : Fin n, (↑(∑ i ∈ Iio j, q s(e i, e j)) : ℝ) / (D : ℝ)) = (n : ℝ) / 2 := by
  have hcount : (2 : ℝ) * (∑ j : Fin n, (↑(∑ i ∈ Iio j, q s(e i, e j)) : ℝ)) =
      (n : ℝ) * (D : ℝ) := by
    exact_mod_cast two_mul_sum_earlierMultiplicity_of_regular e q hdiag D hreg
  have hne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [← Finset.sum_div]
  apply (div_eq_div_iff hne (by norm_num : (2 : ℝ) ≠ 0)).2
  simpa only [mul_comm (2 : ℝ)] using hcount

/-- A positive earlier edge makes the sum positive, and the regular row bounds it above. -/
theorem earlierMultiplicity_pos_le [Fintype V] (e : Fin n ≃ V) (q : Sym2 V →₀ ℕ)
    (hdiag : ∀ x, q s(x, x) = 0) (D : ℕ)
    (hreg : ∀ x, rowSum (fun edge => (q edge : ℝ≥0∞)) x = (D : ℝ≥0∞))
    {j : Fin n} (_hj : 0 < j.val) (hprev : ∃ i < j, 0 < q s(e i, e j)) :
    0 < (∑ i ∈ Iio j, q s(e i, e j)) ∧ (∑ i ∈ Iio j, q s(e i, e j)) ≤ D := by
  obtain ⟨i, hij, hi⟩ := hprev
  refine ⟨hi.trans_le (Finset.single_le_sum (f := fun k => q s(e k, e j))
    (fun _ _ => Nat.zero_le _) (mem_Iio.mpr hij)), ?_⟩
  rw [← (rowSum_natCast_multiplicity_eq_iff q hdiag (e j) D).mp (hreg (e j)),
    ← e.sum_comp (fun y : V => q s(e j, y))]
  calc
    (∑ k ∈ Iio j, q s(e k, e j)) ≤ ∑ k : Fin n, q s(e k, e j) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ k : Fin n, q s(e j, e k) :=
      Finset.sum_congr rfl fun k _ => congrArg (fun edge => q edge) Sym2.eq_swap

end PercLib.Percolation.Bond
