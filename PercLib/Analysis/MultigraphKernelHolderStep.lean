/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Summing one vertex in a kernel product

The exponent in the common kernel sum is the total weight of the factors.
A weighted arithmetic mean of translates of this common power bounds the
integrand.

## Main results

* `tsum_prod_rpow_sub_le`: the single-vertex bound for translated kernels.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace PercLib.Analysis

/-- Summing a product of positive powers of translated kernels is bounded
by the sum of the kernel raised to the total power. -/
theorem tsum_prod_rpow_sub_le {G ι : Type*} [AddCommGroup G]
    (K : G → ℝ≥0∞) (I : Finset ι) (hI : I.Nonempty) (a : ι → ℝ)
    (ha : ∀ i ∈ I, 0 < a i) (x : ι → G) :
    (∑' z : G, ∏ i ∈ I, K (z - x i) ^ a i) ≤
      ∑' z : G, K z ^ (∑ i ∈ I, a i) := by
  let η := ∑ i ∈ I, a i
  let S := ∑' z : G, K z ^ η
  have hη : 0 < η := sum_pos ha hI
  have htranslation (i : ι) : (∑' z : G, K (z - x i) ^ η) = S := by
    simpa only [sub_eq_add_neg, Equiv.coe_addRight] using
      (Equiv.addRight (-x i)).tsum_eq (fun z => K z ^ η)
  change _ ≤ S
  by_cases hS : S = 0
  · obtain ⟨i, hi⟩ := hI
    rw [hS]
    refine le_of_eq (tsum_eq_zero_iff.mpr fun z => ?_)
    have hz : K (z - x i) ^ η ≤ S := by
      rw [← htranslation i]
      exact le_tsum (fun y : G => K (y - x i) ^ η) z
    have hk : K (z - x i) = 0 :=
      (ENNReal.rpow_eq_zero_iff_of_pos hη).mp (le_antisymm (hS ▸ hz) zero_le)
    exact prod_eq_zero hi (by rw [hk, ENNReal.zero_rpow_of_pos (ha i hi)])
  · let w (i : ι) := (a i / η).toNNReal
    have hw (i : ι) (hi : i ∈ I) : (w i : ℝ) = a i / η :=
      Real.coe_toNNReal _ (div_nonneg (ha i hi).le hη.le)
    have hsum : ∑ i ∈ I, w i = 1 := by
      apply NNReal.eq
      simp only [NNReal.coe_sum, NNReal.coe_one]
      rw [sum_congr rfl hw, ← sum_div, div_self hη.ne']
    have hpoint (z : G) :
        ∏ i ∈ I, K (z - x i) ^ a i ≤
          ∑ i ∈ I, (w i : ℝ≥0∞) * K (z - x i) ^ η := by
      calc
        _ = ∏ i ∈ I, (K (z - x i) ^ η) ^ (w i : ℝ) := by
          refine prod_congr rfl fun i hi => ?_
          rw [← ENNReal.rpow_mul, hw i hi, mul_comm η, div_mul_cancel₀ _ hη.ne']
        _ ≤ _ := ENNReal.geom_mean_le_arith_mean_weighted I w
          (fun i => K (z - x i) ^ η) hsum
    calc
      _ ≤ ∑' z : G, ∑ i ∈ I, (w i : ℝ≥0∞) * K (z - x i) ^ η :=
        tsum_le_tsum hpoint
      _ = ∑ i ∈ I, ∑' z : G, (w i : ℝ≥0∞) * K (z - x i) ^ η :=
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
      _ = ∑ i ∈ I, (w i : ℝ≥0∞) * S := by
        exact sum_congr rfl fun i _ => by rw [ENNReal.tsum_mul_left, htranslation i]
      _ = S := by
        rw [← sum_mul]
        norm_cast
        simp [hsum]

end PercLib.Analysis
