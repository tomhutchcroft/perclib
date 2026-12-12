/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Critical generation-block means on survival

Absorbing extinction makes the integral of each later generation unchanged
by restriction to the survival event. At criticality each such integral is one.

## Main results

* `integral_generation_on_survival` gives the restricted-integral identity.
* `critical_survival_block_mean` gives the normalized mean for a closed generation interval.
* `critical_survival_block_mean_succ_to_double` gives the block from `r + 1` to `2 * r`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace PercLib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : ℕ → Ω → ℝ} {r : ℕ}

/-- If generation `n` vanishes on extinction at `r`, restricting its integral
to survival at `r` preserves the integral. -/
theorem integral_generation_on_survival {n : ℕ}
    (hs : MeasurableSet {ω | 0 < Z r ω})
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ Z r ω)
    (hzero : ∀ᵐ ω ∂μ, Z r ω = 0 → Z n ω = 0) :
    (∫ ω in {x | 0 < Z r x}, Z n ω ∂μ) = ∫ ω, Z n ω ∂μ := by
  classical
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hnonneg, hzero] with ω hω hzeroω
  by_cases hsurv : 0 < Z r ω
  · exact Set.indicator_of_mem hsurv _
  · have hZr : Z r ω = 0 := le_antisymm (le_of_not_gt hsurv) hω
    exact (Set.indicator_of_notMem hsurv _).trans (hzeroω hZr).symm

variable [IsProbabilityMeasure μ]
  (hs : MeasurableSet {ω | 0 < Z r ω})
  (hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
  (hint : ∀ n, Integrable (Z n) μ)
  (hmean : ∀ n, (∫ ω, Z n ω ∂μ) = 1)
  (hext : ∀ n, r ≤ n → ∀ᵐ ω ∂μ, Z r ω = 0 → Z n ω = 0)

include hs hnonneg hint hmean hext in
/-- For critical populations with absorbing extinction, the survival event has
positive probability and each generation in the block contributes one to the
unnormalized integral. The singleton interval is included. -/
theorem critical_survival_block_mean {a b : ℕ} (hra : r ≤ a) (hab : a ≤ b) :
    let S : Set Ω := {ω | 0 < Z r ω}
    let Q := μ.real S
    0 < Q ∧
      (∫ ω in S, ∑ n ∈ Finset.Icc a b, Z n ω ∂μ) / Q = (↑(b - a + 1) : ℝ) / Q := by
  let S : Set Ω := {ω | 0 < Z r ω}
  have hm (n : ℕ) (hrn : r ≤ n) : (∫ ω in S, Z n ω ∂μ) = 1 :=
    (integral_generation_on_survival hs (hnonneg r) (hext n hrn)).trans (hmean n)
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hS : μ S = 0 := (measureReal_eq_zero_iff (measure_ne_top μ S)).mp
      (le_antisymm h measureReal_nonneg)
    exact zero_ne_one ((setIntegral_measure_zero (Z r) hS).symm.trans (hm r le_rfl))
  · have hterms : ∀ n ∈ Finset.Icc a b, (∫ ω in S, Z n ω ∂μ) = 1 := by
      intro n hn
      exact hm n (hra.trans (Finset.mem_Icc.mp hn).1)
    change (∫ ω in S, ∑ n ∈ Finset.Icc a b, Z n ω ∂μ) / μ.real S = _ / μ.real S
    rw [integral_finsetSum _ (fun n _ => (hint n).integrableOn), Finset.sum_congr rfl hterms]
    have hcard : b + 1 - a = b - a + 1 := by omega
    simp [Nat.card_Icc, hcard]

include hs hnonneg hint hmean hext in
/-- The block from `r + 1` to `2 * r` has normalized mean `r / Q` for `r ≥ 1`. -/
theorem critical_survival_block_mean_succ_to_double (hr : 1 ≤ r) :
    let S : Set Ω := {ω | 0 < Z r ω}
    let Q := μ.real S
    0 < Q ∧
      (∫ ω in S, ∑ n ∈ Finset.Icc (r + 1) (2 * r), Z n ω ∂μ) / Q = (r : ℝ) / Q := by
  have hcard : 2 * r - (r + 1) + 1 = r := by omega
  simpa only [hcard] using
    critical_survival_block_mean hs hnonneg hint hmean hext
      (a := r + 1) (b := 2 * r) (by omega) (by omega)

end PercLib.Probability
