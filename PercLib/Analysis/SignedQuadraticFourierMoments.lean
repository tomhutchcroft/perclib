/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Quadratic Fourier defects and second moments

## Main results

* `summable_sq_mul_of_cosine_defect_le` extracts a weighted second moment from a quadratic
  bound on a nonnegative cosine defect near the origin.
* `summable_lattice_second_moment_of_cosine_defect_le` combines the coordinate bounds.
-/

@[expose] public section

open Filter
open scoped Topology

namespace PercLib.Analysis

private theorem one_sub_cos_eq_sq_mul_sinc (u : ℝ) :
    1 - Real.cos u = u ^ 2 / 2 * Real.sinc (u / 2) ^ 2 := by
  have hs : Real.sin (u / 2) = u / 2 * Real.sinc (u / 2) := by
    by_cases h : u / 2 = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h]
      have hu : u ≠ 0 := by
        intro hu
        simp [hu] at h
      field_simp [hu]
  calc
    1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      conv_lhs => rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul_eq_one_sub]
      ring
    _ = _ := by rw [hs]; ring

private theorem summable_cosine_defect {ι : Type*} {f : ι → ℝ}
    (hf : Summable fun x => |f x|) (a : ι → ℝ) :
    Summable fun x => (1 - Real.cos (a x)) * f x := by
  refine (hf.mul_left 2).of_norm_bounded fun x => ?_
  have h₀ : 0 ≤ 1 - Real.cos (a x) := sub_nonneg.mpr (Real.cos_le_one _)
  have h₂ : 1 - Real.cos (a x) ≤ 2 := by linarith [Real.neg_one_le_cos (a x)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)

/-- A quadratic bound on a nonnegative cosine defect gives a second moment, with a bound of
twice the quadratic coefficient. The weights and real coordinates may be indexed arbitrarily. -/
theorem summable_sq_mul_of_cosine_defect_le {ι : Type*} (a f : ι → ℝ)
    (hf₀ : ∀ x, 0 ≤ f x) (hf : Summable fun x => |f x|) {C : ℝ}
    (hC : ∀ᶠ t : ℝ in 𝓝[≠] 0, (∑' x, (1 - Real.cos (t * a x)) * f x) ≤ C * t ^ 2) :
    (Summable fun x => a x ^ 2 * f x) ∧ (∑' x, a x ^ 2 * f x) ≤ 2 * C := by
  have hsum (s : Finset ι) : ∑ x ∈ s, a x ^ 2 * f x ≤ 2 * C := by
    have hlim :
        Tendsto (fun t : ℝ => ∑ x ∈ s, a x ^ 2 * f x * Real.sinc (t * a x / 2) ^ 2)
          (𝓝[≠] 0) (𝓝 (∑ x ∈ s, a x ^ 2 * f x)) := by
      refine tendsto_finsetSum _ fun x _ => ?_
      have hc : Continuous fun t : ℝ => a x ^ 2 * f x * Real.sinc (t * a x / 2) ^ 2 := by
        fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    apply le_of_tendsto hlim
    filter_upwards [hC, self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht ht₀
    have htne : t ≠ 0 := by simpa using ht₀
    have htpos : 0 < t ^ 2 := sq_pos_of_ne_zero htne
    have hpartial :
        (∑ x ∈ s, (1 - Real.cos (t * a x)) * f x) ≤ C * t ^ 2 :=
      ((summable_cosine_defect hf (fun x => t * a x)).sum_le_tsum s
        (fun x _ => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hf₀ x))).trans ht
    have hrewrite :
        (∑ x ∈ s, (1 - Real.cos (t * a x)) * f x) =
          (∑ x ∈ s, a x ^ 2 * f x * Real.sinc (t * a x / 2) ^ 2) * (t ^ 2 / 2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [one_sub_cos_eq_sq_mul_sinc]
      ring
    rw [hrewrite] at hpartial
    exact le_of_mul_le_mul_right (by nlinarith only [hpartial]) (by positivity : 0 < t ^ 2 / 2)
  exact ⟨summable_of_sum_le (fun x => mul_nonneg (sq_nonneg _) (hf₀ x)) hsum,
    Real.tsum_le_of_sum_le (fun x => mul_nonneg (sq_nonneg _) (hf₀ x)) hsum⟩

/-- Coordinatewise quadratic cosine-defect bounds yield finite absolute lattice second moment
for a summable nonnegative kernel. -/
theorem summable_lattice_second_moment_of_cosine_defect_le {d : ℕ}
    (f : (Fin d → ℤ) → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf : Summable fun x => |f x|)
    (C : Fin d → ℝ)
    (hC : ∀ i : Fin d, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (∑' x, (1 - Real.cos (t * (x i : ℝ))) * f x) ≤ C i * t ^ 2) :
    (∀ i : Fin d, (Summable fun x => (x i : ℝ) ^ 2 * f x) ∧
      (∑' x, (x i : ℝ) ^ 2 * f x) ≤ 2 * C i) ∧
    (Summable fun x => (∑ i, (x i : ℝ) ^ 2) * |f x|) ∧
      (∑' x, (∑ i, (x i : ℝ) ^ 2) * |f x|) ≤ 2 * ∑ i, C i := by
  have hi (i : Fin d) := summable_sq_mul_of_cosine_defect_le
    (fun x : Fin d → ℤ => (x i : ℝ)) f hf₀ hf (hC i)
  have hsum (s : Finset (Fin d → ℤ)) :
      (∑ x ∈ s, (∑ i, (x i : ℝ) ^ 2) * |f x|) ≤ 2 * ∑ i, C i := by
    simp_rw [abs_of_nonneg (hf₀ _), Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      ((hi i).1.sum_le_tsum s (fun x _ => mul_nonneg (sq_nonneg _) (hf₀ x))).trans (hi i).2
  have hnonneg (x : Fin d → ℤ) : 0 ≤ (∑ i, (x i : ℝ) ^ 2) * |f x| := by positivity
  exact ⟨hi, summable_of_sum_le hnonneg hsum, Real.tsum_le_of_sum_le hnonneg hsum⟩

end PercLib.Analysis
