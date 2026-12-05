/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Quadratic Fourier defects and second moments

## Main results

* `summable_sq_mul_of_cosine_defect_le` extracts a weighted second moment from a quadratic
  bound on a nonnegative cosine defect near the origin.
* `summable_lattice_second_moment_of_cosine_defect_le` combines the coordinate bounds.
* `abs_tsum_sub_tsum_mul_cos_le` bounds the Fourier defect for a signed kernel.
* `tsum_dot_sq_mul_eq_sum_matrix` identifies the quadratic form with its matrix entries.
* `isLittleO_tsum_sub_tsum_mul_cos_sub_quadratic` gives the full multivariable expansion.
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

private theorem dot_sq_le {d : Type*} [Fintype d] (k : d → ℝ) (x : d → ℤ) :
    (∑ i, k i * (x i : ℝ)) ^ 2 ≤ (∑ i, k i ^ 2) * ∑ i, (x i : ℝ) ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ k (fun i => (x i : ℝ))

private theorem tsum_sub_tsum_mul_cos_eq {ι : Type*} {f : ι → ℝ}
    (hf : Summable fun x => |f x|) (a : ι → ℝ) :
    (∑' x, f x) - (∑' x, f x * Real.cos (a x)) =
      ∑' x, (1 - Real.cos (a x)) * f x := by
  have hc : Summable fun x => f x * Real.cos (a x) := by
    refine hf.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (a x)) (abs_nonneg (f x))
  rw [← hf.of_abs.tsum_sub hc]
  exact tsum_congr fun x => by ring

/-- The Fourier defect of an absolutely summable signed kernel is bounded by one half of the
frequency's squared Euclidean norm times the absolute second moment. -/
theorem abs_tsum_sub_tsum_mul_cos_le {d : Type*} [Fintype d] (f : (d → ℤ) → ℝ)
    (hf : Summable fun x => |f x|)
    (hm : Summable fun x => (∑ i, (x i : ℝ) ^ 2) * |f x|) (k : d → ℝ) :
    |(∑' x, f x) - (∑' x, f x * Real.cos (∑ i, k i * (x i : ℝ)))| ≤
      (∑ i, k i ^ 2) / 2 * (∑' x, (∑ i, (x i : ℝ) ^ 2) * |f x|) := by
  rw [tsum_sub_tsum_mul_cos_eq hf, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hm.hasSum.mul_left ((∑ i, k i ^ 2) / 2)) fun x => ?_
  let a := ∑ i, k i * (x i : ℝ)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  calc
    _ ≤ (a ^ 2 / 2) * |f x| :=
      mul_le_mul_of_nonneg_right (by linarith [Real.one_sub_sq_div_two_le_cos (x := a)])
        (abs_nonneg _)
    _ ≤ ((∑ i, k i ^ 2) * (∑ i, (x i : ℝ) ^ 2) / 2) * |f x| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (dot_sq_le k x) (by norm_num))
        (abs_nonneg _)
    _ = _ := by ring

/-- Every entry of the signed second-moment matrix converges absolutely. -/
theorem summable_abs_mul_lattice_coord_mul {d : Type*} [Fintype d] (f : (d → ℤ) → ℝ)
    (hm : Summable fun x => (∑ i, (x i : ℝ) ^ 2) * |f x|) (i j : d) :
    Summable fun x => |(x i : ℝ) * (x j : ℝ) * f x| := by
  refine hm.of_nonneg_of_le (fun x => abs_nonneg _) fun x => ?_
  simp only [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hcoord (l : d) : (x l : ℝ) ^ 2 ≤ ∑ m, (x m : ℝ) ^ 2 := by
    classical
    exact Finset.single_le_sum (f := fun m => (x m : ℝ) ^ 2)
      (fun m _ => sq_nonneg _) (Finset.mem_univ l)
  nlinarith [sq_nonneg (|(x i : ℝ)| - |(x j : ℝ)|), sq_abs (x i : ℝ),
    sq_abs (x j : ℝ), hcoord i, hcoord j]

/-- The series of squared dot products equals the quadratic form of the signed second-moment
matrix, with each entry given by its absolutely convergent series. -/
theorem tsum_dot_sq_mul_eq_sum_matrix {d : Type*} [Fintype d] (f : (d → ℤ) → ℝ)
    (hm : Summable fun x => (∑ i, (x i : ℝ) ^ 2) * |f x|) (k : d → ℝ) :
    (∑' x, (∑ i, k i * (x i : ℝ)) ^ 2 * f x) =
      ∑ i, ∑ j, (k i * k j) * ∑' x, (x i : ℝ) * (x j : ℝ) * f x := by
  have hs (i j : d) : Summable fun x => (x i : ℝ) * (x j : ℝ) * f x :=
    (summable_abs_mul_lattice_coord_mul f hm i j).of_abs
  have hterm (x : d → ℤ) :
      (∑ i, k i * (x i : ℝ)) ^ 2 * f x =
        ∑ i, ∑ j, (k i * k j) * ((x i : ℝ) * (x j : ℝ) * f x) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum (fun j _ => (hs i j).mul_left _)]
    simp_rw [tsum_mul_left]
  · intro i _
    exact summable_sum fun j _ => (hs i j).mul_left _

private theorem abs_cosine_remainder_div_le {a q m w : ℝ}
    (hq : 0 ≤ q) (hm : 0 ≤ m) (ha : a ^ 2 ≤ q * m) :
    |((1 - Real.cos a) - a ^ 2 / 2) * w / q| ≤
      (m / 2 * |w|) * |Real.sinc (a / 2) ^ 2 - 1| := by
  obtain rfl | hq := hq.eq_or_lt
  · simp only [div_zero, abs_zero]
    positivity
  have hratio : a ^ 2 / 2 / q ≤ m / 2 := by
    apply (div_le_iff₀ hq).2
    linarith only [ha]
  rw [one_sub_cos_eq_sq_mul_sinc, show (a ^ 2 / 2 * Real.sinc (a / 2) ^ 2 - a ^ 2 / 2) *
      w / q = (a ^ 2 / 2 / q * w) * (Real.sinc (a / 2) ^ 2 - 1) by ring]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2 / q)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)) (abs_nonneg _)

/-- The Fourier defect minus half the signed second-moment quadratic form is little-oh of the
squared Euclidean frequency norm. The norm topology on the finite product gives the full
multivariable limit. -/
theorem isLittleO_tsum_sub_tsum_mul_cos_sub_quadratic {d : Type*} [Fintype d]
    (f : (d → ℤ) → ℝ) (hf : Summable fun x => |f x|)
    (hm : Summable fun x => (∑ i, (x i : ℝ) ^ 2) * |f x|) :
    (fun k : d → ℝ => (∑' x, f x) -
      (∑' x, f x * Real.cos (∑ i, k i * (x i : ℝ))) -
      (1 / 2) * (∑' x, (∑ i, k i * (x i : ℝ)) ^ 2 * f x))
      =o[𝓝 0] (fun k : d → ℝ => ∑ i, k i ^ 2) := by
  let a (k : d → ℝ) (x : d → ℤ) := ∑ i, k i * (x i : ℝ)
  let q (k : d → ℝ) := ∑ i, k i ^ 2
  let m (x : d → ℤ) := ∑ i, (x i : ℝ) ^ 2
  let r (k : d → ℝ) (x : d → ℤ) :=
    ((1 - Real.cos (a k x)) - (a k x) ^ 2 / 2) * f x / q k
  let b (x : d → ℤ) := m x / 2 * |f x|
  have hb : Summable b := by
    convert hm.mul_left (1 / 2 : ℝ) using 1
    ext x
    simp only [b, m]
    ring
  have hq (k : d → ℝ) : 0 ≤ q k := by dsimp [q]; positivity
  have hm₀ (x : d → ℤ) : 0 ≤ m x := by dsimp [m]; positivity
  have hscale (k : d → ℝ) (x : d → ℤ) :
      ‖r k x‖ ≤ b x * |Real.sinc (a k x / 2) ^ 2 - 1| := by
    rw [Real.norm_eq_abs]
    exact abs_cosine_remainder_div_le (hq k) (hm₀ x) (dot_sq_le k x)
  have hbound (k : d → ℝ) (x : d → ℤ) : ‖r k x‖ ≤ b x := by
    have hs := (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one (a k x / 2))
    have habs : |Real.sinc (a k x / 2) ^ 2 - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (Real.sinc (a k x / 2))], by linarith⟩
    exact (hscale k x).trans (mul_le_of_le_one_right (by dsimp [b]; positivity) habs)
  have hr (x : d → ℤ) : Tendsto (fun k : d → ℝ => r k x) (𝓝 0) (𝓝 0) := by
    apply squeeze_zero_norm (fun k => hscale k x)
    have hc : Continuous fun k : d → ℝ => b x * |Real.sinc (a k x / 2) ^ 2 - 1| := by
      dsimp [a]
      fun_prop
    simpa [a] using (hc.continuousAt (x := 0)).tendsto
  have hlim : Tendsto (fun k : d → ℝ => ∑' x, r k x) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) hb hr
      (Eventually.of_forall hbound)
  have hz (k : d → ℝ) (hk : q k = 0) : k = 0 := by
    ext i
    have hi : k i ^ 2 ≤ q k := by
      classical
      exact Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    change k i = 0
    rw [hk] at hi
    nlinarith [sq_nonneg (k i)]
  refine Asymptotics.isLittleO_of_tendsto (fun k hk => ?_) ?_
  · rw [hz k hk]
    simp
  refine hlim.congr fun k => ?_
  change (∑' x, r k x) = ((∑' x, f x) - (∑' x, f x * Real.cos (a k x)) -
    (1 / 2) * (∑' x, (a k x) ^ 2 * f x)) / q k
  have hs : Summable fun x => (a k x) ^ 2 * f x := by
    refine (hm.mul_left (q k)).of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dot_sq_le k x) (abs_nonneg _)
  have hs₂ : Summable fun x => (a k x) ^ 2 / 2 * f x := by
    convert hs.mul_left (1 / 2 : ℝ) using 1
    ext x
    ring
  have heq : (∑' x, (a k x) ^ 2 / 2 * f x) = (1 / 2) * (∑' x, (a k x) ^ 2 * f x) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by ring
  rw [tsum_sub_tsum_mul_cos_eq hf, ← heq,
    ← (summable_cosine_defect hf (a k)).tsum_sub hs₂]
  simp only [r, ← tsum_div_const]
  exact tsum_congr fun x => by ring

end PercLib.Analysis
