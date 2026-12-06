/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Absolute moments of signed lattice kernels

## Main results

* `summable_abs_mul_sub` gives absolute convergence of each signed convolution series.
* `summable_abs_lattice_first_moment` and `summable_abs_lattice_second_entry` give absolute
  convergence of the coordinate moments.
* `signed_convolution_abs_second_moment` controls the weighted convolution sum.
* `signed_convolution_second_entry` gives the matrix identity, and
  `signed_convolution_second_moment_of_even` gives its trace for even kernels.
-/

@[expose] public section

open scoped BigOperators

namespace PercLib.Analysis

/-- The convolution series of two absolutely summable real kernels converges absolutely
at each point. -/
theorem summable_abs_mul_sub {A : Type*} [Sub A] {f g : A → ℝ}
    (hf : Summable fun y => |f y|) (hg : Summable fun y => |g y|) (x : A) :
    Summable fun y => |f y * g (x - y)| := by
  have h := hf.mul_of_nonneg hg (fun y => abs_nonneg (f y)) (fun y => abs_nonneg (g y))
  have hi : Function.Injective (fun y : A => (y, x - y)) :=
    fun _ _ he => congrArg Prod.fst he
  have hs := h.comp_injective hi
  change Summable (fun y => |f y| * |g (x - y)|) at hs
  simpa only [abs_mul] using hs

private theorem coord_sq_le_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℤ) (i : ι) :
    (x i : ℝ) ^ 2 ≤ ∑ j, (x j : ℝ) ^ 2 := by
  classical
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i)

private theorem abs_coord_le_one_add_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℤ) (i : ι) :
    |(x i : ℝ)| ≤ 1 + ∑ j, (x j : ℝ) ^ 2 := by
  have h : |(x i : ℝ)| ≤ 1 + (x i : ℝ) ^ 2 := by
    rw [← sq_abs (x i : ℝ)]
    nlinarith [sq_nonneg (|(x i : ℝ)| - 1)]
  linarith [coord_sq_le_sum_sq x i]

private theorem abs_coord_mul_le_sum_sq {ι : Type*} [Fintype ι] (x : ι → ℤ) (i j : ι) :
    |(x i : ℝ) * (x j : ℝ)| ≤ ∑ k, (x k : ℝ) ^ 2 := by
  rw [abs_mul]
  have hab : |(x i : ℝ)| * |(x j : ℝ)| ≤ ((x i : ℝ) ^ 2 + (x j : ℝ) ^ 2) / 2 := by
    rw [← sq_abs (x i : ℝ), ← sq_abs (x j : ℝ)]
    nlinarith [sq_nonneg (|(x i : ℝ)| - |(x j : ℝ)|)]
  linarith [coord_sq_le_sum_sq x i, coord_sq_le_sum_sq x j]

/-- A quadratic absolute moment controls each absolute first moment. -/
theorem summable_abs_lattice_first_moment {ι : Type*} [Fintype ι] {f : (ι → ℤ) → ℝ}
    (hf : Summable fun x => (1 + ∑ k, (x k : ℝ) ^ 2) * |f x|) (i : ι) :
    Summable fun x => |(x i : ℝ) * f x| := by
  refine hf.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_coord_le_one_add_sum_sq x i) (abs_nonneg _)

/-- A quadratic absolute moment controls each entry of the uncentred second moment matrix. -/
theorem summable_abs_lattice_second_entry {ι : Type*} [Fintype ι] {f : (ι → ℤ) → ℝ}
    (hf : Summable fun x => (1 + ∑ k, (x k : ℝ) ^ 2) * |f x|) (i j : ι) :
    Summable fun x => |(x i : ℝ) * (x j : ℝ) * f x| := by
  refine hf.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_coord_mul_le_sum_sq x i j]) (abs_nonneg _)

private theorem sum_sq_add_le {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    ∑ i, (((x + y) i : ℤ) : ℝ) ^ 2 ≤
      2 * (∑ i, (x i : ℝ) ^ 2) + 2 * (∑ i, (y i : ℝ) ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  nlinarith [sq_nonneg ((x i : ℝ) - (y i : ℝ))]

private theorem abs_convolution_le {A : Type*} [Sub A] {f g : A → ℝ}
    (hf : Summable fun y => |f y|) (hg : Summable fun y => |g y|) (x : A) :
    |∑' y, f y * g (x - y)| ≤ ∑' y, |f y| * |g (x - y)| := by
  have hs := summable_abs_mul_sub hf hg x
  simpa only [Real.norm_eq_abs, abs_mul] using
    norm_tsum_le_tsum_norm (f := fun y => f y * g (x - y))
      (by simpa only [Real.norm_eq_abs] using hs)

private theorem convolution_weighted_majorant {A : Type*} [AddCommGroup A]
    (f g w u v : A → ℝ) (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|)
    (hfu : Summable fun x => u x * |f x|) (hgv : Summable fun x => v x * |g x|)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hadd : ∀ x y, w (x + y) ≤ u x + v y) :
    Summable (fun x => w x * |∑' y, f y * g (x - y)|) ∧
      (∑' x, w x * |∑' y, f y * g (x - y)|) ≤
        (∑' x, u x * |f x|) * (∑' x, |g x|) +
          (∑' x, |f x|) * (∑' x, v x * |g x|) := by
  let L (p : A × A) := (u p.1 * |f p.1|) * |g p.2|
  let R (p : A × A) := |f p.1| * (v p.2 * |g p.2|)
  have hL : Summable L :=
    hfu.mul_of_nonneg hg (fun x => mul_nonneg (hu x) (abs_nonneg _)) (fun x => abs_nonneg _)
  have hR : Summable R :=
    hf.mul_of_nonneg hgv (fun x => abs_nonneg _) (fun x => mul_nonneg (hv x) (abs_nonneg _))
  let e : A × A ≃ A × A :=
    ⟨fun p => (p.1 + p.2, p.1), fun p => (p.2, -p.2 + p.1),
      fun p => by simp, fun p => by simp⟩
  let M (p : A × A) := w (p.1 + p.2) * (|f p.1| * |g p.2|)
  have hMle (p : A × A) : M p ≤ L p + R p := by
    calc
      _ ≤ (u p.1 + v p.2) * (|f p.1| * |g p.2|) :=
        mul_le_mul_of_nonneg_right (hadd p.1 p.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by dsimp [L, R]; ring
  have hM : Summable M := (hL.add hR).of_nonneg_of_le
    (fun p => mul_nonneg (hw _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hMle
  have hMe : Summable fun p => M (e.symm p) := e.symm.summable_iff.mpr hM
  have hsum : Summable fun x => ∑' y, M (e.symm (x, y)) := hMe.prod
  have hle (x : A) : w x * |∑' y, f y * g (x - y)| ≤ ∑' y, M (e.symm (x, y)) := by
    have hg' : Summable fun y => |f y| * |g (x - y)| := by
      simpa only [abs_mul] using summable_abs_mul_sub hf hg x
    rw [show (∑' y, M (e.symm (x, y))) = w x * (∑' y, |f y| * |g (x - y)|) by
      rw [← hg'.tsum_mul_left]
      congr 1
      ext y
      simp [M, e, sub_eq_add_neg, add_comm]]
    exact mul_le_mul_of_nonneg_left (abs_convolution_le hf hg x) (hw x)
  have hconv : Summable fun x => w x * |∑' y, f y * g (x - y)| :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg (hw x) (abs_nonneg _)) hle
  refine ⟨hconv, (hconv.tsum_le_tsum hle hsum).trans ?_⟩
  calc
    _ = ∑' p, M p := hMe.tsum_prod.symm.trans (e.symm.tsum_eq M)
    _ ≤ ∑' p, (L p + R p) := hM.tsum_le_tsum hMle (hL.add hR)
    _ = _ := by
      rw [hL.tsum_add hR]
      dsimp [L, R]
      rw [← hfu.tsum_mul_tsum hg hL, ← hf.tsum_mul_tsum hgv hR]

private theorem summable_abs_of_weighted {ι : Type*} [Fintype ι] {f : (ι → ℤ) → ℝ}
    (hf : Summable fun x => (1 + ∑ k, (x k : ℝ) ^ 2) * |f x|) :
    Summable (fun x => |f x|) ∧ Summable (fun x => (∑ k, (x k : ℝ) ^ 2) * |f x|) := by
  refine ⟨hf.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_),
    hf.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)⟩
  · rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (f x))

/-- Signed convolution preserves summability with a quadratic absolute weight and
satisfies the quadratic absolute-moment bound. -/
theorem signed_convolution_abs_second_moment {ι : Type*} [Fintype ι] {f g : (ι → ℤ) → ℝ}
    (hf : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |f x|)
    (hg : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |g x|) :
    (Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |∑' y, f y * g (x - y)|) ∧
    (∑' x, (∑ i, (x i : ℝ) ^ 2) * |∑' y, f y * g (x - y)|) ≤
      2 * (∑' x, (∑ i, (x i : ℝ) ^ 2) * |f x|) * (∑' x, |g x|) +
        2 * (∑' x, |f x|) * (∑' x, (∑ i, (x i : ℝ) ^ 2) * |g x|) := by
  let Q (x : ι → ℤ) : ℝ := ∑ i, (x i : ℝ) ^ 2
  have hQ (x) : 0 ≤ Q x := by dsimp [Q]; positivity
  have hQadd (x y) : Q (x + y) ≤ 2 * Q x + 2 * Q y := sum_sq_add_le x y
  obtain ⟨hfl, hfq⟩ := summable_abs_of_weighted hf
  obtain ⟨hgl, hgq⟩ := summable_abs_of_weighted hg
  have hf2 : Summable fun x => (2 * Q x) * |f x| := by
    simpa only [mul_assoc] using hfq.mul_left 2
  have hg2 : Summable fun x => (2 * Q x) * |g x| := by
    simpa only [mul_assoc] using hgq.mul_left 2
  have hf1 : Summable fun x => (1 + 2 * Q x) * |f x| := by
    simpa only [add_mul, one_mul] using hfl.add hf2
  refine ⟨(convolution_weighted_majorant f g (fun x => 1 + Q x)
    (fun x => 1 + 2 * Q x) (fun x => 2 * Q x) hfl hgl hf1 hg2
    (fun x => by linarith [hQ x]) (fun x => by linarith [hQ x])
    (fun x => by linarith [hQ x]) (fun x y => by linarith [hQadd x y])).1, ?_⟩
  have h := (convolution_weighted_majorant f g Q (fun x => 2 * Q x) (fun x => 2 * Q x)
    hfl hgl hf2 hg2 hQ (fun x => by linarith [hQ x]) (fun x => by linarith [hQ x]) hQadd).2
  dsimp [Q] at h
  simp_rw [mul_assoc] at h ⊢
  rw [hfq.tsum_mul_left, hgq.tsum_mul_left] at h
  convert h using 1
  ring

private theorem tsum_weighted_convolution {A : Type*} [AddCommGroup A]
    (f g w : A → ℝ) (h : Summable fun p : A × A => w (p.1 + p.2) * (f p.1 * g p.2)) :
    (∑' x, w x * (∑' y, f y * g (x - y))) =
      ∑' p : A × A, w (p.1 + p.2) * (f p.1 * g p.2) := by
  let e : A × A ≃ A × A :=
    ⟨fun p => (p.1 + p.2, p.1), fun p => (p.2, p.1 - p.2),
      fun p => by simp, fun p => by simp⟩
  let M (p : A × A) := w (p.1 + p.2) * (f p.1 * g p.2)
  have hMe : Summable fun p => M (e.symm p) := e.symm.summable_iff.mpr h
  calc
    _ = ∑' x, ∑' y, M (e.symm (x, y)) := by
      refine tsum_congr fun x => ?_
      have hxy (y : A) : y + (x - y) = x := by rw [add_comm y, sub_add_cancel]
      simp only [M, e, Equiv.coe_fn_symm_mk, hxy, tsum_mul_left]
    _ = ∑' p, M p := hMe.tsum_prod.symm.trans (e.symm.tsum_eq M)

/-- The entrywise signed second-moment identity, with both cross terms. -/
theorem signed_convolution_second_entry {ι : Type*} [Fintype ι] {f g : (ι → ℤ) → ℝ}
    (hf : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |f x|)
    (hg : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |g x|) (i j : ι) :
    (∑' x, (x i : ℝ) * (x j : ℝ) * (∑' y, f y * g (x - y))) =
      (∑' x, g x) * (∑' x, (x i : ℝ) * (x j : ℝ) * f x) +
      (∑' x, f x) * (∑' x, (x i : ℝ) * (x j : ℝ) * g x) +
      (∑' x, (x i : ℝ) * f x) * (∑' x, (x j : ℝ) * g x) +
      (∑' x, (x i : ℝ) * g x) * (∑' x, (x j : ℝ) * f x) := by
  let F (k : ι) (x : ι → ℤ) := (x k : ℝ) * f x
  let G (k : ι) (x : ι → ℤ) := (x k : ℝ) * g x
  let FF (x : ι → ℤ) := (x i : ℝ) * (x j : ℝ) * f x
  let GG (x : ι → ℤ) := (x i : ℝ) * (x j : ℝ) * g x
  let w (x : ι → ℤ) := (x i : ℝ) * (x j : ℝ)
  have hf₀ : Summable fun x => ‖f x‖ := by
    simpa only [Real.norm_eq_abs] using (summable_abs_of_weighted hf).1
  have hg₀ : Summable fun x => ‖g x‖ := by
    simpa only [Real.norm_eq_abs] using (summable_abs_of_weighted hg).1
  have hF (k) : Summable fun x => ‖F k x‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_lattice_first_moment hf k
  have hG (k) : Summable fun x => ‖G k x‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_lattice_first_moment hg k
  have hFF : Summable fun x => ‖FF x‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_lattice_second_entry hf i j
  have hGG : Summable fun x => ‖GG x‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_lattice_second_entry hg i j
  have hexpand (p : (ι → ℤ) × (ι → ℤ)) :
      w (p.1 + p.2) * (f p.1 * g p.2) =
        FF p.1 * g p.2 + f p.1 * GG p.2 + F i p.1 * G j p.2 + F j p.1 * G i p.2 := by
    simp only [w, FF, GG, F, G, Pi.add_apply, Int.cast_add]
    ring
  have h₁ := summable_mul_of_summable_norm hFF hg₀
  have h₂ := summable_mul_of_summable_norm hf₀ hGG
  have h₃ := summable_mul_of_summable_norm (hF i) (hG j)
  have h₄ := summable_mul_of_summable_norm (hF j) (hG i)
  have hs : Summable fun p : (ι → ℤ) × (ι → ℤ) => w (p.1 + p.2) * (f p.1 * g p.2) := by
    simp_rw [hexpand]
    exact ((h₁.add h₂).add h₃).add h₄
  change (∑' x, w x * (∑' y, f y * g (x - y))) = _
  rw [tsum_weighted_convolution f g w hs]
  simp_rw [hexpand]
  rw [((h₁.add h₂).add h₃).tsum_add h₄, (h₁.add h₂).tsum_add h₃, h₁.tsum_add h₂,
    ← tsum_mul_tsum_of_summable_norm hFF hg₀, ← tsum_mul_tsum_of_summable_norm hf₀ hGG,
    ← tsum_mul_tsum_of_summable_norm (hF i) (hG j),
    ← tsum_mul_tsum_of_summable_norm (hF j) (hG i)]
  dsimp [FF, GG, F, G]
  ring

/-- The first-moment sum of an even lattice kernel vanishes. -/
theorem tsum_lattice_first_moment_eq_zero_of_even {ι : Type*} [Fintype ι]
    {f : (ι → ℤ) → ℝ} (he : ∀ x, f (-x) = f x) (i : ι) :
    (∑' x, (x i : ℝ) * f x) = 0 := by
  let a (x : ι → ℤ) := (x i : ℝ) * f x
  have hneg : (∑' x, a x) = ∑' x, -a x := by
    rw [← (Equiv.neg (ι → ℤ)).tsum_eq a]
    refine tsum_congr fun x => ?_
    simp [a, he, Pi.neg_apply, Int.cast_neg]
  rw [tsum_neg] at hneg
  change (∑' x, a x) = 0
  linarith

/-- The trace of the signed second-moment identity for even kernels. -/
theorem signed_convolution_second_moment_of_even {ι : Type*} [Fintype ι]
    {f g : (ι → ℤ) → ℝ}
    (hf : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |f x|)
    (hg : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |g x|)
    (hfe : ∀ x, f (-x) = f x) (hge : ∀ x, g (-x) = g x) :
    (∑' x, (∑ i, (x i : ℝ) ^ 2) * (∑' y, f y * g (x - y))) =
      (∑' x, g x) * (∑' x, (∑ i, (x i : ℝ) ^ 2) * f x) +
        (∑' x, f x) * (∑' x, (∑ i, (x i : ℝ) ^ 2) * g x) := by
  let c (x : ι → ℤ) := ∑' y, f y * g (x - y)
  have hc : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |c x| :=
    (signed_convolution_abs_second_moment hf hg).1
  have htrace (k : (ι → ℤ) → ℝ)
      (hk : Summable fun x => (1 + ∑ i, (x i : ℝ) ^ 2) * |k x|) :
      (∑' x, (∑ i, (x i : ℝ) ^ 2) * k x) =
        ∑ i, ∑' x, (x i : ℝ) * (x i : ℝ) * k x := by
    simp_rw [Finset.sum_mul, pow_two]
    apply Summable.tsum_finsetSum
    intro i _
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using summable_abs_lattice_second_entry hk i i
  change (∑' x, (∑ i, (x i : ℝ) ^ 2) * c x) = _
  rw [htrace c hc, htrace f hf, htrace g hg, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [c]
  rw [signed_convolution_second_entry hf hg i i,
    tsum_lattice_first_moment_eq_zero_of_even hfe i,
    tsum_lattice_first_moment_eq_zero_of_even hge i]
  simp

end PercLib.Analysis
