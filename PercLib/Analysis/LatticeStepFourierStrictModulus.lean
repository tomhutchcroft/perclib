/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Analysis.LatticeFourier.Basic
public import Mathlib.Analysis.Convex.TriangleEquality
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Strict Fourier modulus for lazy generating lattice steps

A positive average of unit phases has unit norm only when its phases coincide.
For a generating step set containing zero, that forces the torus character
to be trivial.

## Main results

* `norm_lattice_step_fourier_le_one` is the uniform norm bound.
* `norm_lattice_step_fourier_eq_one_iff` characterizes its equality case.
-/

@[expose] public section

open Finset UnitAddTorus

namespace PercLib.Analysis

private theorem norm_weighted_unit_phase {ι : Type*} {S : Finset ι} {p : ι → ℝ}
    {u : ι → ℂ} (hp : ∀ z ∈ S, 0 ≤ p z) (hu : ∀ z ∈ S, ‖u z‖ = 1)
    {z : ι} (hz : z ∈ S) : ‖(p z : ℂ) * u z‖ = p z := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp z hz), hu z hz, mul_one]

/-- Equality for a positive unit-phase average forces its phases to coincide. -/
private theorem exists_eq_of_norm_weighted_unit_phase_eq_one {ι : Type*}
    {S : Finset ι} {p : ι → ℝ} {u : ι → ℂ} (hp : ∀ z ∈ S, 0 < p z)
    (hsum : ∑ z ∈ S, p z = 1) (hu : ∀ z ∈ S, ‖u z‖ = 1)
    (heq : ‖∑ z ∈ S, (p z : ℂ) * u z‖ = 1) :
    ∃ c : ℂ, ∀ z ∈ S, u z = c := by
  have hnorm (z : ι) (hz : z ∈ S) : ‖(p z : ℂ) * u z‖ = p z :=
    norm_weighted_unit_phase (fun y hy ↦ (hp y hy).le) hu hz
  have htriangle : ‖∑ z ∈ S, (p z : ℂ) * u z‖ = ∑ z ∈ S, ‖(p z : ℂ) * u z‖ := by
    rw [heq, sum_congr rfl (fun z hz ↦ hnorm z hz), hsum]
  obtain ⟨c, hc⟩ := norm_sum_eq_iff_exists_smul.mp htriangle
  refine ⟨c, fun z hz ↦ ?_⟩
  have he := hc z hz
  rw [hnorm z hz, Complex.real_smul] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hp z hz).ne') he

variable {d : ℕ}

/-- The Fourier average of nonnegative step weights of total mass one has norm at most one. -/
theorem norm_lattice_step_fourier_le_one (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) (θ : UnitAddTorus (Fin d)) :
    ‖∑ z ∈ S, (p z : ℂ) * mFourier z θ‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans_eq ?_
  rw [sum_congr rfl (fun z hz ↦ norm_weighted_unit_phase hp (fun y _ ↦
    norm_mFourier_apply (n := y) (z := θ)) hz), hsum]

/-- The Fourier norm equals one only at the torus identity for positive weights on a
generating lattice step set containing zero. -/
theorem norm_lattice_step_fourier_eq_one_iff (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ)
    (hzero : 0 ∈ S) (hgen : AddSubgroup.closure (S : Set (Fin d → ℤ)) = ⊤)
    (hp : ∀ z ∈ S, 0 < p z) (hsum : ∑ z ∈ S, p z = 1) (θ : UnitAddTorus (Fin d)) :
    ‖∑ z ∈ S, (p z : ℂ) * mFourier z θ‖ = 1 ↔ θ = 0 := by
  classical
  constructor
  · intro heq
    obtain ⟨c, hc⟩ := exists_eq_of_norm_weighted_unit_phase_eq_one hp hsum
      (fun y _ ↦ norm_mFourier_apply (n := y) (z := θ)) heq
    have hc₁ : c = 1 := by simpa [mFourier_zero] using (hc 0 hzero).symm
    let K : AddSubgroup (Fin d → ℤ) :=
      { carrier := {z | mFourier z θ = 1}
        zero_mem' := by simp [mFourier_zero]
        add_mem' := by
          intro x y hx hy
          change mFourier x θ = 1 at hx
          change mFourier y θ = 1 at hy
          change mFourier (x + y) θ = 1
          rw [mFourier_add, hx, hy, mul_one]
        neg_mem' := by
          intro x hx
          change mFourier x θ = 1 at hx
          change mFourier (-x) θ = 1
          rw [mFourier_neg, hx, map_one] }
    have hK : AddSubgroup.closure (S : Set (Fin d → ℤ)) ≤ K := by
      rw [AddSubgroup.closure_le]
      exact fun z hz ↦ (hc z hz).trans hc₁
    rw [hgen] at hK
    funext i
    have hmem : Pi.single i (1 : ℤ) ∈ K := hK (by simp)
    change mFourier (Pi.single i (1 : ℤ)) θ = 1 at hmem
    rw [mFourier_single, fourier_one] at hmem
    apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
    apply Subtype.ext
    simpa only [Pi.zero_apply, AddCircle.toCircle_zero, Circle.coe_one] using hmem
  · rintro rfl
    have hm (z : Fin d → ℤ) : mFourier z (0 : UnitAddTorus (Fin d)) = 1 := by
      simp [mFourier]
    simp_rw [hm, mul_one]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, norm_one]

end PercLib.Analysis
