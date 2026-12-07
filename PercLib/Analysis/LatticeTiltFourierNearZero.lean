/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
The local Fourier estimate for finite tilted lattice steps in the wiki article
“Branching random walk”, in the tilted convolution bound.
-/
module

public import PercLib.Analysis.LatticeFourier.Basic
public import PercLib.Analysis.LatticeStepCovariance
public import PercLib.Analysis.LatticeStepExponentialTilt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The local Gaussian bound for tilted lattice steps

The squared Fourier modulus is a sum over two steps. The zero step gives a
lower bound on the deficit in terms of a quadratic form.

## Main results

* `one_sub_sq_norm_latticeFourierRadians_eq_sum` is the finite difference-of-steps identity.
* `norm_latticeFourierRadians_exponential_tilt_le_gaussian_near_zero` gives the bound.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace PercLib.Analysis

variable {d : ℕ}

/-- For finite real weights of mass one, the deficit in the squared Fourier modulus
is the average cosine deficit of the difference of two steps. -/
theorem one_sub_sq_norm_latticeFourierRadians_eq_sum (S : Finset (Fin d → ℤ))
    (q : (Fin d → ℤ) → ℝ) (hsum : ∑ z ∈ S, q z = 1)
    (hzero : ∀ z ∉ S, q z = 0) (k : Fin d → ℝ) :
    1 - ‖latticeFourierRadians (fun z => (q z : ℂ)) k‖ ^ 2 =
      ∑ z ∈ S, ∑ w ∈ S, q z * q w *
        (1 - Real.cos (∑ i, k i * ((z - w) i : ℝ))) := by
  let phase (z : Fin d → ℤ) : ℝ := ∑ i, k i * (z i : ℝ)
  let a (z : Fin d → ℤ) : ℂ := (q z : ℂ) * Complex.exp ((phase z : ℂ) * Complex.I)
  have hFourier : latticeFourierRadians (fun z => (q z : ℂ)) k = ∑ z ∈ S, a z := by
    rw [latticeFourierRadians_eq_tsum, tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      simp only [a, phase, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [mul_comm Complex.I]
    · intro z hz
      simp [hzero z hz]
  have hpair (z w : Fin d → ℤ) :
      (a z * conj (a w)).re = q z * q w * Real.cos (phase (z - w)) := by
    have hphase : phase (z - w) = phase z - phase w := by
      simp only [phase, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    simp only [a, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hmul : (q z : ℂ) * Complex.exp ((phase z : ℂ) * Complex.I) *
        ((q w : ℂ) * Complex.exp ((phase w : ℂ) * -Complex.I)) =
        ((q z * q w : ℝ) : ℂ) * Complex.exp ((phase (z - w) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul, hphase, Complex.ofReal_sub]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hnorm : ‖latticeFourierRadians (fun z => (q z : ℂ)) k‖ ^ 2 =
      ∑ z ∈ S, ∑ w ∈ S, q z * q w * Real.cos (phase (z - w)) := by
    calc
      _ = ((∑ z ∈ S, a z) * conj (∑ w ∈ S, a w)).re := by
        rw [hFourier, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      _ = _ := by
        rw [map_sum, Finset.sum_mul_sum]
        simp only [Complex.re_sum, hpair]
  rw [hnorm]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
  rw [hsum]

private theorem exists_lattice_step_quadratic_floor (hd : 0 < d)
    (S : Finset (Fin d → ℤ))
    (hgen : AddSubgroup.closure (S : Set (Fin d → ℤ)) = ⊤) :
    ∃ b : ℝ, 0 < b ∧ ∀ k : Fin d → ℝ,
      b * (∑ i, (k i) ^ 2) ≤ ∑ z ∈ S, (∑ i, k i * (z i : ℝ)) ^ 2 := by
  let F (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ z ∈ S, (∑ i, x i * (z i : ℝ)) ^ 2
  have hpos (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) : 0 < F x := by
    let v : Fin d → ℝ := fun i => x i
    have hv : v ≠ 0 := by
      intro h
      apply hx
      ext i
      exact congrFun h i
    have hM := (Matrix.posDef_iff_dotProduct_mulVec.mp
      (lattice_step_matrix_posDef S (fun _ => 1) (fun _ _ => zero_lt_one) hgen)).2 hv
    rw [show star v = v by ext i; simp, lattice_step_matrix_quadratic_form] at hM
    simpa only [F, v, dotProduct, one_mul] using hM
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hs hF.continuousOn
  have hune : u ≠ 0 := by
    intro he
    simp [he] at hu
  refine ⟨F u, hpos u hune, fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    simp
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 k
  have hx : x ≠ 0 := by
    intro he
    apply hk
    exact congrArg WithLp.ofLp he
  let v : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, show ‖v‖ = ‖x‖⁻¹ * ‖x‖ by
      simp [v, norm_smul]]
    exact inv_mul_cancel₀ hnorm
  have hscale (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) : F (r • y) = r ^ 2 * F y := by
    change (∑ z ∈ S, (∑ i, (r * y i) * (z i : ℝ)) ^ 2) = r ^ 2 * F y
    unfold F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [mul_assoc r]
    rw [← Finset.mul_sum, mul_pow]
  have hFx : F x = ‖x‖ ^ 2 * F v := by
    rw [← hscale, show ‖x‖ • v = x from smul_inv_smul₀ hnorm x]
  have hbound : F u * ‖x‖ ^ 2 ≤ F x := by
    rw [hFx, mul_comm (F u)]
    exact mul_le_mul_of_nonneg_left (hmin hv) (sq_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq x] at hbound
  simpa only [F, x, PiLp.toLp_apply] using hbound

private theorem exists_uniform_tilt_weight_floor
    (S : Finset (Fin d → ℤ)) (hS : S.Nonempty)
    {Λ : Set (Fin d → ℝ)} (hΛ : IsCompact Λ) (hΛne : Λ.Nonempty)
    (q : (Fin d → ℝ) → (Fin d → ℤ) → ℝ)
    (hcont : ∀ z ∈ S, Continuous (fun tilt => q tilt z))
    (hpos : ∀ tilt, ∀ z ∈ S, 0 < q tilt z) :
    ∃ m : ℝ, 0 < m ∧ ∀ tilt ∈ Λ, ∀ z ∈ S, m ≤ q tilt z := by
  classical
  have hmin (z : ↥S) : ∃ m : ℝ, 0 < m ∧ ∀ tilt ∈ Λ, m ≤ q tilt z := by
    obtain ⟨tilt, htilt, hleast⟩ := hΛ.exists_isMinOn hΛne (hcont z z.property).continuousOn
    exact ⟨q tilt z, hpos tilt z z.property, fun μ hμ => hleast hμ⟩
  choose m hm hmlow using hmin
  obtain ⟨z, hz⟩ := hS
  let : Nonempty ↥S := ⟨⟨z, hz⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (univ : Finset ↥S) m univ_nonempty
  exact ⟨m j, hm j, fun tilt htilt z hz =>
    (hj ⟨z, hz⟩ (mem_univ _)).trans (hmlow ⟨z, hz⟩ tilt htilt)⟩

private theorem exists_uniform_phase_radius
    (S : Finset (Fin d → ℤ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin d → ℝ, (∑ i, (k i) ^ 2) ≤ δ ^ 2 →
      ∀ z ∈ S, |∑ i, k i * (z i : ℝ)| ≤ 1 := by
  let R : ℝ := ∑ z ∈ S, ∑ i, |(z i : ℝ)|
  have hR : 0 ≤ R := by positivity
  have hRpos : 0 < 1 + R := by positivity
  let δ : ℝ := (1 + R)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hRpos
  refine ⟨δ, hδ, fun k hk z hz => ?_⟩
  have hcoord (i : Fin d) : |k i| ≤ δ :=
    abs_le_of_sq_le_sq ((single_le_sum (fun j _ => sq_nonneg (k j)) (mem_univ i)).trans hk) hδ.le
  calc
    |∑ i, k i * (z i : ℝ)| ≤ ∑ i, |k i * (z i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, δ * |(z i : ℝ)| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcoord i) (abs_nonneg _)
    _ = δ * ∑ i, |(z i : ℝ)| := (Finset.mul_sum ..).symm
    _ ≤ δ * R :=
      mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun y => ∑ i, |(y i : ℝ)|) (fun y _ => by positivity) hz) hδ.le
    _ ≤ 1 := by
      change (1 + R)⁻¹ * R ≤ 1
      rw [← div_eq_inv_mul]
      exact (div_le_one hRpos).2 (by linarith)

/-- On a compact family of exponential tilts, the Fourier modulus of a finite generating
step law with a positive holding weight has a common Gaussian bound near zero. -/
theorem norm_latticeFourierRadians_exponential_tilt_le_gaussian_near_zero (hd : 0 < d)
    (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ)
    (h0 : (0 : Fin d → ℤ) ∈ S)
    (hp : ∀ z ∈ S, 0 < p z) (hsum : ∑ z ∈ S, p z = 1)
    (hgen : AddSubgroup.closure (S : Set (Fin d → ℤ)) = ⊤)
    {Λ : Set (Fin d → ℝ)} (hΛ : IsCompact Λ) :
    let q (tilt : Fin d → ℝ) (z : Fin d → ℤ) : ℝ :=
      if z ∈ S then p z * Real.exp (∑ i, tilt i * (z i : ℝ)) /
        (∑ w ∈ S, p w * Real.exp (∑ i, tilt i * (w i : ℝ))) else 0
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ tilt ∈ Λ, ∀ k : Fin d → ℝ, (∑ i, (k i) ^ 2) ≤ δ ^ 2 →
      ‖latticeFourierRadians (fun z => (q tilt z : ℂ)) k‖ ≤ Real.exp (-c * ∑ i, (k i) ^ 2) := by
  classical
  intro q
  by_cases hΛne : Λ.Nonempty
  · let M (tilt : Fin d → ℝ) := ∑ w ∈ S, p w * Real.exp (∑ i, tilt i * (w i : ℝ))
    have hM (tilt : Fin d → ℝ) : 0 < M tilt :=
      lattice_step_exponential_tilt_mass_pos S p tilt (fun z hz => (hp z hz).le) hsum
    have hqpos (tilt : Fin d → ℝ) (z : Fin d → ℤ) (hz : z ∈ S) : 0 < q tilt z := by
      simp only [q, ite_eq_left hz]
      exact div_pos (mul_pos (hp z hz) (Real.exp_pos _)) (hM tilt)
    have hqcont (z : Fin d → ℤ) (hz : z ∈ S) : Continuous (fun tilt => q tilt z) := by
      simp only [q, ite_eq_left hz]
      exact Continuous.div (by fun_prop) (by fun_prop) (fun tilt => (hM tilt).ne')
    have hqsum (tilt : Fin d → ℝ) : ∑ z ∈ S, q tilt z = 1 := by
      have hq (z : Fin d → ℤ) (hz : z ∈ S) :
          q tilt z = p z * Real.exp (∑ i, tilt i * (z i : ℝ)) / M tilt := by
        simp only [q, ite_eq_left hz, M]
      calc
        (∑ z ∈ S, q tilt z) = ∑ z ∈ S, p z * Real.exp (∑ i, tilt i * (z i : ℝ)) / M tilt :=
          Finset.sum_congr rfl hq
        _ = 1 := by rw [← Finset.sum_div]; exact div_self (hM tilt).ne'
    have hqzero (tilt : Fin d → ℝ) (z : Fin d → ℤ) (hz : z ∉ S) : q tilt z = 0 := by
      simp only [q, ite_eq_right hz]
    obtain ⟨m, hm, hmlow⟩ := exists_uniform_tilt_weight_floor S ⟨0, h0⟩ hΛ hΛne q hqcont hqpos
    obtain ⟨b, hb, hquad⟩ := exists_lattice_step_quadratic_floor hd S hgen
    obtain ⟨δ, hδ, hphase⟩ := exists_uniform_phase_radius S
    let A : ℝ := m ^ 2 * (2 / Real.pi ^ 2)
    have hA : 0 < A := by positivity
    refine ⟨A * b / 2, δ, by positivity, hδ, fun tilt htilt k hk => ?_⟩
    have hkeep (z : Fin d → ℤ) (hz : z ∈ S) :
        A * (∑ i, k i * (z i : ℝ)) ^ 2 ≤
          ∑ w ∈ S, q tilt z * q tilt w * (1 - Real.cos (∑ i, k i * ((z - w) i : ℝ))) := by
      let θ := ∑ i, k i * (z i : ℝ)
      have hcos : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
        have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
        linarith [Real.cos_le_one_sub_mul_cos_sq ((hphase k hk z hz).trans hπ)]
      have hweights : m ^ 2 ≤ q tilt z * q tilt 0 := by
        rw [pow_two]
        exact mul_le_mul (hmlow tilt htilt z hz) (hmlow tilt htilt 0 h0) hm.le (hqpos tilt z hz).le
      calc
        A * θ ^ 2 = m ^ 2 * (2 / Real.pi ^ 2 * θ ^ 2) := by unfold A; ring
        _ ≤ (q tilt z * q tilt 0) * (2 / Real.pi ^ 2 * θ ^ 2) :=
          mul_le_mul_of_nonneg_right hweights (by positivity)
        _ ≤ q tilt z * q tilt 0 * (1 - Real.cos θ) :=
          mul_le_mul_of_nonneg_left hcos (mul_nonneg (hqpos tilt z hz).le (hqpos tilt 0 h0).le)
        _ ≤ ∑ w ∈ S, q tilt z * q tilt w * (1 - Real.cos (∑ i, k i * ((z - w) i : ℝ))) := by
          simpa only [sub_zero, θ] using
            (single_le_sum (f := fun w => q tilt z * q tilt w *
              (1 - Real.cos (∑ i, k i * ((z - w) i : ℝ))))
              (fun w hw => mul_nonneg
                (mul_nonneg (hqpos tilt z hz).le (hqpos tilt w hw).le)
                (sub_nonneg.mpr (Real.cos_le_one _))) h0)
    have hdeficit : A * b * (∑ i, (k i) ^ 2) ≤
        1 - ‖latticeFourierRadians (fun z => (q tilt z : ℂ)) k‖ ^ 2 := by
      rw [one_sub_sq_norm_latticeFourierRadians_eq_sum S _ (hqsum tilt) (hqzero tilt)]
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hquad k) hA.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hkeep
    apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [pow_two (Real.exp _), ← Real.exp_add]
    have he : -(A * b / 2) * (∑ i, (k i) ^ 2) + -(A * b / 2) * (∑ i, (k i) ^ 2) =
        -(A * b * (∑ i, (k i) ^ 2)) := by ring
    rw [he]
    exact (by linarith : ‖latticeFourierRadians (fun z => (q tilt z : ℂ)) k‖ ^ 2 ≤
      -(A * b * (∑ i, (k i) ^ 2)) + 1).trans (Real.add_one_le_exp _)
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun tilt htilt => (hΛne ⟨tilt, htilt⟩).elim⟩

end PercLib.Analysis
