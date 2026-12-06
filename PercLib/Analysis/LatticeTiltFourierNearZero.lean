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

end PercLib.Analysis
