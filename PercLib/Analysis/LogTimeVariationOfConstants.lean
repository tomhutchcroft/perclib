/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variation of constants in exponential coordinates

An integrating factor solves the linear equation on a compact interval. Exponential
substitution then gives the solution as an integral against the inverse square weight.
-/

@[expose] public section

open Set MeasureTheory

namespace PercLib.Analysis

/-- The solution formula for a real-valued function satisfying `y' = y + g`,
with the forcing term integrated in exponential coordinates. -/
theorem eq_exp_mul_add_integral_log_of_hasDerivAt {y g : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hy : ∀ l ∈ Icc s t, HasDerivAt y (y l + g l) l)
    (hg : ContinuousOn g (Icc s t)) :
    y t = Real.exp (t - s) * y s +
      Real.exp t * ∫ b in Real.exp s..Real.exp t, g (Real.log b) / b ^ 2 := by
  have hderiv : ∀ l ∈ uIcc s t,
      HasDerivAt (fun x => Real.exp (-x) * y x) (Real.exp (-l) * g l) l := by
    intro l hl
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-l)) l := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_exp (-l)).comp l (hasDerivAt_neg l))
    have hyl := hy l (by simpa only [uIcc_of_le hst] using hl)
    exact (hexp.mul hyl).congr_deriv (by ring)
  have hcont : ContinuousOn (fun l => Real.exp (-l) * g l) (uIcc s t) := by
    rw [uIcc_of_le hst]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul hg
  have hpositive : ∀ b ∈ Real.exp '' uIcc s t, 0 < b := by
    rintro _ ⟨l, _, rfl⟩
    exact Real.exp_pos l
  have hmap : MapsTo Real.log (Real.exp '' uIcc s t) (Icc s t) := by
    rintro _ ⟨l, hl, rfl⟩
    simpa only [Real.log_exp, uIcc_of_le hst] using hl
  have hlog : ContinuousOn Real.log (Real.exp '' uIcc s t) :=
    Real.continuousOn_log.mono fun b hb => by
      simpa only [mem_compl_iff, mem_singleton_iff] using (hpositive b hb).ne'
  have hintegrand : ContinuousOn (fun b => g (Real.log b) / b ^ 2) (Real.exp '' uIcc s t) :=
    (hg.comp hlog hmap).div (continuous_id.pow 2).continuousOn
      (fun b hb => pow_ne_zero _ (hpositive b hb).ne')
  have hsub :
      (∫ l in s..t, Real.exp (-l) * g l) =
        ∫ b in Real.exp s..Real.exp t, g (Real.log b) / b ^ 2 := by
    calc
      _ = ∫ l in s..t, ((fun b => g (Real.log b) / b ^ 2) ∘ Real.exp) l * Real.exp l := by
        apply intervalIntegral.integral_congr
        intro l _
        dsimp
        rw [Real.log_exp, Real.exp_neg]
        field_simp [Real.exp_ne_zero]
      _ = _ := intervalIntegral.integral_comp_mul_deriv'
        (fun l _ => Real.hasDerivAt_exp l) Real.continuous_exp.continuousOn hintegrand
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hsub] at hftc
  have hmul := congrArg (fun z : ℝ => Real.exp t * z) hftc
  simp only [mul_sub, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    ← sub_eq_add_neg] at hmul
  linarith only [hmul]

/-- Applying the linear solution formula to the reciprocal of a nonvanishing solution. -/
theorem one_div_sub_one_eq_of_hasDerivAt {φ ω : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hφ0 : ∀ l ∈ Icc s t, φ l ≠ 0)
    (hφ : ∀ l ∈ Icc s t, HasDerivAt φ (ω l - φ l) l)
    (hω : ContinuousOn ω (Icc s t)) :
    1 / φ t - 1 = Real.exp (t - s) * (1 / φ s - 1) +
      Real.exp t * ∫ b in Real.exp s..Real.exp t,
        (1 - ω (Real.log b) / φ (Real.log b) ^ 2) / b ^ 2 := by
  have hφc : ContinuousOn φ (Icc s t) :=
    fun l hl => (hφ l hl).continuousAt.continuousWithinAt
  apply eq_exp_mul_add_integral_log_of_hasDerivAt hst
    (y := fun l => 1 / φ l - 1) (g := fun l => 1 - ω l / φ l ^ 2)
  · intro l hl
    have hd := ((hφ l hl).inv (hφ0 l hl)).sub_const 1
    simp only [one_div]
    apply hd.congr_deriv
    field_simp [hφ0 l hl]
    ring
  · exact continuousOn_const.sub (hω.div (hφc.pow 2) (fun l hl => pow_ne_zero _ (hφ0 l hl)))

end PercLib.Analysis
