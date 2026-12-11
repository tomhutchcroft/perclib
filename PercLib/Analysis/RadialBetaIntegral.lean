/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Radial beta integrals

The change of variables `u = r²/a` reduces the radial power kernel to Euler's second
beta integral. At integer arguments, the gamma factors are factorials.
-/

@[expose] public section

open MeasureTheory Set

namespace PercLib.Analysis

/-- A radial power kernel is integrable on the positive half-line, with the
integer-parameter beta integral as its value. -/
theorem integral_Ioi_pow_mul_inv_one_add_sq_div_pow (m n : ℕ) (hmn : m + 2 ≤ n)
    (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ (2 * m + 1) * (1 + r ^ 2 / a)⁻¹ ^ n) (Ioi 0) ∧
    (∫ r : ℝ in Ioi 0, r ^ (2 * m + 1) * (1 + r ^ 2 / a)⁻¹ ^ n) =
      a ^ (m + 1) * (m.factorial * (n - m - 2).factorial : ℝ) /
        (2 * (n - 1).factorial) := by
  let k := n - m - 2
  have hmn' : m + 1 + (k + 1) = n := by dsimp [k]; omega
  have hsum : (m : ℝ) + 1 + ((k : ℝ) + 1) = n := by exact_mod_cast hmn'
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hk : 0 < (k : ℝ) + 1 := by positivity
  let f := fun u : ℝ => u ^ m * (1 + u)⁻¹ ^ n
  have hf : IntegrableOn f (Ioi 0) := by
    simpa only [f, add_sub_cancel_right, hsum, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
      using TauCeti.integrableOn_rpow_mul_one_add_rpow hm hk
  have hbeta : (∫ u in Ioi 0, f u) = ProbabilityTheory.beta (m + 1) (k + 1) := by
    simpa only [f, add_sub_cancel_right, hsum, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
      using TauCeti.integral_rpow_mul_one_add_rpow hm hk
  have hn : n - 1 + 1 = n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hn
  have hgamma : Real.Gamma n = ((n - 1).factorial : ℝ) := by
    rw [← hcast, Real.Gamma_nat_eq_factorial]
  let C := a ^ (m + 1) / 2
  let g := fun u => C * f u
  let F := fun r : ℝ => r ^ (2 * m + 1) * (1 + r ^ 2 / a)⁻¹ ^ n
  have himage : (fun r : ℝ => r ^ 2 / a) '' Ioi 0 = Ioi 0 := by
    simpa using TauCeti.image_sq_div_const_Ioi ha (y := 0) le_rfl
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ 2 / a) (2 * r / a) (Ioi 0) r :=
    fun r _ => (TauCeti.hasDerivAt_sq_div_const a r).hasDerivWithinAt
  have hinj := TauCeti.injOn_sq_div_const_Ioi ha.ne'
  have htransform : EqOn (fun r : ℝ => |2 * r / a| • g (r ^ 2 / a)) F (Ioi 0) := by
    intro r hr
    have hr' : 0 < r := hr
    dsimp [g, C, f, F]
    rw [abs_of_pos (by positivity), div_pow, ← pow_mul, pow_succ a m,
      pow_succ r (2 * m)]
    field_simp [ha.ne']
  have hg : IntegrableOn g (Ioi 0) := hf.const_mul C
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj g
  rw [himage] at hchange
  refine ⟨(hchange.mp hg).congr_fun htransform measurableSet_Ioi, ?_⟩
  change (∫ r in Ioi 0, F r) = _
  calc
    _ = ∫ r in Ioi 0, |2 * r / a| • g (r ^ 2 / a) :=
      (setIntegral_congr_fun measurableSet_Ioi htransform).symm
    _ = ∫ u in Ioi 0, g u := by
      symm
      calc
        _ = ∫ u in (fun r : ℝ => r ^ 2 / a) '' Ioi 0, g u := by rw [himage]
        _ = _ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
    _ = _ := by
      simp only [g, integral_const_mul, hbeta, ProbabilityTheory.beta, hsum,
        Real.Gamma_nat_eq_factorial, hgamma, C, k]
      rw [div_mul_div_comm]

end PercLib.Analysis
