/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Log-time substitution for a marginal ODE coefficient

Under the exponential change of variables, the Jacobian cancels the
reciprocal radius weight.

## Main results

* `integrableOn_marginal_ode_log_time` gives integrability and preserves both
  the signed and absolute tail integrals.
-/

@[expose] public section

open MeasureTheory Set

namespace PercLib.Analysis

/-- An integrable radius-weighted coefficient becomes integrable in log time.
The exponential substitution preserves both its signed integral and its
absolute integral. -/
theorem integrableOn_marginal_ode_log_time {δ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (_hδ : Measurable (fun r : Ioi r₀ ↦ δ r))
    (hint : IntegrableOn (fun r ↦ δ r / r) (Ioi r₀)) :
    IntegrableOn (fun s ↦ δ (Real.exp s)) (Ioi (Real.log r₀)) ∧
      (∫ s in Ioi (Real.log r₀), δ (Real.exp s)) = (∫ r in Ioi r₀, δ r / r) ∧
      (∫ s in Ioi (Real.log r₀), |δ (Real.exp s)|) = (∫ r in Ioi r₀, |δ r / r|) := by
  have hcancel (f : ℝ → ℝ) (s : ℝ) :
      Real.exp s • (f (Real.exp s) / Real.exp s) = f (Real.exp s) := by
    rw [smul_eq_mul, mul_comm, div_mul_cancel₀ _ (Real.exp_pos s).ne']
  have hsub (f : ℝ → ℝ) :
      (∫ s in Ioi (Real.log r₀), f (Real.exp s)) = (∫ r in Ioi r₀, f r / r) := by
    simpa only [Real.exp_log hr₀, hcancel] using
      integral_comp_exp_Ioi (fun r ↦ f r / r) (Real.log r₀)
  refine ⟨?_, hsub δ, ?_⟩
  · have h := integrableOn_comp_exp_Ioi (fun r ↦ δ r / r) (Real.log r₀)
    simpa only [Real.exp_log hr₀, hcancel] using h.mpr (by rwa [Real.exp_log hr₀])
  · calc
      (∫ s in Ioi (Real.log r₀), |δ (Real.exp s)|) = ∫ r in Ioi r₀, |δ r| / r :=
        hsub (fun r ↦ |δ r|)
      _ = ∫ r in Ioi r₀, |δ r / r| := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change |δ r| / r = |δ r / r|
        rw [abs_div, abs_of_pos (hr₀.trans hr)]

end PercLib.Analysis
