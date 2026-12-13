/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Limit of the marginal ODE integrating factor

For an integrable coefficient on a half-line, the accumulated integral
converges. Exponentiation gives a strictly positive limit, so the reciprocal
converges as well.

## Main results

* `tendsto_marginal_ode_integrating_factor` gives the integral, factor and
  reciprocal limits and strict positivity of the factor limit.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PercLib.Analysis

/-- The improper integral of the coefficient gives the limiting exponent of the
integrating factor. The factor and its reciprocal converge for every real multiplier. -/
theorem tendsto_marginal_ode_integrating_factor {b : ℝ → ℝ} {t₀ : ℝ}
    (hb : IntegrableOn b (Ioi t₀)) (κ : ℝ) :
    let B := fun t : ℝ ↦ ∫ s in t₀..t, b s
    let Blim := ∫ s in Ioi t₀, b s
    let H := fun t ↦ Real.exp (κ * B t)
    let Hlim := Real.exp (κ * Blim)
    Tendsto B atTop (𝓝 Blim) ∧ 0 < Hlim ∧ Tendsto H atTop (𝓝 Hlim) ∧
      Tendsto (fun t ↦ 1 / H t) atTop (𝓝 (1 / Hlim)) := by
  dsimp only
  have hB := intervalIntegral_tendsto_integral_Ioi t₀ hb tendsto_id
  have hH : Tendsto (fun t ↦ Real.exp (κ * (∫ s in t₀..t, b s))) atTop
      (𝓝 (Real.exp (κ * (∫ s in Ioi t₀, b s)))) :=
    (Real.continuous_exp.tendsto _).comp (hB.const_mul κ)
  have hpos := Real.exp_pos (κ * (∫ s in Ioi t₀, b s))
  exact ⟨hB, hpos, hH, by simpa only [one_div] using hH.inv₀ hpos.ne'⟩

end PercLib.Analysis
