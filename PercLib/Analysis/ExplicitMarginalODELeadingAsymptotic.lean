/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Leading asymptotics for the explicit marginal ODE

The bracket in the scalar solution is an affine function of the logarithm.
Its slope determines the normalized solution at infinity.

## Main results

* `tendsto_marginal_ode_bracket_div_log` gives the limit of the bracket divided by the logarithm.
* `tendsto_marginal_ode_normalized` gives the normalized solution limit.
* `tendsto_marginal_ode_normalized_two` gives the exponent-two specialization.
-/

@[expose] public section

open Filter Topology

namespace PercLib.Analysis

/-- The constant part of the explicit bracket vanishes after division by `log r`. -/
theorem tendsto_marginal_ode_bracket_div_log (a γ C g₀ r₀ : ℝ) (hr₀ : 1 < r₀) :
    let B (r : ℝ) := r₀ ^ (a * γ) * g₀ ^ (-γ) + a * γ * C * Real.log (r / r₀)
    Tendsto (fun r => B r / Real.log r) atTop (𝓝 (a * γ * C)) := by
  intro B
  let d := a * γ * C
  let k := r₀ ^ (a * γ) * g₀ ^ (-γ)
  have h₀ : 0 < r₀ := zero_lt_one.trans hr₀
  have hconst : Tendsto (fun r : ℝ => (k - d * Real.log r₀) / Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto (fun r : ℝ => (k - d * Real.log r₀) / Real.log r + d) atTop (𝓝 d) := by
    simpa only [zero_add] using hconst.add_const d
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop r₀] with r hr
  have hrpos : 0 < r := h₀.trans_le hr
  have hlog : 0 < Real.log r := Real.log_pos (hr₀.trans_le hr)
  symm
  change (k + d * Real.log (r / r₀)) / Real.log r = _
  rw [Real.log_div hrpos.ne' h₀.ne',
    show k + d * (Real.log r - Real.log r₀) = (k - d * Real.log r₀) + d * Real.log r by ring,
    add_div, mul_div_cancel_right₀ _ hlog.ne']

/-- The explicit scalar solution has leading logarithmic factor
`(a * γ * C)^(-1 / γ) * (log r)^(-1 / γ)` after dividing by `r^a`. -/
theorem tendsto_marginal_ode_normalized (a γ C g₀ r₀ : ℝ)
    (ha : 0 < a) (hγ : 0 < γ) (hC : 0 < C) (hg₀ : 0 < g₀) (hr₀ : 1 < r₀) :
    let B (r : ℝ) := r₀ ^ (a * γ) * g₀ ^ (-γ) + a * γ * C * Real.log (r / r₀)
    let G (r : ℝ) := r ^ a * B r ^ (-1 / γ)
    Tendsto (fun r => G r * (Real.log r) ^ (1 / γ) / r ^ a) atTop
      (𝓝 ((a * γ * C) ^ (-1 / γ))) := by
  intro B G
  have hd : 0 < a * γ * C := mul_pos (mul_pos ha hγ) hC
  have hr₀pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hB : Tendsto (fun r => B r / Real.log r) atTop (𝓝 (a * γ * C)) :=
    tendsto_marginal_ode_bracket_div_log a γ C g₀ r₀ hr₀
  refine (hB.rpow_const (p := (-1 / γ)) (.inl hd.ne')).congr' ?_
  filter_upwards [eventually_ge_atTop r₀] with r hr
  have hrpos : 0 < r := hr₀pos.trans_le hr
  have hlog : 0 < Real.log r := Real.log_pos (hr₀.trans_le hr)
  have hgap : 0 ≤ Real.log (r / r₀) := Real.log_nonneg ((le_div_iff₀ hr₀pos).2 (by simpa using hr))
  have hBpos : 0 < B r :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos hr₀pos _) (Real.rpow_pos_of_pos hg₀ _))
      (mul_nonneg hd.le hgap)
  calc
    (B r / Real.log r) ^ (-1 / γ) = B r ^ (-1 / γ) * (Real.log r) ^ (1 / γ) := by
      rw [Real.div_rpow hBpos.le hlog.le, neg_div, Real.rpow_neg hlog.le, div_inv_eq_mul]
    _ = G r * (Real.log r) ^ (1 / γ) / r ^ a := by
      dsimp only [G]
      rw [mul_assoc, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hrpos a).ne']

/-- At `γ = 2` the logarithmic normalization has exponent one half. -/
theorem tendsto_marginal_ode_normalized_two (a C g₀ r₀ : ℝ)
    (ha : 0 < a) (hC : 0 < C) (hg₀ : 0 < g₀) (hr₀ : 1 < r₀) :
    let B (r : ℝ) := r₀ ^ (2 * a) * g₀ ^ (-(2 : ℝ)) + 2 * a * C * Real.log (r / r₀)
    let G (r : ℝ) := r ^ a * B r ^ (-1 / 2 : ℝ)
    Tendsto (fun r => G r * (Real.log r) ^ (1 / 2 : ℝ) / r ^ a) atTop
      (𝓝 ((2 * a * C) ^ (-1 / 2 : ℝ))) := by
  simpa only [mul_comm a (2 : ℝ)] using
    tendsto_marginal_ode_normalized a 2 C g₀ r₀ ha (by norm_num) hC hg₀ hr₀

end PercLib.Analysis
