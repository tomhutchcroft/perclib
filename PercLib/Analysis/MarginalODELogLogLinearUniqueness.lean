/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The linear equation for the log-log correction

Dividing the transformed solution by time reduces its equation to the derivative
of a logarithm. All the within derivatives below include the initial endpoint.

## Main results

* `hasDerivWithinAt_loglog_linear_div` computes the quotient derivative.
* `eq_loglog_linear_solution` gives the unique formula on the half-line.
* `loglog_linear_solution_pos` proves positivity of the explicit formula.
-/

@[expose] public section

open Set

namespace PercLib.Analysis

/-- The quotient of a transformed solution by time has derivative `d / t`. -/
theorem hasDerivWithinAt_loglog_linear_div {W : ℝ → ℝ} {d t₀ t : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hW : HasDerivWithinAt W (W t / t + d) (Ici t₀) t) :
    HasDerivWithinAt (fun s ↦ W s / s) (d / t) (Ici t₀) t := by
  have htne : t ≠ 0 := (ht₀.trans_le ht).ne'
  have hquot := hW.fun_div (hasDerivAt_id' t).hasDerivWithinAt htne
  convert hquot using 1
  field_simp [htne]
  ring

/-- The initial value and the linear equation determine the solution on the
entire half-line. -/
theorem eq_loglog_linear_solution {W : ℝ → ℝ} {d t₀ w₀ : ℝ}
    (ht₀ : 0 < t₀) (hInit : W t₀ = w₀)
    (hW : ∀ t ∈ Ici t₀, HasDerivWithinAt W (W t / t + d) (Ici t₀) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    W t = t * (w₀ / t₀ + d * Real.log (t / t₀)) := by
  let F := fun s : ℝ ↦ W s / s - d * Real.log s
  have hF : ∀ s ∈ Ici t₀, HasDerivWithinAt F 0 (Ici t₀) s := by
    intro s hs
    have hquot := hasDerivWithinAt_loglog_linear_div ht₀ hs (hW s hs)
    have hlog : HasDerivWithinAt (fun x ↦ d * Real.log x) (d * s⁻¹) (Ici t₀) s :=
      ((Real.hasDerivAt_log (ht₀.trans_le hs).ne').const_mul d).hasDerivWithinAt
    simpa only [← div_eq_mul_inv, sub_self, F] using hquot.fun_sub hlog
  have hconst : F t = F t₀ :=
    (convex_Ici t₀).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hF s hs).differentiableWithinAt)
      (fun s hs ↦ by
        simpa using (hF s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici t₀ s hs))
      ht (mem_Ici.mpr le_rfl)
  change W t / t - d * Real.log t = W t₀ / t₀ - d * Real.log t₀ at hconst
  have htpos := ht₀.trans_le ht
  rw [mul_comm t]
  apply (div_eq_iff htpos.ne').mp
  calc
    W t / t = (W t / t - d * Real.log t) + d * Real.log t := by ring
    _ = _ := by rw [hconst, hInit, Real.log_div htpos.ne' ht₀.ne']; ring

/-- Positive initial data and a positive forcing coefficient give a positive
explicit solution, including at the initial endpoint. -/
theorem loglog_linear_solution_pos {d t₀ w₀ t : ℝ} (hd : 0 < d) (ht₀ : 0 < t₀)
    (hw₀ : 0 < w₀) (ht : t₀ ≤ t) :
    0 < t * (w₀ / t₀ + d * Real.log (t / t₀)) := by
  have hratio : 1 ≤ t / t₀ := (le_div_iff₀ ht₀).2 (by simpa using ht)
  exact mul_pos (ht₀.trans_le ht)
    (add_pos_of_pos_of_nonneg (div_pos hw₀ ht₀) (mul_nonneg hd.le (Real.log_nonneg hratio)))

end PercLib.Analysis
