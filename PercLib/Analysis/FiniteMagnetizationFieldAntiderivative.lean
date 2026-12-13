/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The finite magnetization field comparison

## Main results

* `finite_magnetization_sq_le_of_derivative_bound` compares the square of the
  magnetization to the logarithmic antiderivative on a closed field interval
  starting at zero.
-/

@[expose] public section

namespace PercLib.Analysis

open Set

private theorem hasDerivAt_field_comparison (κ : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ (2 / κ) * Real.log (1 / (1 - s)))
      (2 / (κ * (1 - t))) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have hlog := (hsub.log (sub_pos.mpr ht).ne').neg.const_mul (2 / κ)
  have hderiv : (2 / κ) * (-((-1 : ℝ) / (1 - t))) = 2 / (κ * (1 - t)) := by
    rw [neg_div, neg_neg, div_mul_div_comm, mul_one]
  rw [hderiv] at hlog
  simpa only [one_div, Real.log_inv, Pi.neg_apply] using hlog

/-- A derivative bound on the open field interval and continuity at zero give the
finite field bound for every field in `[0, 1)`. -/
theorem finite_magnetization_sq_le_of_derivative_bound {κ : ℝ} (_hκ : 0 < κ)
    {M D : ℝ → ℝ} (hM : ContinuousOn M (Ico 0 1)) (hzero : M 0 = 0)
    (hrange : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ M t ∧ M t ≤ 1)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt M (D t) t)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, 2 * M t * D t ≤ 2 / (κ * (1 - t)))
    {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) 1) :
    M γ ^ 2 ≤ min 1 ((2 / κ) * Real.log (1 / (1 - γ))) := by
  let F : ℝ → ℝ := fun t ↦ (2 / κ) * Real.log (1 / (1 - t)) - M t ^ 2
  have hsub : Icc (0 : ℝ) γ ⊆ Ico 0 1 :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hγ.2⟩
  have hcontLog : ContinuousOn (fun t : ℝ ↦ (2 / κ) * Real.log (1 / (1 - t)))
      (Icc (0 : ℝ) γ) := fun t ht ↦
    (hasDerivAt_field_comparison κ (hsub ht).2).continuousAt.continuousWithinAt
  have hcont : ContinuousOn F (Icc (0 : ℝ) γ) :=
    hcontLog.sub ((hM.mono hsub).pow 2)
  have hinner : interior (Icc (0 : ℝ) γ) ⊆ Ioo 0 1 := by
    rw [interior_Icc]
    exact fun _ ht ↦ ⟨ht.1, ht.2.trans hγ.2⟩
  have hdiff (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (2 / (κ * (1 - t)) - 2 * M t * D t) t := by
    apply (hasDerivAt_field_comparison κ ht.2).sub
    simpa using (hderiv t ht).fun_pow 2
  have hmono : MonotoneOn F (Icc (0 : ℝ) γ) := by
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 γ) hcont
      (fun t ht ↦ (hdiff t (hinner ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (hbound t (hinner ht)))
  have hFzero : F 0 = 0 := by simp [F, hzero]
  have hcomp : 0 ≤ F γ := hFzero ▸
    hmono (left_mem_Icc.mpr hγ.1) (right_mem_Icc.mpr hγ.1) hγ.1
  refine le_min ?_ (sub_nonneg.mp hcomp)
  calc
    M γ ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (hrange γ hγ).1 (hrange γ hγ).2 2
    _ = 1 := one_pow 2

end PercLib.Analysis
