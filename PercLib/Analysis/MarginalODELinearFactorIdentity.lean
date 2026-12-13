/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

/-! # The integrating-factor formula for the marginal linear ODE

For a continuous coefficient and forcing, multiplying the unknown by its
integrating factor leaves the weighted forcing as the within derivative.

## Main results

* `marginal_ode_linear_factor_identity` gives the finite-time solution identity on the half-line.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace PercLib.Analysis

/-- The finite-time solution formula for the transformed marginal equation.
The coefficient and forcing may be signed, and the formula holds at the
initial endpoint. -/
theorem marginal_ode_linear_factor_identity {b F W : ℝ → ℝ} {t₀ κ : ℝ}
    (hb : ContinuousOn b (Ici t₀)) (hF : ContinuousOn F (Ici t₀))
    (hW : ∀ t ∈ Ici t₀, HasDerivWithinAt W (F t - κ * b t * W t) (Ici t₀) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    let H := fun s : ℝ ↦ Real.exp (κ * (∫ x in t₀..s, b x))
    0 < H t ∧ W t = (W t₀ + ∫ s in t₀..t, H s * F s) / H t := by
  intro H
  have hpos : 0 < H t := Real.exp_pos _
  refine ⟨hpos, ?_⟩
  have hprimitive (s : ℝ) (hs : s ∈ Ici t₀) :
      HasDerivWithinAt (fun x ↦ ∫ y in t₀..x, b y) (b s) (Ici t₀) s := by
    have hs' : t₀ ≤ s := hs
    have hsub : Icc t₀ s ⊆ Ici t₀ := fun _ hx ↦ hx.1
    have hbInt : IntervalIntegrable b volume t₀ s := (hb.mono hsub).intervalIntegrable_of_Icc hs'
    have hmeas := hb.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ici s
    rcases hs'.eq_or_lt with heq | hlt
    · subst s
      exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi t₀) hbInt
        (hmeas.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
        ((hb t₀ (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self)
    · have hmem : Ici t₀ ∈ 𝓝 s := Ici_mem_nhds hlt
      rw [nhdsWithin_eq_nhds.mpr hmem] at hmeas
      exact (intervalIntegral.integral_hasDerivAt_right hbInt hmeas
        ((hb s hs).continuousAt hmem)).hasDerivWithinAt
  have hH (s : ℝ) (hs : s ∈ Ici t₀) :
      HasDerivWithinAt H (H s * (κ * b s)) (Ici t₀) s :=
    ((hprimitive s hs).const_mul κ).exp
  have hprod (s : ℝ) (hs : s ∈ Ici t₀) :
      HasDerivWithinAt (fun x ↦ H x * W x) (H s * F s) (Ici t₀) s :=
    ((hH s hs).fun_mul (hW s hs)).congr_deriv (by ring)
  have hsubset : Icc t₀ t ⊆ Ici t₀ := fun _ hs ↦ hs.1
  have hproductCont : ContinuousOn (fun s ↦ H s * W s) (Ici t₀) :=
    fun s hs ↦ (hprod s hs).continuousWithinAt
  have hforcingCont : ContinuousOn (fun s ↦ H s * F s) (Ici t₀) :=
    (show ContinuousOn H (Ici t₀) from fun s hs ↦ (hH s hs).continuousWithinAt).mul hF
  have hFTC : (∫ s in t₀..t, H s * F s) = H t * W t - H t₀ * W t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hproductCont.mono hsubset)
      (fun s hs ↦ (hprod s hs.1.le).mono (fun _ hx ↦ hs.1.le.trans hx.le))
      ((hforcingCont.mono hsubset).intervalIntegrable_of_Icc ht)
  have hH₀ : H t₀ = 1 := by simp [H]
  rw [hH₀, one_mul] at hFTC
  apply (eq_div_iff hpos.ne').2
  rw [hFTC]
  ring

end PercLib.Analysis
