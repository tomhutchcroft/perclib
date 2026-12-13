/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Uniqueness for the positive unperturbed marginal ODE

After removing the leading power and taking the reciprocal power, the equation
has derivative proportional to the reciprocal radius. This determines the
original solution from its initial value.

## Main result

* `positive_marginal_ode_uniqueness` identifies the solution on the closed half-line.
-/

@[expose] public section

open Set

namespace PercLib.Analysis

/-- Every positive solution of the unperturbed marginal equation with the given
initial value agrees with the explicit formula, including at the initial radius. -/
theorem positive_marginal_ode_uniqueness {g : ℝ → ℝ} {a γ C g₀ r₀ : ℝ}
    (_ha : 0 < a) (hγ : 0 < γ) (_hC : 0 < C) (_hg₀ : 0 < g₀) (hr₀ : 1 < r₀)
    (hgpos : ∀ r ∈ Ici r₀, 0 < g r) (hinit : g r₀ = g₀)
    (hg : ∀ r ∈ Ici r₀, HasDerivWithinAt g
      ((a / r) * (1 - C * (r ^ (-a) * g r) ^ γ) * g r) (Ici r₀) r)
    {r : ℝ} (hr : r₀ ≤ r) :
    g r = r ^ a * (r₀ ^ (a * γ) * g₀ ^ (-γ) + a * γ * C * Real.log (r / r₀)) ^ (-1 / γ) := by
  let u (s : ℝ) := s ^ (-a) * g s
  let W (s : ℝ) := (u s) ^ (-γ)
  let L (s : ℝ) := a * γ * C * Real.log (s / r₀)
  have hr₀pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hupos (s : ℝ) (hs : s ∈ Ici r₀) : 0 < u s :=
    mul_pos (Real.rpow_pos_of_pos (hr₀pos.trans_le hs) _) (hgpos s hs)
  have hW (s : ℝ) (hs : s ∈ Ici r₀) :
      HasDerivWithinAt W (a * γ * C / s) (Ici r₀) s := by
    have hspos : 0 < s := hr₀pos.trans_le hs
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ (-a)) (-a * s ^ (-a - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hspos.ne')
    have hu : HasDerivWithinAt u (-a / s * C * (u s) ^ γ * u s) (Ici r₀) s := by
      refine (hp.hasDerivWithinAt.fun_mul (hg s hs)).congr_deriv ?_
      dsimp only [u]
      rw [Real.rpow_sub_one hspos.ne']
      ring
    have hpower : (u s) ^ (-γ - 1) * (u s) ^ γ * u s = 1 := by
      rw [← Real.rpow_add (hupos s hs), show -γ - 1 + γ = -1 by ring,
        Real.rpow_neg_one, inv_mul_cancel₀ (hupos s hs).ne']
    refine (hu.rpow_const (Or.inl (hupos s hs).ne')).congr_deriv ?_
    calc
      -a / s * C * (u s) ^ γ * u s * (-γ) * (u s) ^ (-γ - 1) =
          (a * γ * C / s) * ((u s) ^ (-γ - 1) * (u s) ^ γ * u s) := by ring
      _ = a * γ * C / s := by rw [hpower, mul_one]
  have hL (s : ℝ) (hs : s ∈ Ici r₀) :
      HasDerivWithinAt L (a * γ * C / s) (Ici r₀) s := by
    have hspos : 0 < s := hr₀pos.trans_le hs
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / r₀)) (1 / s) s := by
      have hd := ((hasDerivAt_id s).div_const r₀).log (div_ne_zero hspos.ne' hr₀pos.ne')
      convert hd using 1
      · ext x
        rfl
      · simp only [id_eq]
        field_simp [hspos.ne', hr₀pos.ne']
    simpa only [L, mul_one_div] using (hlog.const_mul (a * γ * C)).hasDerivWithinAt
  have hdiff (s : ℝ) (hs : s ∈ Ici r₀) :
      HasDerivWithinAt (fun x ↦ W x - L x) 0 (Ici r₀) s := by
    simpa only [sub_self] using (hW s hs).fun_sub (hL s hs)
  have hcont : ContinuousOn (fun x ↦ W x - L x) (Icc r₀ r) :=
    fun s hs ↦ (hdiff s hs.1).continuousWithinAt.mono (fun _ hx ↦ hx.1)
  have hconst : W r - L r = W r₀ - L r₀ :=
    constant_of_has_deriv_right_zero hcont
      (fun s hs ↦ (hdiff s hs.1).mono (fun _ hx ↦ hs.1.trans hx)) r ⟨hr, le_rfl⟩
  have hL₀ : L r₀ = 0 := by simp [L, hr₀pos.ne']
  have hW₀ : W r₀ = r₀ ^ (a * γ) * g₀ ^ (-γ) := by
    dsimp only [W, u]
    rw [Real.mul_rpow (Real.rpow_nonneg hr₀pos.le _) (hgpos r₀ le_rfl).le,
      ← Real.rpow_mul hr₀pos.le, show -a * -γ = a * γ by ring, hinit]
  have hformula : W r = r₀ ^ (a * γ) * g₀ ^ (-γ) + L r := by
    rw [hL₀, sub_zero, hW₀] at hconst
    exact sub_eq_iff_eq_add.mp hconst
  have hinvert : (W r) ^ (-1 / γ) = u r := by
    dsimp only [W]
    rw [← Real.rpow_mul (hupos r hr).le, show -γ * (-1 / γ) = 1 by field_simp, Real.rpow_one]
  change g r = r ^ a * (r₀ ^ (a * γ) * g₀ ^ (-γ) + L r) ^ (-1 / γ)
  rw [← hformula, hinvert]
  dsimp only [u]
  rw [← mul_assoc, ← Real.rpow_add (hr₀pos.trans_le hr), add_neg_cancel, Real.rpow_zero, one_mul]

end PercLib.Analysis
