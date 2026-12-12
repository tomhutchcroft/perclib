/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.RiccatiComparison

/-! # Exact Riccati profile beyond a vanishing error

If the perturbation vanishes beyond a cutoff, the exact tail formula recovers
the unperturbed power profile on the entire closed tail.

## Main results

* `riccati_tail_integral_eq_zero_of_eventually_zero` eliminates the weighted remainder.
* `riccati_eq_rpow_of_eventually_zero_error` gives the exact solution beyond the cutoff.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace PercLib.Analysis

/-- The weighted tail integral is zero whenever the error vanishes on that tail. -/
theorem riccati_tail_integral_eq_zero_of_eventually_zero {h : ℝ → ℝ} {α R r : ℝ}
    (hzero : ∀ s, R ≤ s → h s = 0) (hr : R ≤ r) :
    (∫ s in Ioi r, h s * s ^ (-α - 1)) = 0 := by
  calc
    _ = ∫ _s in Ioi r, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [hzero s (hr.trans (mem_Ioi.mp hs).le), zero_mul]
    _ = 0 := integral_zero ℝ ℝ

/-- Beyond the cutoff of a vanishing error, a divergent positive Riccati solution
equals the power profile. The solution data are the hypotheses of the exact
denominator identity, and the two cutoff hypotheses specify where the error vanishes. -/
theorem riccati_eq_rpow_of_eventually_zero_error {f f' h : ℝ → ℝ}
    {A α r₀ C R : ℝ} (hA : 0 < A) (hα : 0 < α) (hr₀ : 0 < r₀)
    (hderiv : ∀ t, r₀ ≤ t → HasDerivWithinAt f (f' t) (Ici r₀) t)
    (hpos : ∀ t, r₀ ≤ t → 0 < f t) (hinf : Tendsto f atTop atTop)
    (hode : ∀ t, r₀ ≤ t → f' t = A * (1 - h t) * t ^ (-α - 1) * (f t) ^ 2)
    (hmeas : Measurable ((Ici r₀).domRestrict h)) (hC : ∀ t, r₀ ≤ t → |h t| ≤ C)
    (hR : r₀ ≤ R) (hzero : ∀ s, R ≤ s → h s = 0) :
    ∀ r, R ≤ r → f r = (α / A) * r ^ α := by
  intro r hr
  have heq := (one_sub_mul_integral_Ioi_pos_and_eq_div_of_hasDerivWithinAt
    hA hα hr₀ hderiv hpos hinf hode hmeas hC r (hR.trans hr)).2
  simpa only [riccati_tail_integral_eq_zero_of_eventually_zero hzero hr,
    mul_zero, sub_zero, div_one] using heq

end PercLib.Analysis
