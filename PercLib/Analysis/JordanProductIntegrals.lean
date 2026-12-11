/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Iterated integrals on bounded product sets

A continuous function on the product of two real coordinate spaces is
integrable on any bounded rectangle, where Fubini gives the iterated integral.
-/

open MeasureTheory Set

namespace PercLib.Analysis

public section

/-- On a bounded product of real coordinate sets, the integral of a
continuous weight equals its iterated integral over the two factors. -/
theorem setIntegral_jordan_product {m n : ℕ}
    {A : Set (Fin m → ℝ)} {B : Set (Fin n → ℝ)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    {f : (Fin m → ℝ) × (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    (∫ z in A ×ˢ B, f z) = ∫ x in A, ∫ y in B, f (x, y) := by
  have hcompact := hA.isCompact_closure.prod hB.isCompact_closure
  have hint : IntegrableOn f (A ×ˢ B) volume :=
    (hf.continuousOn.integrableOn_compact hcompact).mono_set
      (Set.prod_mono subset_closure subset_closure)
  exact setIntegral_prod f hint

end

end PercLib.Analysis
