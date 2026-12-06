/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Bornology.Constructions

/-!
# Products of bounded sets with null frontier

A product of bounded Jordan measurable sets is bounded and has Lebesgue-null frontier.
-/

open MeasureTheory Set

namespace PercLib.Analysis

public section

/-- The product of two bounded sets with Lebesgue-null frontiers is bounded,
has null frontier, and is null measurable for product Lebesgue measure. -/
theorem jordan_measurable_prod {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA_bounded : Bornology.IsBounded A) (hB_bounded : Bornology.IsBounded B)
    (hA : volume (frontier A) = 0) (hB : volume (frontier B) = 0) :
    Bornology.IsBounded (A ×ˢ B) ∧ volume (frontier (A ×ˢ B)) = 0 ∧
      NullMeasurableSet (A ×ˢ B) volume := by
  have hfrontier : volume (frontier (A ×ˢ B)) = 0 := by
    change (volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin m → ℝ))
      (frontier (A ×ˢ B)) = 0
    simp [frontier_prod_eq, measure_union_null_iff, Measure.prod_prod, hA, hB]
  exact ⟨hA_bounded.prod hB_bounded, hfrontier, nullMeasurableSet_of_null_frontier hfrontier⟩

end

end PercLib.Analysis
