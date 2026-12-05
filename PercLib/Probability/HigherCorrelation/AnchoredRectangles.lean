/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New for this project against pinned mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679;
no upstream code is copied. Mathematical reference: Lieb and Sahi, J. Math. Phys. 63
(2022), Section 2, and the OC4P rectangle argument in the PercLib Wiki.
-/
module

public import PercLib.Probability.HigherCorrelation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Mixed moments of anchored rectangle indicators
-/

@[expose] public section

open MeasureTheory Finset Set

namespace PercLib

variable {ι κ : Type*} [Fintype κ]

/-- The lower-anchored rectangle with coordinate cutoffs `r`. -/
def lowerAnchoredRectangle (r : κ → unitInterval) : Set (κ → unitInterval) :=
  Set.pi Set.univ fun j ↦ Iic (r j)

/-- A nonempty product of lower-rectangle indicators has integral equal to the
product of the minimum cutoffs in each coordinate. -/
theorem integral_prod_lowerAnchoredRectangle_indicator
    (r : ι → κ → unitInterval) {s : Finset ι} (hs : s.Nonempty) :
    ∫ x, ∏ i ∈ s, (lowerAnchoredRectangle (r i)).indicator (fun _ ↦ (1 : ℝ)) x =
      ∏ j, (↑((s.image fun i ↦ r i j).min' (hs.image fun i ↦ r i j)) : ℝ) := by
  classical
  let a (j : κ) := (s.image fun i ↦ r i j).min' (hs.image fun i ↦ r i j)
  change (∫ x, ∏ i ∈ s, (lowerAnchoredRectangle (r i)).indicator (fun _ ↦ (1 : ℝ)) x) =
    ∏ j, (a j : ℝ)
  have hmem (x : κ → unitInterval) :
      x ∈ lowerAnchoredRectangle a ↔ ∀ i ∈ s, x ∈ lowerAnchoredRectangle (r i) := by
    simp only [lowerAnchoredRectangle, mem_pi, mem_univ, true_implies, Set.mem_Iic]
    constructor
    · intro hx i hi j
      exact (hx j).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi))
    · intro hx j
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image fun i ↦ r i j))
      exact (hx i hi j).trans_eq hia
  have hprod (x : κ → unitInterval) :
      (∏ i ∈ s, (lowerAnchoredRectangle (r i)).indicator (fun _ ↦ (1 : ℝ)) x) =
        (lowerAnchoredRectangle a).indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ lowerAnchoredRectangle a
    · rw [indicator_of_mem hx]
      exact Finset.prod_eq_one fun i hi ↦ indicator_of_mem ((hmem x).mp hx i hi) _
    · obtain ⟨i, hi, hxi⟩ := by simpa only [hmem, not_forall] using hx
      rw [indicator_of_notMem hx]
      exact Finset.prod_eq_zero hi (indicator_of_notMem hxi _)
  simp_rw [hprod]
  change (∫ x, (lowerAnchoredRectangle a).indicator (1 : (κ → unitInterval) → ℝ) x) = _
  rw [integral_indicator_one]
  · rw [Measure.real, lowerAnchoredRectangle, volume_pi_pi]
    simp [unitInterval.volume_Iic, ENNReal.toReal_prod, unitInterval.nonneg]
  · exact MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Iic

end PercLib
