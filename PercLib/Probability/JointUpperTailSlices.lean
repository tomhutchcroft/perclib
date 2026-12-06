/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Adapted from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/RandomMeasure/VagueJoint.lean
at 642cfe616ff9cac7357068d0bb3f4043ef4a7be6.
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Joint upper-tail slices

A finite measure on a measurable space times the real line is determined by the first-coordinate
pushforwards of its restrictions to closed upper tails in the second coordinate.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {M : Type*} [MeasurableSpace M]

/-- The first-coordinate pushforward of an upper-tail restriction evaluates on a measurable set
as the original measure of the corresponding rectangle. -/
theorem map_restrict_prod_Ici_fst_apply (Q : Measure (M × ℝ)) (x : ℝ)
    {A : Set M} (hA : MeasurableSet A) :
    ((Q.restrict (univ ×ˢ Ici x)).map Prod.fst) A = Q (A ×ˢ Ici x) := by
  rw [map_apply measurable_fst hA, restrict_apply (measurable_fst hA)]
  congr 1
  ext ⟨a, y⟩
  simp

/-- A finite measure on a product with the real line is determined by its closed upper-tail
slices. -/
theorem ext_of_forall_map_restrict_prod_Ici_fst_eq (Q R : Measure (M × ℝ)) [IsFiniteMeasure Q]
    (h : ∀ x : ℝ, (Q.restrict (univ ×ˢ Ici x)).map Prod.fst =
      (R.restrict (univ ×ˢ Ici x)).map Prod.fst) : Q = R := by
  have rect (A : Set M) (hA : MeasurableSet A) (B : Set ℝ) (hB : MeasurableSet B) :
      Q (A ×ˢ B) = R (A ×ˢ B) := by
    have eval (μ : Measure (M × ℝ)) {S : Set ℝ} (hS : MeasurableSet S) :
        ((μ.restrict (A ×ˢ univ)).map Prod.snd) S = μ (A ×ˢ S) := by
      rw [map_apply measurable_snd hS, restrict_apply (measurable_snd hS)]
      congr 1
      ext ⟨a, y⟩
      simp [and_comm]
    have hsnd : (Q.restrict (A ×ˢ univ)).map Prod.snd =
        (R.restrict (A ×ˢ univ)).map Prod.snd := by
      apply ext_of_Ici
      intro x
      rw [eval Q measurableSet_Ici, eval R measurableSet_Ici,
        ← map_restrict_prod_Ici_fst_apply Q x hA, ← map_restrict_prod_Ici_fst_apply R x hA,
        h x]
    rw [← eval Q hB, hsnd, eval R hB]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact rect A hA B hB
  · simpa only [univ_prod_univ] using rect univ MeasurableSet.univ univ MeasurableSet.univ

end MeasureTheory.Measure
