/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Root-mark contribution to a double connection

An independent root mark and connection to another mark determine the mass
of the double-connection event on the root-mark event. The remaining mass
is the contribution from the complement of the root-mark event.

## Main results

* `rootMark_inter_measureReal` gives the marked-root contribution.
* `rootMark_doubleConnection_measureReal` gives the full split using
  the conditional probability on the complement.
* `rootMark_inter_measureReal_eq_zero` gives the zero contribution case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PercLib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A B D : Set Ω}

/-- Independent events have union mass `μ.real A + (1 - μ.real A) * μ.real B`. -/
theorem measureReal_union_eq_add_one_sub_mul_of_indepSet
    (hB : MeasurableSet B) (hind : IndepSet A B μ) :
    μ.real (A ∪ B) = μ.real A + (1 - μ.real A) * μ.real B := by
  have hinter : μ.real (A ∩ B) = μ.real A * μ.real B := by
    simp only [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]
  have hunion := measureReal_union_add_inter (μ := μ) (s := A) hB
  rw [hinter] at hunion
  nlinarith

/-- On the root-mark event, double connection has the same mass as the
intersection of the root mark and connection to another mark. -/
theorem rootMark_inter_measureReal (hB : MeasurableSet B) (hind : IndepSet A B μ)
    (hD : D ∩ A = B ∩ A) (hγ : μ.real A < 1) :
    μ.real (D ∩ A) = μ.real A * (μ.real (A ∪ B) - μ.real A) / (1 - μ.real A) := by
  have hinter : μ.real (A ∩ B) = μ.real A * μ.real B := by
    simp only [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul]
  rw [hD, inter_comm B A, hinter, measureReal_union_eq_add_one_sub_mul_of_indepSet hB hind]
  apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hγ))).2
  ring

/-- The double-connection mass splits into the marked-root contribution and
the probability of an unmarked root times its conditional double-connection mass. -/
theorem rootMark_doubleConnection_measureReal (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hind : IndepSet A B μ) (hD : D ∩ A = B ∩ A) (hγ : μ.real A < 1) :
    μ.real D = μ.real A * (μ.real (A ∪ B) - μ.real A) / (1 - μ.real A) +
      (1 - μ.real A) * (μ.real (D ∩ Aᶜ) / μ.real Aᶜ) := by
  have hcomp : μ.real Aᶜ = 1 - μ.real A := by
    rw [measureReal_compl hA, probReal_univ]
  have hne : μ.real Aᶜ ≠ 0 := by
    rw [hcomp]
    exact sub_ne_zero.mpr (ne_of_gt hγ)
  have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := D) hA
  rw [sdiff_eq, rootMark_inter_measureReal hB hind hD hγ] at hsplit
  have hconditional :
      (1 - μ.real A) * (μ.real (D ∩ Aᶜ) / μ.real Aᶜ) = μ.real (D ∩ Aᶜ) := by
    rw [← hcomp, mul_div_cancel₀ _ hne]
  rw [hconditional]
  exact hsplit.symm

/-- The marked-root contribution vanishes if the union mass equals the
root-mark mass. -/
theorem rootMark_inter_measureReal_eq_zero (hB : MeasurableSet B) (hind : IndepSet A B μ)
    (hD : D ∩ A = B ∩ A) (hγ : μ.real A < 1) (hM : μ.real (A ∪ B) = μ.real A) :
    μ.real (D ∩ A) = 0 := by
  rw [rootMark_inter_measureReal hB hind hD hγ, hM, sub_self, mul_zero, zero_div]

end PercLib.Probability
