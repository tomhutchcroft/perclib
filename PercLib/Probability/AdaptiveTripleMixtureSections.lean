/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Sections of two fair-bit triple mixtures

The one-coordinate laws in the adaptive three-event comparison are mixtures
of uniform laws on triples with specified coordinate equalities.

## Main results

* `adaptiveTripleMixture_section_tables` computes both section probabilities
  for each subset of bit indices and compares them.
-/

@[expose] public section

open scoped BigOperators

namespace PercLib.Probability

/-- The probability that all bits in `S` are one depends only on the size of
`S`. The mixture of a shared bit and independent bits dominates the uniform
mixture over choices of a shared pair on these sections. -/
theorem adaptiveTripleMixture_section_tables (S : Finset (Fin 3)) :
    let sharedMass : Bool × Bool × Bool → ℚ := fun w =>
      (2 / 3) * (if w.1 = w.2.1 ∧ w.1 = w.2.2 then 1 / 2 else 0) + (1 / 3) * (1 / 8)
    let pairMass : Bool × Bool × Bool → ℚ := fun w =>
      (1 / 3) * ((if w.1 = w.2.1 then 1 / 4 else 0) +
        (if w.1 = w.2.2 then 1 / 4 else 0) + (if w.2.1 = w.2.2 then 1 / 4 else 0))
    let sectionMass : (Bool × Bool × Bool → ℚ) → ℚ := fun μ =>
      ∑ w, if ∀ i ∈ S, ![w.1, w.2.1, w.2.2] i = true then μ w else 0
    sectionMass sharedMass = (match S.card with
      | 0 => 1 | 1 => 1 / 2 | 2 => 5 / 12 | 3 => 3 / 8 | _ => 0) ∧
    sectionMass pairMass = (match S.card with
      | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 3 | 3 => 1 / 4 | _ => 0) ∧
    sectionMass pairMass ≤ sectionMass sharedMass := by
  intro sharedMass pairMass sectionMass
  have hsection (w : Bool × Bool × Bool) :
      (∀ i ∈ S, ![w.1, w.2.1, w.2.2] i = true) ↔
        (0 ∈ S → w.1 = true) ∧ (1 ∈ S → w.2.1 = true) ∧
          (2 ∈ S → w.2.2 = true) := by
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h₀, h₁, h₂⟩ i hi
      fin_cases i
      · exact h₀ hi
      · exact h₁ hi
      · exact h₂ hi
  have hcard : S.card =
      (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0) +
        (if 2 ∈ S then 1 else 0) := by
    rw [Finset.card_eq_sum_ite (Finset.subset_univ S), Fin.sum_univ_three]
  simp only [sectionMass, hsection, Fintype.sum_prod_type, Fintype.sum_bool, hcard]
  by_cases h₀ : 0 ∈ S <;> by_cases h₁ : 1 ∈ S <;> by_cases h₂ : 2 ∈ S <;>
    norm_num [sharedMass, pairMass, h₀, h₁, h₂]

end PercLib.Probability
