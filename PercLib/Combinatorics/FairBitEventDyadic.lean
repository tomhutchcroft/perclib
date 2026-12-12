/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in file LICENSE.
Authors: PercLib contributors
-/
/-
New finite fair-bit counting results using Mathlib's finite uniform measure and elementary
divisibility. No DFS or percolation formalization is needed.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.UniformOn
public import Mathlib.Tactic.NormNum

/-! # Finite fair-bit event probabilities

The uniform law on Boolean assignments to a finite index type assigns probability
`|E| / 2^N` to every event `E`. Such a probability cannot equal `1/3`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PercLib

/-- A finite event in the fair-bit sample space is measured by its cardinality divided by
the number of Boolean assignments. The type of indices is allowed to be empty. -/
theorem fairBitEvent_uniformOn_univ {I : Type*} [Fintype I] [DecidableEq I]
    (E : Finset (I → Bool)) :
    ProbabilityTheory.uniformOn Set.univ (E : Set (I → Bool)) =
      (E.card : ℝ≥0∞) / 2 ^ Fintype.card I := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset]
  simp only [Fintype.card_fun, Fintype.card_bool]
  norm_num

/-- The real-valued probability of a finite event on a fair-bit space is its
cardinality divided by the number of assignments. -/
theorem fairBitEvent_probability {I : Type*} [Fintype I] [DecidableEq I]
    (E : Finset (I → Bool)) :
    (ProbabilityTheory.uniformOn Set.univ (E : Set (I → Bool))).toReal =
      (E.card : ℝ) / 2 ^ Fintype.card I := by
  rw [fairBitEvent_uniformOn_univ, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- The probability of a finite event on a fair-bit space is never one third. -/
theorem fairBitEvent_uniformOn_univ_ne_one_third {I : Type*} [Fintype I]
    [DecidableEq I] (E : Finset (I → Bool)) :
    ProbabilityTheory.uniformOn Set.univ (E : Set (I → Bool)) ≠ (1 : ℝ≥0∞) / 3 := by
  rw [fairBitEvent_uniformOn_univ]
  intro h
  have hreal : ((E.card : ℝ≥0∞) / 2 ^ Fintype.card I).toReal =
      ((1 : ℝ≥0∞) / 3).toReal := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_one] at hreal
  have hcross : (E.card : ℝ) * 3 = 1 * 2 ^ Fintype.card I :=
    (div_eq_div_iff (by positivity) (by norm_num)).mp hreal
  rw [one_mul, mul_comm (E.card : ℝ) 3] at hcross
  have hnat : 3 * E.card = 2 ^ Fintype.card I := by exact_mod_cast hcross
  have hdiv : 3 ∣ 2 ^ Fintype.card I := ⟨E.card, by omega⟩
  have hdiv2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdiv
  norm_num at hdiv2

end PercLib
