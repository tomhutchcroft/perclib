/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in file LICENSE.
Authors: PercLib contributors
-/
/-
New finite restriction-counting results by identifying extensions with functions on the complement.
No DFS or percolation formalization is needed.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Field.Rat

/-! # Finite fair-bit coordinate restrictions

Fixing Boolean values on a subset leaves one independent choice on each complementary
coordinate. This gives both the exact fibre size and the corresponding fair-bit fraction.
-/

@[expose] public section

namespace PercLib

/-- Assignments on a finite index type that agree with a prescribed assignment on S
are in bijection with assignments on the complement of S. -/
def fairBitRestrictionEquivComplement {I : Type*} [Fintype I] (S : Finset I)
    (a : I → Bool) :
    {b : I → Bool // ∀ i ∈ S, b i = a i} ≃ (↑(Sᶜ) → Bool) where
  toFun b i := b.1 i
  invFun c := ⟨fun i => if h : i ∈ S then a i else c.1 ⟨i, by simpa using h⟩,
    fun i hi => by simp [hi]⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [hi, b.2 i hi]
    · simp [hi]
  right_inv c := by
    funext i
    simp [i.2]

/-- The fibre of the restriction map over any Boolean assignment on S has
2^(|I| - |S|) elements, including when S is empty or all of I. -/
theorem fairBitRestriction_fiber_card {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (a : I → Bool) :
    Fintype.card {b : I → Bool // ∀ i ∈ S, b i = a i} =
      2 ^ (Fintype.card I - S.card) := by
  rw [Fintype.card_congr (fairBitRestrictionEquivComplement S a)]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [Finset.card_compl]

/-- The fraction of fair-bit assignments agreeing with prescribed values on S
is 1 / 2^|S|. -/
theorem fairBitRestriction_fraction {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (a : I → Bool) :
    (Fintype.card {b : I → Bool // ∀ i ∈ S, b i = a i} : ℚ) /
      Fintype.card (I → Bool) = 1 / 2 ^ S.card := by
  rw [fairBitRestriction_fiber_card, Fintype.card_fun, Fintype.card_bool]
  have hN : S.card ≤ Fintype.card I := Finset.card_le_univ S
  have hexp : Fintype.card I - S.card + S.card = Fintype.card I :=
    Nat.sub_add_cancel hN
  push_cast
  rw [← pow_add, hexp]
  field_simp

end PercLib
