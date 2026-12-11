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

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push

/-! # Finite fair-bit coordinate restrictions

Fixing Boolean values on a subset leaves one independent choice on each complementary
coordinate. This gives both the exact fibre size and the corresponding fair-bit fraction.
-/

@[expose] public section

namespace PercLib

/-- The fibre of the restriction map over any Boolean assignment on S has
2^(|I| - |S|) elements, including when S is empty or all of I. -/
theorem fairBitRestriction_fiber_card {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (a : I → Bool) :
    Fintype.card {b : I → Bool // ∀ i ∈ S, b i = a i} =
      2 ^ (Fintype.card I - S.card) := by
  let e : {b : I → Bool // ∀ i ∈ S, b i = a i} ≃ (↑(Sᶜ) → Bool) :=
    { toFun := fun b i => b.1 i
      invFun := fun c => ⟨fun i => if h : i ∈ S then a i else c ⟨i, by simpa using h⟩,
        fun i hi => by simp [hi]⟩
      left_inv := by
        intro b
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp [hi, b.2 i hi]
        · simp [hi]
      right_inv := by
        intro c
        funext i
        have hi : (i : I) ∉ S := Finset.mem_compl.mp i.2
        simp [hi] }
  rw [Fintype.card_congr e]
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
  field_simp
  rw [← pow_add, hexp]

end PercLib
