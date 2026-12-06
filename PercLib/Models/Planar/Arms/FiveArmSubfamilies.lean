/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-05. No upstream proof is copied.
-/
module

public import PercLib.Models.Planar.Arms.Defs

/-!
# Sub-families of arms

Forgetting some arms of a family of arms leaves a family of arms: for a strictly increasing
`ι : Fin k → Fin j`, the arms `γ (ι 0), …, γ (ι (k - 1))` of a disjoint family `γ` of arms with
colours `σ` are disjoint, are arms of the colours `σ ∘ ι`, keep their inner and landing
positions, and land in counterclockwise order, since `ι` keeps the order of every triple of
indices. So `A_σ(r, R) ⊆ A_{σ ∘ ι}(r, R)`.

Dropping one arm relates the arm events with five arms to the alternating ones with four and six
arms: six alternating arms give five arms, open, dual, open, open, dual (drop the arm of index
`3`), and five such arms give four alternating arms (drop the arm of index `2`). The same holds
with all colours exchanged.

## Main results

* `ArmsDisjoint.comp_of_injective`: an injectively reindexed sub-family of a disjoint family of
  arms is disjoint.
* `multiArmEventTo_subset_comp`, `multiArmEvent_subset_comp`: a sub-family of a family of arms is
  a family of arms.
* `multiArmEvent_six_subset_multiArmEvent_five`: six alternating arms give five arms.
* `multiArmEvent_five_subset_multiArmEvent_four`: five arms give four alternating arms.
* `multiArmEvent_comp_not_six_subset_multiArmEvent_comp_not_five`,
  `multiArmEvent_comp_not_five_subset_multiArmEvent_comp_not_four`: the same with the colours
  exchanged.
-/

@[expose] public section

open PercLib.Models.Site

namespace PercLib.Models.Planar

/-- **Disjointness of a sub-family.** Reindexing a disjoint family of arms by an injective map
keeps it disjoint. -/
theorem ArmsDisjoint.comp_of_injective {j k : ℕ} {σ : Fin j → Bool} {a b : Fin j → LatticeSite 2}
    {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)} (h : ArmsDisjoint σ γ) {ι : Fin k → Fin j}
    (hι : Function.Injective ι) : ArmsDisjoint (σ ∘ ι) fun i => γ (ι i) :=
  ⟨fun i l hil => h.1 (ι i) (ι l) (hι.ne hil), fun i l hil => h.2 (ι i) (ι l) (hι.ne hil)⟩

section Subfamilies

variable {j k : ℕ} {σ : Fin j → Bool} {ι : Fin k → Fin j} {z : LatticeSite 2} {r : ℕ}

/-- **Arms of a sub-family.** For a strictly increasing `ι : Fin k → Fin j`, a family of arms with
colours `σ` gives the family with colours `σ ∘ ι`: keep the arms of indices in the range of `ι`,
with their windows. -/
theorem multiArmEventTo_subset_comp (hι : StrictMono ι) {lo hi : LatticeSite 2}
    {J I : Fin j → Set ℤ} :
    multiArmEventTo σ z r lo hi J I ⊆ multiArmEventTo (σ ∘ ι) z r lo hi (J ∘ ι) (I ∘ ι) := by
  rintro ω ⟨a, b, γ, hγ, hd, hw, ho⟩
  exact ⟨fun i => a (ι i), fun i => b (ι i), fun i => γ (ι i), fun i => hγ (ι i),
    hd.comp_of_injective hι.injective, fun i => hw (ι i),
    fun i₁ i₂ i₃ h₁₂ h₂₃ => ho (ι i₁) (ι i₂) (ι i₃) (hι h₁₂) (hι h₂₃)⟩

/-- **Arms of a sub-family.** For a strictly increasing `ι : Fin k → Fin j`,
`A_σ(r, R) ⊆ A_{σ ∘ ι}(r, R)`. -/
theorem multiArmEvent_subset_comp (hι : StrictMono ι) {R : ℕ} :
    multiArmEvent σ z r R ⊆ multiArmEvent (σ ∘ ι) z r R :=
  multiArmEventTo_subset_comp hι

end Subfamilies

/-! ### Five arms between four and six alternating arms -/

/-- **Six alternating arms give five arms**: forget the arm of index `3`. -/
theorem multiArmEvent_six_subset_multiArmEvent_five (z : LatticeSite 2) (r R : ℕ) :
    multiArmEvent ![true, false, true, false, true, false] z r R ⊆
      multiArmEvent ![true, false, true, true, false] z r R := by
  rw [show ![true, false, true, true, false] =
      ![true, false, true, false, true, false] ∘ Fin.succAbove 3 by decide]
  exact multiArmEvent_subset_comp (Fin.strictMono_succAbove 3)

/-- **Five arms give four alternating arms**: forget the arm of index `2`. -/
theorem multiArmEvent_five_subset_multiArmEvent_four (z : LatticeSite 2) (r R : ℕ) :
    multiArmEvent ![true, false, true, true, false] z r R ⊆
      multiArmEvent ![true, false, true, false] z r R := by
  rw [show ![true, false, true, false] = ![true, false, true, true, false] ∘ Fin.succAbove 2 by
    decide]
  exact multiArmEvent_subset_comp (Fin.strictMono_succAbove 2)

/-- **Six alternating arms give five arms**, with the colours exchanged. -/
theorem multiArmEvent_comp_not_six_subset_multiArmEvent_comp_not_five (z : LatticeSite 2)
    (r R : ℕ) :
    multiArmEvent (not ∘ ![true, false, true, false, true, false]) z r R ⊆
      multiArmEvent (not ∘ ![true, false, true, true, false]) z r R := by
  rw [show ![true, false, true, true, false] =
      ![true, false, true, false, true, false] ∘ Fin.succAbove 3 by decide]
  exact multiArmEvent_subset_comp (Fin.strictMono_succAbove 3)

/-- **Five arms give four alternating arms**, with the colours exchanged. -/
theorem multiArmEvent_comp_not_five_subset_multiArmEvent_comp_not_four (z : LatticeSite 2)
    (r R : ℕ) :
    multiArmEvent (not ∘ ![true, false, true, true, false]) z r R ⊆
      multiArmEvent (not ∘ ![true, false, true, false]) z r R := by
  rw [show ![true, false, true, false] = ![true, false, true, true, false] ∘ Fin.succAbove 2 by
    decide]
  exact multiArmEvent_subset_comp (Fin.strictMono_succAbove 2)

end PercLib.Models.Planar
