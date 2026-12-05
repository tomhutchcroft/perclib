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

/-- The upper-anchored rectangle with coordinate cutoffs `r`. -/
def upperAnchoredRectangle (r : κ → unitInterval) : Set (κ → unitInterval) :=
  Set.pi Set.univ fun j ↦ Ici (r j)

/-- Simultaneous reflection preserves the correlation and exchanges upper rectangles
with lower rectangles with reflected cutoffs. -/
theorem higherCorrelation_upperAnchoredRectangle_eq_lower [DecidableEq ι]
    (r : ι → κ → unitInterval) (s : Finset ι) :
    higherCorrelation volume s (fun i ↦ (upperAnchoredRectangle (r i)).indicator (fun _ ↦ 1)) =
      higherCorrelation volume s (fun i ↦
        (lowerAnchoredRectangle (fun j ↦ unitInterval.symm (r i j))).indicator (fun _ ↦ 1)) := by
  let e : (κ → unitInterval) ≃ᵐ (κ → unitInterval) :=
    MeasurableEquiv.piCongrRight fun _ ↦ unitInterval.symmMeasurableEquiv
  have he : MeasurePreserving e volume volume :=
    measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) fun _ ↦
      unitInterval.measurePreserving_symm
  have hmem (i : ι) (x : κ → unitInterval) :
      x ∈ upperAnchoredRectangle (r i) ↔
        e x ∈ lowerAnchoredRectangle (fun j ↦ unitInterval.symm (r i j)) := by
    simp only [upperAnchoredRectangle, lowerAnchoredRectangle, mem_pi, mem_univ,
      true_implies, Set.mem_Ici, Set.mem_Iic]
    change (∀ j, r i j ≤ x j) ↔ ∀ j, unitInterval.symm (x j) ≤ unitInterval.symm (r i j)
    simp only [unitInterval.symm_le_symm]
  simp only [higherCorrelation_def]
  refine Finset.sum_congr rfl fun P _ ↦ congrArg _ ?_
  refine Finset.prod_congr rfl fun B _ ↦ congrArg _ ?_
  rw [← he.integral_comp' (fun x ↦ ∏ i ∈ B,
    (lowerAnchoredRectangle (fun j ↦ unitInterval.symm (r i j))).indicator (fun _ ↦ (1 : ℝ)) x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ upperAnchoredRectangle (r i)
  · rw [indicator_of_mem hx, indicator_of_mem ((hmem i x).mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem ((hmem i x).not.mp hx)]

private theorem parts_avoid_eq_erase [DecidableEq ι] {s B : Finset ι}
    (P : Finpartition s) (hB : B ∈ P.parts) :
    (P.avoid B).parts = P.parts.erase B := by
  ext C
  rw [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨D, hD, hDB, rfl⟩
    have hne : D ≠ B := fun h ↦ hDB h.le
    have heq : D \ B = D := Finset.sdiff_eq_self_iff_disjoint.mpr (P.disjoint hD hB hne)
    rw [heq]
    exact ⟨hne, hD⟩
  · rintro ⟨hne, hC⟩
    have hd := P.disjoint hC hB hne
    exact ⟨C, hC, fun h ↦ P.ne_empty hC (hd.eq_bot_of_le h),
      Finset.sdiff_eq_self_iff_disjoint.mpr hd⟩

private def partitionWithBlockEquiv [DecidableEq ι] {s B : Finset ι}
    (hBs : B ⊆ s) (hB : B.Nonempty) :
    {P : Finpartition s // B ∈ P.parts} ≃ Finpartition (s \ B) where
  toFun P := P.1.avoid B
  invFun Q := ⟨Q.extend hB.ne_empty disjoint_sdiff_self_left
    (Finset.sdiff_union_of_subset hBs), Finset.mem_insert_self B Q.parts⟩
  left_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    rw [Finpartition.extend_parts, parts_avoid_eq_erase P.1 P.2,
      Finset.insert_erase P.2]
  right_inv Q := by
    apply Finpartition.ext
    rw [parts_avoid_eq_erase _ (Finset.mem_insert_self B Q.parts),
      Finpartition.extend_parts, Finset.erase_insert]
    intro h
    exact hB.ne_empty ((disjoint_sdiff_self_right : Disjoint B (s \ B)).eq_bot_of_le (Q.le h))

private theorem sum_partitions_with_block [DecidableEq ι] {s B : Finset ι}
    (hBs : B ⊆ s) (hB : B.Nonempty) (f : Finpartition (s \ B) → ℝ) :
    ∑ P : {P : Finpartition s // B ∈ P.parts}, f (P.1.avoid B) =
      ∑ Q : Finpartition (s \ B), f Q :=
  Fintype.sum_equiv (partitionWithBlockEquiv hBs hB) _ _ (fun _ ↦ rfl)

private theorem sum_proper_block_contributions [DecidableEq ι] {s B : Finset ι}
    (hBs : B ⊆ s) (hB : B.Nonempty) (hproper : B ≠ s) (w : Finset ι → ℝ) :
    (∑ P : {P : Finpartition s // B ∈ P.parts},
      (-1 : ℝ) ^ (P.1.parts.card - 1) * ∏ D ∈ P.1.parts, w D) =
      -w B * ∑ Q : Finpartition (s \ B),
        (-1 : ℝ) ^ (Q.parts.card - 1) * ∏ D ∈ Q.parts, w D := by
  classical
  rw [Finset.mul_sum, ← sum_partitions_with_block hBs hB]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hcard : 0 < (P.1.avoid B).parts.card := by
    apply Finset.card_pos.mpr
    apply Finpartition.parts_nonempty
    exact fun h ↦ hproper (Finset.Subset.antisymm hBs (sdiff_eq_empty_iff_subset.mp h))
  have hp : (P.1.avoid B).parts = P.1.parts.erase B := parts_avoid_eq_erase P.1 P.2
  have hc : P.1.parts.card = (P.1.avoid B).parts.card + 1 := by
    rw [hp, Finset.card_erase_add_one P.2]
  have hpow : (-1 : ℝ) ^ ((P.1.avoid B).parts.card + 1 - 1) =
      -((-1 : ℝ) ^ ((P.1.avoid B).parts.card - 1)) := by
    rw [Nat.add_sub_cancel]
    calc
      (-1 : ℝ) ^ (P.1.avoid B).parts.card =
          (-1 : ℝ) ^ ((P.1.avoid B).parts.card - 1 + 1) :=
        congrArg (fun n : ℕ ↦ (-1 : ℝ) ^ n) (Nat.sub_add_cancel hcard).symm
      _ = _ := by rw [pow_succ]; ring
  have hprod : (∏ D ∈ P.1.parts, w D) =
      w B * ∏ D ∈ (P.1.avoid B).parts, w D := by
    rw [hp, Finset.mul_prod_erase _ _ P.2]
  rw [hc, hpow, hprod]
  ring

end PercLib
