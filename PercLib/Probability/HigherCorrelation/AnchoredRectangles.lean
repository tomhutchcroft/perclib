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
# Higher correlations of anchored rectangle indicators

Every mixed moment is the product of the coordinatewise minimum cutoffs.
In the dimension step, fix an index with the least cutoff in the first coordinate.
Raise the other cutoffs to one, one at a time. The full block's moment stays
fixed, and grouping by the block of the changed index shows that every proper
block contributes a nonpositive change by induction on the size of its complement.
At the endpoint, precisely one block contributes the least cutoff in each
partition, reducing the remaining polynomial to one fewer dimension.

Reflection in every coordinate gives the upper-rectangle result.
-/

@[expose] public section

open MeasureTheory Finset Set

namespace PercLib

variable {ι κ : Type*} [Fintype κ]

/-- A product of lower-rectangle indicators has integral equal to the
product of the minimum cutoffs in each coordinate. -/
theorem integral_prod_lowerAnchoredRectangle_indicator
    (r : ι → κ → unitInterval) (s : Finset ι) :
    ∫ x, ∏ i ∈ s, (Set.Iic (r i)).indicator (fun _ ↦ (1 : ℝ)) x =
      ∏ j, (↑(s.inf fun i ↦ r i j) : ℝ) := by
  classical
  let a (j : κ) := s.inf fun i ↦ r i j
  change (∫ x, ∏ i ∈ s, (Set.Iic (r i)).indicator (fun _ ↦ (1 : ℝ)) x) =
    ∏ j, (a j : ℝ)
  have hmem (x : κ → unitInterval) :
      x ∈ Set.Iic a ↔ ∀ i ∈ s, x ∈ Set.Iic (r i) := by
    simp only [Set.mem_Iic, Pi.le_def]
    constructor
    · intro hx i hi j
      exact (hx j).trans (Finset.inf_le hi)
    · intro hx j
      exact Finset.le_inf fun i hi ↦ hx i hi j
  have hprod (x : κ → unitInterval) :
      (∏ i ∈ s, (Set.Iic (r i)).indicator (fun _ ↦ (1 : ℝ)) x) =
        (Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ Set.Iic a
    · rw [indicator_of_mem hx]
      exact Finset.prod_eq_one fun i hi ↦ indicator_of_mem ((hmem x).mp hx i hi) _
    · obtain ⟨i, hi, hxi⟩ := by simpa only [hmem, not_forall] using hx
      rw [indicator_of_notMem hx]
      exact Finset.prod_eq_zero hi (indicator_of_notMem hxi _)
  simp_rw [hprod]
  change (∫ x, (Set.Iic a).indicator (1 : (κ → unitInterval) → ℝ) x) = _
  have hpi : Set.Iic a = Set.pi Set.univ (fun j ↦ Set.Iic (a j)) := by
    ext x
    simp only [Set.mem_Iic, Pi.le_def, mem_pi, mem_univ, true_implies]
  rw [hpi, integral_indicator_one]
  · rw [Measure.real, volume_pi_pi]
    simp [unitInterval.volume_Iic, ENNReal.toReal_prod, unitInterval.nonneg]
  · exact MeasurableSet.pi Set.countable_univ fun _ _ ↦ measurableSet_Iic

/-- Simultaneous reflection preserves the correlation and exchanges upper rectangles
with lower rectangles with reflected cutoffs. -/
theorem higherCorrelation_upperAnchoredRectangle_eq_lower [DecidableEq ι]
    (r : ι → κ → unitInterval) (s : Finset ι) :
    higherCorrelation volume s (fun i ↦ (Set.Ici (r i)).indicator (fun _ ↦ 1)) =
      higherCorrelation volume s (fun i ↦
        (Set.Iic (fun j ↦ unitInterval.symm (r i j))).indicator (fun _ ↦ 1)) := by
  let e : (κ → unitInterval) ≃ᵐ (κ → unitInterval) :=
    MeasurableEquiv.piCongrRight fun _ ↦ unitInterval.symmMeasurableEquiv
  have he : MeasurePreserving e volume volume :=
    measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume) fun _ ↦
      unitInterval.measurePreserving_symm
  have hmem (i : ι) (x : κ → unitInterval) :
      x ∈ Set.Ici (r i) ↔
        e x ∈ Set.Iic (fun j ↦ unitInterval.symm (r i j)) := by
    change (∀ j, r i j ≤ x j) ↔ ∀ j, unitInterval.symm (x j) ≤ unitInterval.symm (r i j)
    simp only [unitInterval.symm_le_symm]
  simp only [higherCorrelation_def]
  refine Finset.sum_congr rfl fun P _ ↦ congrArg _ ?_
  refine Finset.prod_congr rfl fun B _ ↦ congrArg _ ?_
  rw [← he.integral_comp' (fun x ↦ ∏ i ∈ B,
    (Set.Iic (fun j ↦ unitInterval.symm (r i j))).indicator (fun _ ↦ (1 : ℝ)) x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ Set.Ici (r i)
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

private theorem sum_partitions_with_block [DecidableEq ι] {s B : Finset ι}
    (hBs : B ⊆ s) (hB : B.Nonempty) (f : Finpartition (s \ B) → ℝ) :
    ∑ P : {P : Finpartition s // B ∈ P.parts}, f (P.1.avoid B) =
      ∑ Q : Finpartition (s \ B), f Q := by
  let equiv : {P : Finpartition s // B ∈ P.parts} ≃ Finpartition (s \ B) := {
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
  }
  exact Fintype.sum_equiv equiv _ _ (fun _ ↦ rfl)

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

/-- Increasing the weights of proper blocks containing `a` decreases the polynomial
when all their complementary polynomials are nonnegative. -/
private theorem partitionPolynomial_le_of_raise_blocks [DecidableEq ι]
    {s : Finset ι} {a : ι} (ha : a ∈ s) (w v : Finset ι → ℝ)
    (hunchanged : ∀ D ⊆ s, a ∉ D → v D = w D)
    (hraise : ∀ B ⊆ s, a ∈ B → w B ≤ v B) (hfull : v s = w s) :
    let poly (t : Finset ι) (weights : Finset ι → ℝ) :=
      ∑ P : Finpartition t, (-1 : ℝ) ^ (P.parts.card - 1) * ∏ D ∈ P.parts, weights D
    (∀ B ⊆ s, a ∈ B → B ≠ s → 0 ≤ poly (s \ B) w) →
      poly s v ≤ poly s w := by
  intro poly hpos
  classical
  apply sub_nonpos.mp
  dsimp only [poly]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_fiberwise_of_maps_to
    (t := s.powerset.filter fun B ↦ a ∈ B)
    (g := fun P : Finpartition s ↦ P.part a)
    (fun P _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (P.part_subset a), P.mem_part ha⟩)]
  apply Finset.sum_nonpos
  intro B hB
  obtain ⟨hBs, haB⟩ := Finset.mem_filter.mp hB
  have hsub (P : Finpartition s) : P ∈ univ.filter (fun P : Finpartition s ↦ P.part a = B) ↔
      B ∈ P.parts := by
    rw [mem_filter]
    exact ⟨fun h ↦ h.2 ▸ P.part_mem.mpr ha,
      fun h ↦ ⟨Finset.mem_univ P, P.part_eq_of_mem h haB⟩⟩
  rw [Finset.sum_subtype (F := inferInstance) _ hsub]
  let u := Function.update w B (v B - w B)
  have hterm (P : {P : Finpartition s // B ∈ P.parts}) :
      (-1 : ℝ) ^ (P.1.parts.card - 1) * (∏ D ∈ P.1.parts, v D) -
        (-1 : ℝ) ^ (P.1.parts.card - 1) * (∏ D ∈ P.1.parts, w D) =
      (-1 : ℝ) ^ (P.1.parts.card - 1) * ∏ D ∈ P.1.parts, u D := by
    have hother : ∀ D ∈ P.1.parts.erase B, v D = w D := by
      intro D hD
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hD
      exact hunchanged D (P.1.le hmem) fun had ↦
        (Finset.disjoint_left.mp (P.1.disjoint hmem P.2 hne)) had haB
    have hv : (∏ D ∈ P.1.parts, v D) = v B * ∏ D ∈ P.1.parts.erase B, w D := by
      rw [← Finset.mul_prod_erase _ v P.2, Finset.prod_congr rfl hother]
    have hu : (∏ D ∈ P.1.parts, u D) = (v B - w B) * ∏ D ∈ P.1.parts.erase B, w D := by
      rw [← Finset.mul_prod_erase _ u P.2]
      simp only [u, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun D hD ↦ Function.update_of_ne (Finset.ne_of_mem_erase hD) ..
    rw [hv, hu, ← Finset.mul_prod_erase _ w P.2]
    ring
  simp_rw [hterm]
  by_cases heq : B = s
  · subst B
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro P _
    rw [← Finset.mul_prod_erase _ u P.2]
    simp [u, hfull]
  · rw [sum_proper_block_contributions (Finset.mem_powerset.mp hBs) ⟨a, haB⟩ heq]
    have hsum : poly (s \ B) u = poly (s \ B) w := by
      dsimp only [poly]
      refine Finset.sum_congr rfl fun P _ ↦ congrArg _ (Finset.prod_congr rfl fun D hD ↦ ?_)
      exact Function.update_of_ne (fun h ↦ (Finset.mem_sdiff.mp (P.le hD (h ▸ haB))).2 haB) ..
    change -u B * poly (s \ B) u ≤ 0
    rw [hsum]
    exact mul_nonpos_of_nonpos_of_nonneg
      (by simpa [u] using sub_nonneg.mpr (hraise B (Finset.mem_powerset.mp hBs) haB))
      (hpos B (Finset.mem_powerset.mp hBs) haB heq)

private theorem partitionPolynomial_raise_cutoffs [DecidableEq ι]
    {s : Finset ι} {p : ι} (hp : p ∈ s) (c : ι → unitInterval)
    (hmin : ∀ i ∈ s, c p ≤ c i) (w : Finset ι → ℝ)
    (hw : ∀ B ⊆ s, 0 ≤ w B)
    {t : Finset ι} (ht : t ⊆ s.erase p) :
    let poly (t : Finset ι) (weights : Finset ι → ℝ) :=
      ∑ P : Finpartition t, (-1 : ℝ) ^ (P.parts.card - 1) * ∏ D ∈ P.parts, weights D
    let cut (a : ι → unitInterval) (B : Finset ι) := (↑(B.inf a) : ℝ) * w B
    (∀ d : ι → unitInterval, ∀ u ⊂ s, 0 ≤ poly u (cut d)) →
      poly s (cut fun i ↦ if i ∈ t then ⊤ else c i) ≤ poly s (cut c) := by
  intro poly cut hpos
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha := Finset.mem_erase.mp (ht (Finset.mem_insert_self a t))
    have hpt : p ∉ t := fun h ↦ (Finset.ne_of_mem_erase (ht (Finset.mem_insert_of_mem h))) rfl
    let d (i : ι) := if i ∈ t then ⊤ else c i
    let e (i : ι) := if i ∈ insert a t then ⊤ else c i
    have hde (i : ι) : d i ≤ e i := by
      by_cases hi : i ∈ t
      · simp [d, e, hi]
      · by_cases hia : i = a <;> simp [d, e, hi, hia]
    have hsame (i : ι) (hia : i ≠ a) : e i = d i := by simp [d, e, hia]
    have hfullmin : ∀ f : ι → unitInterval, f p = c p →
        (∀ i ∈ s, c i ≤ f i) → s.inf f = c p := by
      intro f hfp hle
      exact le_antisymm ((Finset.inf_le hp).trans_eq hfp)
        (Finset.le_inf fun i hi ↦ (hmin i hi).trans (hle i hi))
    have hfull : s.inf e = s.inf d := by
      rw [hfullmin e (by simp [e, Ne.symm ha.1, hpt]) (by intro i _; unfold e; split <;> simp),
        hfullmin d (by simp [d, hpt]) (by intro i _; unfold d; split <;> simp)]
    apply le_trans _ (ih fun _ hb ↦ ht (Finset.mem_insert_of_mem hb))
    apply partitionPolynomial_le_of_raise_blocks ha.2
    · intro B _ hab
      dsimp only [cut]
      rw [Finset.inf_congr rfl (fun i hi ↦ hsame i fun h ↦ hab (h ▸ hi))]
    · intro B hBs _
      exact mul_le_mul_of_nonneg_right (Finset.le_inf fun i hi ↦
        (Finset.inf_le hi).trans (hde i)) (hw B hBs)
    · change cut e s = cut d s
      dsimp only [cut]
      rw [hfull]
    · intro B hBs haB _
      exact hpos d _ (Finset.sdiff_ssubset hBs ⟨a, haB⟩)

private theorem partitionPolynomial_raised_endpoint [DecidableEq ι]
    {s : Finset ι} {p : ι} (hp : p ∈ s) (c : ι → unitInterval) (w : Finset ι → ℝ) :
    let poly (t : Finset ι) (weights : Finset ι → ℝ) :=
      ∑ P : Finpartition t, (-1 : ℝ) ^ (P.parts.card - 1) * ∏ D ∈ P.parts, weights D
    let cut (a : ι → unitInterval) (B : Finset ι) := (↑(B.inf a) : ℝ) * w B
    poly s (cut fun i ↦ if i ∈ s.erase p then ⊤ else c i) =
      (c p : ℝ) * poly s w := by
  intro poly cut
  let d (i : ι) := if i ∈ s.erase p then (⊤ : unitInterval) else c i
  have hdp : d p = c p := by simp [d]
  have hdi (i : ι) (hi : i ∈ s) (hne : i ≠ p) : d i = ⊤ := by simp [d, hi, hne]
  change poly s (cut d) = _
  dsimp only [poly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  let B := P.part p
  have hB : B ∈ P.parts := P.part_mem.mpr hp
  have hpB : p ∈ B := P.mem_part hp
  have hcut : B.inf d = c p := by
    apply le_antisymm ((Finset.inf_le hpB).trans_eq hdp)
    apply Finset.le_inf
    intro i hi
    by_cases h : i = p
    · simp [h, hdp]
    · rw [hdi i (P.le hB hi) h]
      exact le_top
  have hother : ∀ D ∈ P.parts.erase B, cut d D = w D := by
    intro D hD
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hD
    have htop : D.inf d = ⊤ := by
      apply top_le_iff.mp
      refine Finset.le_inf fun i hi ↦ ?_
      rw [hdi i (P.le hmem hi) (fun h ↦
        Finset.disjoint_left.mp (P.disjoint hmem hB hne) (h ▸ hi) hpB)]
    dsimp only [cut]
    rw [htop]
    change (1 : ℝ) * w D = w D
    exact one_mul _
  rw [← Finset.mul_prod_erase _ (cut d) hB, ← Finset.mul_prod_erase _ w hB,
    Finset.prod_congr rfl hother]
  dsimp only [cut]
  rw [hcut]
  ring

private theorem higherCorrelation_lower_eq_partitionPolynomial [DecidableEq ι]
    (r : ι → κ → unitInterval) (s : Finset ι) :
    higherCorrelation volume s (fun i ↦ (Set.Iic (r i)).indicator (fun _ ↦ 1)) =
      ∑ P : Finpartition s, (-1 : ℝ) ^ (P.parts.card - 1) *
        ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ) *
          ∏ j, (↑(B.inf fun i ↦ r i j) : ℝ) := by
  simp only [higherCorrelation_def, integral_prod_lowerAnchoredRectangle_indicator]

private theorem rectangleWeight_succ {d : ℕ} (r : ι → Fin (d + 1) → unitInterval)
    (B : Finset ι) :
    ((B.card - 1).factorial : ℝ) * ∏ j, (↑(B.inf fun i ↦ r i j) : ℝ) =
      (↑(B.inf fun i ↦ r i 0) : ℝ) *
        (((B.card - 1).factorial : ℝ) *
          ∏ j : Fin d, (↑(B.inf fun i ↦ r i j.succ) : ℝ)) := by
  rw [Fin.prod_univ_succ]
  ring

private theorem partitionPolynomial_rectangles_nonneg [DecidableEq ι] (d : ℕ)
    (r : ι → Fin d → unitInterval) (s : Finset ι) :
    let poly (t : Finset ι) (weights : Finset ι → ℝ) :=
      ∑ P : Finpartition t, (-1 : ℝ) ^ (P.parts.card - 1) * ∏ D ∈ P.parts, weights D
    let weight {n : ℕ} (q : ι → Fin n → unitInterval) (B : Finset ι) :=
      ((B.card - 1).factorial : ℝ) * ∏ j, (↑(B.inf fun i ↦ q i j) : ℝ)
    0 ≤ poly s (weight r) := by
  intro poly weight
  induction d generalizing s with
  | zero =>
    dsimp only [poly, weight]
    rw [← higherCorrelation_lower_eq_partitionPolynomial]
    have hset (i : ι) : Set.Iic (r i) = Set.univ := by
      ext x
      simp
    simp only [hset, Set.indicator_univ]
    induction s using Finset.induction_on with
    | empty =>
      change 0 ≤ higherCorrelation volume (⊥ : Finset ι) (fun _ _ ↦ 1)
      have he (P : Finpartition (⊥ : Finset ι)) : P.parts = ∅ :=
        Finpartition.parts_eq_empty_iff.mpr rfl
      simp [higherCorrelation_def, he]
    | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · rw [higherCorrelation_insert_of_eq_one volume ha hs _ rfl]
        have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast (Finset.card_pos.mpr hs : 1 ≤ s.card)
        exact mul_nonneg (sub_nonneg.mpr hc) ih
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, insert_empty_eq, higherCorrelation_singleton]
        simp
  | succ d ih =>
    induction s using Finset.strongInductionOn generalizing r with
    | _ s hs =>
      by_cases hn : s.Nonempty
      · let c (i : ι) := r i 0
        let q (i : ι) (j : Fin d) := r i j.succ
        let w := weight q
        obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hn.image c))
        have hmin : ∀ i ∈ s, c p ≤ c i := by
          intro i hi
          exact hpm.trans_le (Finset.min'_le (s.image c) _ (Finset.mem_image_of_mem c hi))
        have hw : ∀ B ⊆ s, 0 ≤ w B := by
          intro B _
          exact mul_nonneg (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun _ _ ↦ unitInterval.nonneg _)
        let cut (a : ι → unitInterval) (B : Finset ι) := (↑(B.inf a) : ℝ) * w B
        have hpos (a : ι → unitInterval) (t : Finset ι) (ht : t ⊂ s) :
            0 ≤ poly t (cut a) := by
          let v (i : ι) : Fin (d + 1) → unitInterval := Fin.cases (a i) (q i)
          have hv : weight v = cut a := funext (rectangleWeight_succ v)
          rw [← hv]
          exact hs t ht v
        have hr : weight r = cut c := funext (rectangleWeight_succ r)
        change 0 ≤ poly s (weight r)
        rw [hr]
        apply le_trans _ (partitionPolynomial_raise_cutoffs hp c hmin w hw
          (t := s.erase p) (Finset.Subset.refl _) hpos)
        rw [partitionPolynomial_raised_endpoint hp]
        exact mul_nonneg (unitInterval.nonneg _) (ih q s)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        change 0 ≤ poly (⊥ : Finset ι) (weight r)
        have he (P : Finpartition (⊥ : Finset ι)) : P.parts = ∅ :=
          Finpartition.parts_eq_empty_iff.mpr rfl
        simp [poly, he]

/-- Higher correlations of lower-anchored rectangle indicators in a finite-dimensional
unit cube are nonnegative. -/
theorem higherCorrelation_lowerAnchoredRectangle_nonneg [DecidableEq ι] {d : ℕ}
    (r : ι → Fin d → unitInterval) (s : Finset ι) :
    0 ≤ higherCorrelation volume s
      (fun i ↦ (Set.Iic (r i)).indicator (fun _ ↦ 1)) := by
  rw [higherCorrelation_lower_eq_partitionPolynomial]
  exact partitionPolynomial_rectangles_nonneg d r s

/-- Higher correlations of upper-anchored rectangle indicators in a finite-dimensional
unit cube are nonnegative. -/
theorem higherCorrelation_upperAnchoredRectangle_nonneg [DecidableEq ι] {d : ℕ}
    (r : ι → Fin d → unitInterval) (s : Finset ι) :
    0 ≤ higherCorrelation volume s
      (fun i ↦ (Set.Ici (r i)).indicator (fun _ ↦ 1)) := by
  rw [higherCorrelation_upperAnchoredRectangle_eq_lower]
  exact higherCorrelation_lowerAnchoredRectangle_nonneg _ _

end PercLib
