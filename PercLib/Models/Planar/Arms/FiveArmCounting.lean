/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-05. No upstream proof is copied.
Mathematical reference: W. Werner, Lectures on two-dimensional critical percolation, IAS/Park City
Mathematics Series 16 (2009), arXiv:0710.0856, first exercise sheet (the five-arm exponent).
-/
module

public import PercLib.Models.Planar.Arms.ConnectionComparison
public import PercLib.Models.Planar.Arms.HalfPlaneExponents

/-!
# Counting with disjoint dual clusters

Werner's bound `π₅(R) ≤ C / R²` at `1/2` counts five-arm points: in a box, each five-arm point
of `B_s(0)` touches two dual clusters joining `B_s(0)` to far away, and two points never touch the
same ordered pair of clusters. So `m` such points give `⌊√m⌋` distinct clusters, hence `⌊√m⌋`
disjoint occurrences, for the dual configuration, of the increasing event that `B_s(0)` is joined
to sup-norm `3s`, which has probability at most `(1 - β)^⌊√m⌋` by BK and a circuit. This file
contains the parts of this count that do not depend on the topology of the plane.

* **Translation invariance** of the plane multi-arm events, for a profile invariant under the
  translation.
* **Layer-cake counting.** For events `F i`, `i ∈ S`, and events `E k` such that any `k ≥ 1` of
  the `F i` occurring together force `E k`, the expected number of the `F i` that occur is at most
  `∑_{k < |S|} μ(E (k + 1))`, for every measure.
* **Counting through the dual configuration.** At `1/2`, if any `k ≥ 1` of the `F i` force
  `g k` disjoint occurrences of an increasing event `C` for the dual configuration, then by
  self-duality and BK the expected number of the `F i` that occur is at most
  `∑_{k < |S|} P(C)^{g (k + 1)}`. Iterated disjoint occurrence of increasing events is increasing,
  measurable, and depends only on the coordinates on which the events depend.
* **The series** `∑_k l^⌊√(k + 1)⌋ ≤ 2 β⁻²` for `l ≤ 1 - β`: the `k` with `⌊√(k + 1)⌋ = m` are at
  most `2m + 1`, and `∑_m (m + 1) l^m ≤ (1 - l)⁻²`.
* **Representatives.** If `x ↦ (class of f x, class of g x)` is injective on `T` for a relation
  `r` that is symmetric, transitive and reflexive on the values, then one representative of each
  class met by `f '' T ∪ g '' T` gives at least `⌊√|T|⌋` pairwise unrelated values.
* **One scale.** The event that `B_s(0)` is joined to sup-norm `3s` has probability at most
  `1 - c 7 ^ 4` under crossing bounds `c`: a dual circuit in the annulus blocks it.

## Main results

* `law_multiArmEventTo_add`, `law_multiArmEvent_eq_law_multiArmEvent_zero`: translation
  invariance of plane multi-arm events.
* `MeasureTheory.sum_measure_le_sum_measure_of_forall_mem`: layer-cake counting.
* `sum_law_le_sum_pow_of_forall_dualConfig_mem_foldl`: counting with BK through the dual
  configuration.
* `PercLib.Probability.isUpperSet_foldl_disjointOccurrence`,
  `PercLib.Probability.measurableSet_foldl_disjointOccurrence`,
  `PercLib.Probability.inter_mem_foldl_disjointOccurrence_iff`: iterated disjoint occurrence.
* `ENNReal.sum_range_succ_mul_pow_le`, `ENNReal.sum_range_pow_sqrt_succ_le`: the series.
* `Finset.exists_pairwise_not_rel_of_forall_eq`,
  `Finset.exists_pairwise_not_rel_card_eq_sqrt_of_forall_eq`: representatives.
* `law_setOf_exists_inter_mem_localConn_le_one_sub`,
  `exists_law_setOf_exists_inter_mem_localConn_le_one_sub`: the one-scale bound.
* `PercLib.Percolation.Bond.isUpperSet_setOf_exists_pred_inter_mem_localConn`,
  `PercLib.Percolation.Bond.measurableSet_setOf_exists_pred_inter_mem_localConn`,
  `PercLib.Percolation.Bond.inter_mem_setOf_exists_pred_inter_mem_localConn_iff`: the event of the
  one-scale bound is increasing, measurable, and depends only on the edges of `ℤ²`.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site PercLib.Probability
open scoped ENNReal

/-! ### Iterated disjoint occurrence -/

namespace PercLib.Probability

variable {ι : Type*}

/-- **Iterated disjoint occurrence of increasing events is increasing.** -/
theorem isUpperSet_foldl_disjointOccurrence {Bs : List (Set (Set ι))}
    (hBs : ∀ B ∈ Bs, IsUpperSet B) {A : Set (Set ι)} (hA : IsUpperSet A) :
    IsUpperSet (Bs.foldl disjointOccurrence A) := by
  induction Bs generalizing A with
  | nil => exact hA
  | cons B Bs ih =>
    rw [List.foldl_cons]
    exact ih (fun C hC => hBs C (List.mem_cons_of_mem _ hC))
      (isUpperSet_disjointOccurrence hA (hBs B List.mem_cons_self))

/-- **Iterated disjoint occurrence of increasing events is measurable** on a countable index
set, whether or not the events after the first are. -/
theorem measurableSet_foldl_disjointOccurrence [Countable ι] {Bs : List (Set (Set ι))}
    (hBs : ∀ B ∈ Bs, IsUpperSet B) {A : Set (Set ι)} (hA : IsUpperSet A)
    (hAm : MeasurableSet A) : MeasurableSet (Bs.foldl disjointOccurrence A) := by
  induction Bs generalizing A with
  | nil => exact hAm
  | cons B Bs ih =>
    rw [List.foldl_cons]
    have hB := hBs B List.mem_cons_self
    exact ih (fun C hC => hBs C (List.mem_cons_of_mem _ hC))
      (isUpperSet_disjointOccurrence hA hB) (measurableSet_disjointOccurrence hA hB)

/-- **Disjoint occurrence of events of the coordinates in `E`.** If two increasing events depend
only on the coordinates in `E`, so does their disjoint occurrence. -/
theorem inter_mem_disjointOccurrence_iff {E : Set ι} {A B : Set (Set ι)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hAE : ∀ ω, ω ∩ E ∈ A ↔ ω ∈ A) (hBE : ∀ ω, ω ∩ E ∈ B ↔ ω ∈ B)
    (ω : Set ι) : ω ∩ E ∈ disjointOccurrence A B ↔ ω ∈ disjointOccurrence A B := by
  refine ⟨fun h => isUpperSet_disjointOccurrence hA hB inter_subset_left h, fun h => ?_⟩
  obtain ⟨F, H, hF, hH, hd, hFω, hHω, hFA, hHB⟩ := (mem_disjointOccurrence_iff_open hA hB ω).1 h
  exact (mem_disjointOccurrence_iff_open hA hB _).2 ⟨F ∩ E, H ∩ E, hF.subset inter_subset_left,
    hH.subset inter_subset_left, hd.mono inter_subset_left inter_subset_left,
    inter_subset_inter_left E hFω, inter_subset_inter_left E hHω, (hAE F).2 hFA, (hBE H).2 hHB⟩

/-- **Iterated disjoint occurrence of events of the coordinates in `E`.** If increasing events
depend only on the coordinates in `E`, so does their iterated disjoint occurrence. -/
theorem inter_mem_foldl_disjointOccurrence_iff {E : Set ι} {Bs : List (Set (Set ι))}
    (hBs : ∀ B ∈ Bs, IsUpperSet B) (hBsE : ∀ B ∈ Bs, ∀ ω, ω ∩ E ∈ B ↔ ω ∈ B)
    {A : Set (Set ι)} (hA : IsUpperSet A) (hAE : ∀ ω, ω ∩ E ∈ A ↔ ω ∈ A) (ω : Set ι) :
    ω ∩ E ∈ Bs.foldl disjointOccurrence A ↔ ω ∈ Bs.foldl disjointOccurrence A := by
  induction Bs generalizing A with
  | nil => exact hAE ω
  | cons B Bs ih =>
    rw [List.foldl_cons]
    have hB := hBs B List.mem_cons_self
    exact ih (fun C hC => hBs C (List.mem_cons_of_mem _ hC))
      (fun C hC => hBsE C (List.mem_cons_of_mem _ hC)) (isUpperSet_disjointOccurrence hA hB)
      (inter_mem_disjointOccurrence_iff hA hB hAE (hBsE B List.mem_cons_self))

end PercLib.Probability

/-! ### Layer-cake counting -/

namespace MeasureTheory

/-- **Layer-cake counting.** Let `F i`, `i ∈ S`, be measurable events and `E k` events such that
any `k ≥ 1` of the `F i` occurring together force `E k`. Then the expected number of the `F i`
that occur is at most `∑_{k < |S|} μ(E (k + 1))`: at a point where `n` of them occur, each of
`E 1, …, E n` occurs. The events `E k` need not be measurable. -/
theorem sum_measure_le_sum_measure_of_forall_mem {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (F : ι → Set Ω) (hF : ∀ i ∈ S, MeasurableSet (F i))
    (E : ℕ → Set Ω)
    (hE : ∀ (ω : Ω) (T : Finset ι), T ⊆ S → T.Nonempty → (∀ i ∈ T, ω ∈ F i) → ω ∈ E T.card) :
    ∑ i ∈ S, μ (F i) ≤ ∑ k ∈ Finset.range S.card, μ (E (k + 1)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Set Ω, M = fun k => toMeasurable μ (E (k + 1)) := ⟨_, rfl⟩
  have hMm : ∀ k, MeasurableSet (M k) := fun k => by
    rw [hM]; exact measurableSet_toMeasurable _ _
  have hMs : ∀ k, E (k + 1) ⊆ M k := fun k => by
    rw [hM]; exact subset_toMeasurable _ _
  have hMl : ∀ k, μ (M k) = μ (E (k + 1)) := fun k => by
    rw [hM, measure_toMeasurable]
  have hpt : ∀ ω, ∑ i ∈ S, (F i).indicator (1 : Ω → ℝ≥0∞) ω ≤
      ∑ k ∈ Finset.range S.card, (M k).indicator (1 : Ω → ℝ≥0∞) ω := by
    intro ω
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole, Finset.sum_boole]
    norm_cast
    have hsub : Finset.range (S.filter fun i => ω ∈ F i).card ⊆
        (Finset.range S.card).filter fun k => ω ∈ M k := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_of_lt_of_le hk (Finset.card_filter_le _ _), ?_⟩
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
        (show k + 1 ≤ (S.filter fun i => ω ∈ F i).card by omega)
      have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
      have := hE ω T (hT.trans (Finset.filter_subset _ _)) hTne
        (fun i hi => (Finset.mem_filter.1 (hT hi)).2)
      rw [hTc] at this
      exact hMs k this
    calc (S.filter fun i => ω ∈ F i).card = (Finset.range _).card := (Finset.card_range _).symm
      _ ≤ _ := Finset.card_le_card hsub
  calc ∑ i ∈ S, μ (F i)
      = ∫⁻ ω, ∑ i ∈ S, (F i).indicator (1 : Ω → ℝ≥0∞) ω ∂μ := by
        rw [lintegral_finsetSum _ fun i hi => measurable_one.indicator (hF i hi)]
        exact Finset.sum_congr rfl fun i hi => (lintegral_indicator_one (hF i hi)).symm
    _ ≤ ∫⁻ ω, ∑ k ∈ Finset.range S.card, (M k).indicator (1 : Ω → ℝ≥0∞) ω ∂μ :=
        lintegral_mono hpt
    _ = ∑ k ∈ Finset.range S.card, μ (M k) := by
        rw [lintegral_finsetSum _ fun k _ => measurable_one.indicator (hMm k)]
        simp only [lintegral_indicator_one (hMm _)]
    _ = ∑ k ∈ Finset.range S.card, μ (E (k + 1)) := Finset.sum_congr rfl fun k _ => hMl k

end MeasureTheory

/-! ### The series -/

namespace ENNReal

/-- **A weighted geometric sum.** `∑_{m < M} (m + 1) l^m ≤ (1 - l)⁻²`, for every `l`. -/
theorem sum_range_succ_mul_pow_le (l : ℝ≥0∞) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m : ℝ≥0∞) + 1) * l ^ m ≤ (1 - l)⁻¹ ^ 2 := by
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, l ^ k ≤ (1 - l)⁻¹ := fun n =>
    (_root_.sum_le_tsum _).trans (ENNReal.tsum_geometric l).le
  have hcomm := Finset.sum_Ico_Ico_comm 0 M fun _ j => l ^ j
  calc ∑ m ∈ Finset.range M, ((m : ℝ≥0∞) + 1) * l ^ m
      = ∑ j ∈ Finset.Ico 0 M, ∑ _i ∈ Finset.Ico 0 (j + 1), l ^ j := by
        rw [Finset.range_eq_Ico]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        push_cast
        ring
    _ = ∑ i ∈ Finset.Ico 0 M, ∑ j ∈ Finset.Ico i M, l ^ j := hcomm.symm
    _ ≤ ∑ i ∈ Finset.Ico 0 M, l ^ i * (1 - l)⁻¹ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_Ico_eq_sum_range]
        simp_rw [pow_add]
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (hgeom _) _
    _ = (∑ i ∈ Finset.range M, l ^ i) * (1 - l)⁻¹ := by
        rw [Finset.range_eq_Ico, Finset.sum_mul]
    _ ≤ (1 - l)⁻¹ * (1 - l)⁻¹ := mul_le_mul' (hgeom _) le_rfl
    _ = (1 - l)⁻¹ ^ 2 := (sq _).symm

/-- **The series of the count.** For `l ≤ 1 - β`, `∑_{k < N} l^⌊√(k + 1)⌋ ≤ 2 β⁻²`: the `k` with
`⌊√(k + 1)⌋ = m` are at most `2m + 1 ≤ 2 (m + 1)`, and `∑_m (m + 1) l^m ≤ (1 - l)⁻² ≤ β⁻²`. -/
theorem sum_range_pow_sqrt_succ_le {l β : ℝ≥0∞} (hβ : β ≤ 1) (hl : l ≤ 1 - β) (N : ℕ) :
    ∑ k ∈ Finset.range N, l ^ Nat.sqrt (k + 1) ≤ 2 * β⁻¹ ^ 2 := by
  classical
  have hl1 : l ≤ 1 := hl.trans tsub_le_self
  have hinv : (1 - l)⁻¹ ≤ β⁻¹ := by
    refine ENNReal.inv_le_inv.2 (ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top
      ENNReal.one_ne_top hl1) ?_)
    calc l + β ≤ 1 - β + β := by gcongr
      _ = 1 := tsub_add_cancel_of_le hβ
  -- the number of `k` with `⌊√(k + 1)⌋ = m`
  have hcard : ∀ m : ℕ,
      ((Finset.range N).filter fun k => Nat.sqrt (k + 1) = m).card ≤ 2 * (m + 1) := by
    intro m
    have h3 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    refine (Finset.card_le_card (t := Finset.Ico (m * m - 1) ((m + 1) * (m + 1) - 1))
      fun k hk => ?_).trans ?_
    · rw [Finset.mem_filter] at hk
      have h1 := Nat.sqrt_le (k + 1)
      have h2 := Nat.lt_succ_sqrt (k + 1)
      rw [hk.2] at h1 h2
      rw [Nat.succ_eq_add_one, h3] at h2
      rw [Finset.mem_Ico, h3]
      constructor <;> omega
    · rw [Nat.card_Ico, h3]
      omega
  calc ∑ k ∈ Finset.range N, l ^ Nat.sqrt (k + 1)
      = ∑ m ∈ Finset.range (N + 1),
          ∑ _k ∈ (Finset.range N).filter (fun k => Nat.sqrt (k + 1) = m), l ^ m :=
        (Finset.sum_fiberwise_of_maps_to' (fun k hk => Finset.mem_range.2
          (lt_of_le_of_lt (Nat.sqrt_le_self _) (Nat.succ_lt_succ (Finset.mem_range.1 hk)))) _).symm
    _ = ∑ m ∈ Finset.range (N + 1),
          (((Finset.range N).filter fun k => Nat.sqrt (k + 1) = m).card : ℝ≥0∞) * l ^ m := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.range (N + 1), 2 * (((m : ℝ≥0∞) + 1) * l ^ m) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        exact_mod_cast hcard m
    _ = 2 * ∑ m ∈ Finset.range (N + 1), ((m : ℝ≥0∞) + 1) * l ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 - l)⁻¹ ^ 2 := mul_le_mul_right (sum_range_succ_mul_pow_le l _) _
    _ ≤ 2 * β⁻¹ ^ 2 := by gcongr

end ENNReal

/-! ### Representatives -/

namespace Finset

/-- **Representatives of classes.** Let `r` be symmetric and transitive, and reflexive at the
values of `f` and `g` on `T`. If `x ↦ (class of f x, class of g x)` is injective on `T`, then
one value of `f '' T ∪ g '' T` in each class met by it gives a set `U` of pairwise unrelated
values with `|T| ≤ |U|²`. -/
theorem exists_pairwise_not_rel_of_forall_eq {α β : Type*} (r : β → β → Prop)
    (hsymm : ∀ a b, r a b → r b a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (T : Finset α) (f g : α → β) (hrefl : ∀ x ∈ T, r (f x) (f x) ∧ r (g x) (g x))
    (hinj : ∀ x ∈ T, ∀ y ∈ T, r (f x) (f y) → r (g x) (g y) → x = y) :
    ∃ U : Finset β, (↑U : Set β) ⊆ f '' ↑T ∪ g '' ↑T ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ r u v) ∧ T.card ≤ U.card ^ 2 := by
  classical
  -- a largest set of pairwise unrelated values
  obtain ⟨U, hUP, hUmax⟩ := ((T.image f ∪ T.image g).powerset.filter fun U : Finset β =>
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ r u v).exists_max_image card ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hUP
  obtain ⟨hUW, hUd⟩ := hUP
  -- every value related to itself is related to a value in `U`
  have hrep : ∀ w ∈ T.image f ∪ T.image g, r w w → ∃ u ∈ U, r w u := by
    intro w hw hww
    by_contra hcon
    push Not at hcon
    have hwU : w ∉ U := fun h => hcon w h hww
    have hmem : insert w U ∈ (T.image f ∪ T.image g).powerset.filter fun U : Finset β =>
        ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ r u v := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset hw hUW, fun u hu v hv huv => ?_⟩
      rw [mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact absurd rfl huv
      · exact hcon v hv
      · exact fun h => hcon u hu (hsymm _ _ h)
      · exact hUd u hu v hv huv
    have := hUmax _ hmem
    rw [card_insert_of_notMem hwU] at this
    omega
  choose! ρ hρU hρr using hrep
  have hfW : ∀ x ∈ T, f x ∈ T.image f ∪ T.image g := fun x hx =>
    mem_union_left _ (mem_image_of_mem f hx)
  have hgW : ∀ x ∈ T, g x ∈ T.image f ∪ T.image g := fun x hx =>
    mem_union_right _ (mem_image_of_mem g hx)
  -- the classes of `f x` and `g x` determine `x`
  have hmaps : Set.MapsTo (fun x => (ρ (f x), ρ (g x))) ↑T ↑(U ×ˢ U) := fun x hx =>
    mem_product.2 ⟨hρU _ (hfW x hx) (hrefl x hx).1, hρU _ (hgW x hx) (hrefl x hx).2⟩
  have hinjOn : Set.InjOn (fun x => (ρ (f x), ρ (g x))) ↑T := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    refine hinj x hx y hy ?_ ?_
    · have h1 := hρr _ (hfW x hx) (hrefl x hx).1
      have h2 := hρr _ (hfW y hy) (hrefl y hy).1
      rw [hxy.1] at h1
      exact htrans _ _ _ h1 (hsymm _ _ h2)
    · have h1 := hρr _ (hgW x hx) (hrefl x hx).2
      have h2 := hρr _ (hgW y hy) (hrefl y hy).2
      rw [hxy.2] at h1
      exact htrans _ _ _ h1 (hsymm _ _ h2)
  refine ⟨U, ?_, hUd, ?_⟩
  · rw [← coe_image, ← coe_image, ← coe_union]
    exact coe_subset.2 hUW
  · have h := card_le_card_of_injOn _ hmaps hinjOn
    rwa [card_product, ← sq] at h

/-- **Representatives of classes, exactly `⌊√|T|⌋` of them**: as
`exists_pairwise_not_rel_of_forall_eq`, after passing to a subset of the representatives. -/
theorem exists_pairwise_not_rel_card_eq_sqrt_of_forall_eq {α β : Type*} (r : β → β → Prop)
    (hsymm : ∀ a b, r a b → r b a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (T : Finset α) (f g : α → β) (hrefl : ∀ x ∈ T, r (f x) (f x) ∧ r (g x) (g x))
    (hinj : ∀ x ∈ T, ∀ y ∈ T, r (f x) (f y) → r (g x) (g y) → x = y) :
    ∃ U : Finset β, (↑U : Set β) ⊆ f '' ↑T ∪ g '' ↑T ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ r u v) ∧ U.card = Nat.sqrt T.card := by
  obtain ⟨U, hU, hd, hc⟩ := exists_pairwise_not_rel_of_forall_eq r hsymm htrans T f g hrefl hinj
  have hs : Nat.sqrt T.card ≤ U.card := by
    have := Nat.sqrt_le_sqrt hc
    rwa [Nat.sqrt_eq'] at this
  obtain ⟨V, hVU, hVc⟩ := exists_subset_card_eq hs
  exact ⟨V, (coe_subset.2 hVU).trans hU, fun u hu v hv => hd u (hVU hu) v (hVU hv), hVc⟩

end Finset

/-! ### Connections between vertices with given properties -/

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- The event that a vertex with property `P` is joined inside `S` to a vertex with property `Q`,
by the open pairs in `E`, is the connection between the sets `{u | P u}` and `{v | Q v}`. -/
theorem setOf_exists_pred_inter_mem_localConn_eq (P Q : V → Prop) (S : Set V)
    (E : Set (Sym2 V)) :
    {ω : Config V | ∃ u v : V, P u ∧ Q v ∧ ω ∩ E ∈ localConn S u v} =
      {ω : Config V | ∃ u ∈ {u | P u}, ∃ v ∈ {v | Q v}, ω ∩ E ∈ localConn S u v} := by
  ext ω
  exact ⟨fun ⟨u, v, hu, hv, h⟩ => ⟨u, hu, v, hv, h⟩, fun ⟨u, hu, v, hv, h⟩ => ⟨u, v, hu, hv, h⟩⟩

/-- The event that a vertex with property `P` is joined inside `S` to a vertex with property `Q`,
by the open pairs in `E`, is increasing. -/
theorem isUpperSet_setOf_exists_pred_inter_mem_localConn (P Q : V → Prop) (S : Set V)
    (E : Set (Sym2 V)) :
    IsUpperSet {ω : Config V | ∃ u v : V, P u ∧ Q v ∧ ω ∩ E ∈ localConn S u v} := by
  rw [setOf_exists_pred_inter_mem_localConn_eq]
  exact isUpperSet_setOf_exists_inter_mem_localConn _ _ _ _

/-- The event that a vertex with property `P` is joined inside `S` to a vertex with property `Q`,
by the open pairs in `E`, is measurable. -/
theorem measurableSet_setOf_exists_pred_inter_mem_localConn [Countable V] (P Q : V → Prop)
    (S : Set V) (E : Set (Sym2 V)) :
    MeasurableSet {ω : Config V | ∃ u v : V, P u ∧ Q v ∧ ω ∩ E ∈ localConn S u v} := by
  rw [setOf_exists_pred_inter_mem_localConn_eq]
  exact measurableSet_setOf_exists_inter_mem_localConn _ _ _ _

/-- The event that a vertex with property `P` is joined inside `S` to a vertex with property `Q`,
by the open pairs in `E`, depends only on the pairs in `E`. -/
theorem inter_mem_setOf_exists_pred_inter_mem_localConn_iff (P Q : V → Prop) (S : Set V)
    (E : Set (Sym2 V)) (ω : Config V) :
    ω ∩ E ∈ {η : Config V | ∃ u v : V, P u ∧ Q v ∧ η ∩ E ∈ localConn S u v} ↔
      ω ∈ {η : Config V | ∃ u v : V, P u ∧ Q v ∧ η ∩ E ∈ localConn S u v} := by
  simp only [mem_ofPred_eq, inter_assoc, inter_self]

end PercLib.Percolation.Bond

namespace PercLib.Models.Planar

/-! ### Translation invariance of plane arm events -/

/-- **Translation.** If the profile is invariant under the translation by `c` on the edges of
`ℤ²`, a multi-arm event has the probability of its translate by `c`. -/
theorem law_multiArmEventTo_add {q : Sym2 (LatticeSite 2) → unitInterval} {c : LatticeSite 2}
    (hq : ∀ e ∈ (zdGraph 2).edgeSet, q (Sym2.map (· + c) e) = q e) {j : ℕ} (col : Fin j → Bool)
    (z : LatticeSite 2) (r : ℕ) (lo hi : LatticeSite 2) (J I : Fin j → Set ℤ) :
    law q (multiArmEventTo col (z + c) r (lo + c) (hi + c) J I) =
      law q (multiArmEventTo col z r lo hi J I) := by
  obtain ⟨φ, hφ⟩ := exists_zdGraph_iso_add (d := 2) c
  have hφf : (⇑φ : LatticeSite 2 → LatticeSite 2) = fun v => v + c := funext hφ
  have hq' : ∀ e ∈ (zdGraph 2).edgeSet, q (Sym2.map φ e) = q e := by
    intro e he
    rw [hφf]
    exact hq e he
  have hAG : ∀ ω : Config (LatticeSite 2),
      ω ∩ (zdGraph 2).edgeSet ∈ multiArmEventTo col (z + c) r (lo + c) (hi + c) J I ↔
        ω ∈ multiArmEventTo col (z + c) r (lo + c) (hi + c) J I := fun ω =>
    mem_multiArmEventTo_iff_of_agree fun e he _ _ => ⟨fun h => h.1, fun h => ⟨h, he⟩⟩
  rw [← law_preimage_image_sym2Map_eq φ hq' (measurableSet_multiArmEventTo _ _ _ _ _ _ _) hAG,
    hφf]
  congr 1
  ext ω
  exact image_add_mem_multiArmEventTo_iff c

/-- **Translation of multi-arm events** to the origin, when the profile is constant on the edges
of `ℤ²`. -/
theorem law_multiArmEvent_eq_law_multiArmEvent_zero {q : Sym2 (LatticeSite 2) → unitInterval}
    {p : ℝ} (hq : ∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = p) {j : ℕ} (col : Fin j → Bool)
    (z : LatticeSite 2) (r R : ℕ) :
    law q (multiArmEvent col z r R) = law q (multiArmEvent col 0 r R) := by
  have hz : ∀ e ∈ (zdGraph 2).edgeSet, q (Sym2.map (· + z) e) = q e := fun e he =>
    Subtype.ext (by rw [hq _ (map_add_mem_edgeSet z he), hq _ he])
  have h := law_multiArmEventTo_add hz col 0 r (0 - (R : LatticeSite 2))
    (0 + (R : LatticeSite 2)) (fun _ => univ) (fun _ => univ)
  have e₁ : (0 : LatticeSite 2) + z = z := zero_add _
  have e₂ : (0 : LatticeSite 2) - R + z = z - R := by abel
  have e₃ : (0 : LatticeSite 2) + R + z = z + R := by abel
  rw [e₁, e₂, e₃] at h
  exact h

/-! ### Counting with BK through the dual configuration -/

/-- **Counting with BK through the dual configuration.** At `1/2`, let `C` be an increasing
event of the edges of `ℤ²`. If any `k ≥ 1` of the events `F i`, `i ∈ S`, occurring together give
`g k` disjoint occurrences of `C` for the dual configuration, the expected number of the events
that occur is at most `∑_{k < |S|} P(C)^{g (k + 1)}`. The event `C` need not be measurable. -/
theorem sum_law_le_sum_pow_of_forall_dualConfig_mem_foldl {ι : Type*}
    {q : Sym2 (LatticeSite 2) → unitInterval}
    (hq : ∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) {C : Set (Config (LatticeSite 2))}
    (hC : IsUpperSet C) (hCL : ∀ ω, ω ∩ (zdGraph 2).edgeSet ∈ C ↔ ω ∈ C)
    (S : Finset ι) (F : ι → Set (Config (LatticeSite 2))) (hF : ∀ i ∈ S, MeasurableSet (F i))
    (g : ℕ → ℕ)
    (hw : ∀ (ω : Config (LatticeSite 2)) (T : Finset ι), T ⊆ S → T.Nonempty →
      (∀ i ∈ T, ω ∈ F i) →
        dualConfig ω ∈ (List.replicate (g T.card) C).foldl disjointOccurrence univ) :
    ∑ i ∈ S, law q (F i) ≤ ∑ k ∈ Finset.range S.card, law q C ^ g (k + 1) := by
  refine (sum_measure_le_sum_measure_of_forall_mem (law q) S F hF
    (fun n => dualConfig ⁻¹' (List.replicate (g n) C).foldl disjointOccurrence univ) hw).trans
    (Finset.sum_le_sum fun k _ => ?_)
  have hup : ∀ B ∈ List.replicate (g (k + 1)) C, IsUpperSet B := fun B hB =>
    (List.eq_of_mem_replicate hB) ▸ hC
  have hL : ∀ B ∈ List.replicate (g (k + 1)) C,
      ∀ ω, ω ∩ (zdGraph 2).edgeSet ∈ B ↔ ω ∈ B := fun B hB =>
    (List.eq_of_mem_replicate hB) ▸ hCL
  rw [law_preimage_dualConfig_eq hq
    (measurableSet_foldl_disjointOccurrence hup isUpperSet_univ MeasurableSet.univ)
    (inter_mem_foldl_disjointOccurrence_iff hup hL isUpperSet_univ
      fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩)]
  exact prodBernoulli_foldl_replicate_le_pow q hC _

/-! ### One scale: joining `B_s(0)` to sup-norm `3s` -/

/-- **One scale.** Under crossing bounds `c` up to scale `2s - 1`, the event that `B_s(0)` is
joined inside `S` to sup-norm `3s` has probability at most `1 - c 7 ^ 4`: it is blocked by a dual
circuit in the annulus `s ≤ ‖·‖∞ ≤ 3s`. -/
theorem law_setOf_exists_inter_mem_localConn_le_one_sub {q : Sym2 (LatticeSite 2) → unitInterval}
    {L : ℕ∞} {c : ℕ → ℝ≥0∞} (h : CrossingBounds q L c) {s : ℕ} (hs : 1 ≤ s)
    (hsL : ((2 * s - 1 : ℕ) : ℕ∞) ≤ L) (S : Set (LatticeSite 2)) :
    law q {η : Config (LatticeSite 2) | ∃ u v : LatticeSite 2,
      (|u 0| ≤ s ∧ |u 1| ≤ s) ∧ (3 * (s : ℤ) ≤ |v 0| ∨ 3 * (s : ℤ) ≤ |v 1|) ∧
        η ∩ (zdGraph 2).edgeSet ∈ localConn S u v} ≤ 1 - c 7 ^ 4 := by
  have hK := pow_le_law_compl_crossing_inter h (t := s) (m := 2 * s - 1) (by omega) hsL
  set K := (crossing 1 ![-3 * (s : ℤ), s] ![3 * s, 3 * s])ᶜ ∩
    (crossing 1 ![-3 * (s : ℤ), -3 * s] ![3 * s, -s])ᶜ ∩
    (crossing 0 ![(s : ℤ), -3 * s] ![3 * s, 3 * s])ᶜ ∩
    (crossing 0 ![-3 * (s : ℤ), -3 * s] ![-s, 3 * s])ᶜ with hKdef
  have hKm : MeasurableSet K := (((measurableSet_crossing _ _ _).compl.inter
    (measurableSet_crossing _ _ _).compl).inter (measurableSet_crossing _ _ _).compl).inter
    (measurableSet_crossing _ _ _).compl
  calc law q _ ≤ law q Kᶜ := measure_mono fun η hη hK' => by
        obtain ⟨u, v, hu, hv, h'⟩ := hη
        exact notMem_localConn_of_notMem_crossing hK'.1.1.1 hK'.1.1.2 hK'.1.2 hK'.2 hu hv S h'
    _ = 1 - law q K := prob_compl_eq_one_sub hKm
    _ ≤ 1 - c 7 ^ 4 := tsub_le_tsub_left hK 1

/-- **One scale at one half.** There is `β ∈ (0, 1]` such that, for every profile equal to `1/2`
on the edges of `ℤ²` and every `s ≥ 1`, the event that `B_s(0)` is joined inside `S` to sup-norm
`3s` has probability at most `1 - β`. -/
theorem exists_law_setOf_exists_inter_mem_localConn_le_one_sub :
    ∃ β : ℝ≥0∞, β ≠ 0 ∧ β ≤ 1 ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ s : ℕ, 1 ≤ s →
        ∀ S : Set (LatticeSite 2), law q {η : Config (LatticeSite 2) | ∃ u v : LatticeSite 2,
          (|u 0| ≤ s ∧ |u 1| ≤ s) ∧ (3 * (s : ℤ) ≤ |v 0| ∨ 3 * (s : ℤ) ≤ |v 1|) ∧
            η ∩ (zdGraph 2).edgeSet ∈ localConn S u v} ≤ 1 - β := by
  obtain ⟨c, hc⟩ := exists_crossingBounds_half
  set q₀ : Sym2 (LatticeSite 2) → unitInterval := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  have hq₀ : ∀ e ∈ (zdGraph 2).edgeSet, (q₀ e : ℝ) = 1 / 2 := fun _ _ => rfl
  exact ⟨c 7 ^ 4, (ENNReal.pow_pos ((hc q₀ hq₀).pos 7) 4).ne',
    (pow_le_law_compl_crossing_inter (hc q₀ hq₀) (t := 1) (m := 1) rfl le_top).trans prob_le_one,
    fun q hq s hs S => law_setOf_exists_inter_mem_localConn_le_one_sub (hc q hq) hs le_top S⟩

end PercLib.Models.Planar
