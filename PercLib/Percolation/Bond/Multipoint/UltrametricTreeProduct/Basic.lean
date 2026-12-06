/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
-/
/-
New proofs, written on 2026-12-06, from the finite ultrametric argument for the ESZG assertion in
the wiki article `multipoint-trees`. No upstream proof is copied.
-/
module

public import PercLib.Percolation.Bond.Multipoint.Ultrametric
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.GetD

/-!
# Recursive and sweep products on finite ultrametric spaces

## Main results

* `dist_le_equivalence_of_ultrametric_on_finset`: distance thresholds define equivalence
  relations on finite subsets of an ultrametric space.
* `pairwise_union_card_bound`: three pairwise-union counts dominate twice the total count.
* `pairwise_union_quotient_class_count_bound`: the adjusted pairwise class counts obey the same
  bound, including when one pair has only one class.
* `minimum_product_tree_path_threshold_iff`: distance thresholds agree with the edge thresholds
  along paths in a minimum-product tree.
* `threshold_subtree_edge_count_add_class_count`: the retained edge count plus the number of
  threshold classes equals the number of vertices.
* `log_factor_sum_eq_threshold_increment_sum`: finite logarithmic factor sums can be counted by
  the thresholds crossed by each factor.
* `log_factor_sum_eq_list_threshold_increment_sum`: the same identity applied to ranks in an
  explicit finite list of threshold values.
-/

@[expose] public section

namespace PercLib.Percolation.Bond

open scoped BigOperators

/-- A finite sum of logarithmic factor gaps can be rearranged as a sum over adjacent thresholds.
The coefficient at threshold `i` is the number of factor indices at most `i`. -/
theorem log_factor_sum_eq_threshold_increment_sum {F : Type*} [Fintype F]
    (K : ℕ) (j : F → ℕ) (hJ : ∀ f, j f ≤ K) (r : ℕ → ℝ) :
    Finset.sum Finset.univ (fun f : F => Real.log (r K) - Real.log (r (j f))) =
      Finset.sum (Finset.Ico 0 K) (fun i =>
        ((Fintype.card {f : F // j f ≤ i} : ℝ) *
          (Real.log (r (i + 1)) - Real.log (r i)))) := by
  classical
  have htelescope (f : F) :
      Finset.sum (Finset.Ico (j f) K) (fun i =>
        Real.log (r (i + 1)) - Real.log (r i)) =
        Real.log (r K) - Real.log (r (j f)) := by
    exact Finset.sum_Ico_sub (fun i => Real.log (r i)) (hJ f)
  calc
    Finset.sum Finset.univ (fun f : F => Real.log (r K) - Real.log (r (j f))) =
        Finset.sum Finset.univ (fun f : F => Finset.sum (Finset.Ico (j f) K) (fun i =>
          Real.log (r (i + 1)) - Real.log (r i))) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact (htelescope f).symm
    _ = Finset.sum Finset.univ (fun f : F => Finset.sum (Finset.Ico 0 K) (fun i =>
          if j f ≤ i then Real.log (r (i + 1)) - Real.log (r i) else 0)) := by
      apply Finset.sum_congr rfl
      intro f hf
      have hset : Finset.Ico (j f) K =
          (Finset.Ico 0 K).filter (fun i => j f ≤ i) := by
        ext i
        simp [Finset.mem_Ico, and_comm]
      rw [hset, Finset.sum_filter]
    _ = Finset.sum (Finset.Ico 0 K) (fun i => Finset.sum Finset.univ (fun f : F =>
          if j f ≤ i then Real.log (r (i + 1)) - Real.log (r i) else 0)) := by
      rw [Finset.sum_comm]
    _ = Finset.sum (Finset.Ico 0 K) (fun i =>
          ((Fintype.card {f : F // j f ≤ i} : ℝ) *
            (Real.log (r (i + 1)) - Real.log (r i)))) := by
      apply Finset.sum_congr rfl
      intro i hi
      let z := Real.log (r (i + 1)) - Real.log (r i)
      have hsum : Finset.sum Finset.univ (fun f : F => if j f ≤ i then z else 0) =
          ((Fintype.card {f : F // j f ≤ i} : ℝ) * z) := by
        have hcard : (Finset.univ.filter (fun f : F => j f ≤ i)).card =
            Fintype.card {f : F // j f ≤ i} := by
          rw [Fintype.card_subtype]
        rw [← Finset.sum_filter]
        simp [hcard]
      simpa only [z] using hsum

/-- The same finite logarithmic factor identity using an explicit list of distinct
threshold values. Repeated factor values are allowed because factors remain indexed by `F`. -/
theorem log_factor_sum_eq_list_threshold_increment_sum {F : Type*} [Fintype F]
    (L : List ℝ) (R : ℝ) (w : F → ℝ) (hmem : ∀ f, w f ∈ L) :
    Finset.sum Finset.univ (fun f : F => Real.log R - Real.log (w f)) =
      Finset.sum (Finset.Ico 0 L.length) (fun i =>
        ((Fintype.card {f : F // L.idxOf (w f) ≤ i} : ℝ) *
          (Real.log (L.getD (i + 1) R) - Real.log (L.getD i R)))) := by
  classical
  let r : ℕ → ℝ := fun i => L.getD i R
  have htop : r L.length = R := by
    exact List.getD_eq_default (l := L) (d := R) (n := L.length) le_rfl
  have hidx (f : F) : L.idxOf (w f) < L.length :=
    List.idxOf_lt_length_iff.mpr (hmem f)
  have hrank (f : F) : r (L.idxOf (w f)) = w f := by
    change L.getD (L.idxOf (w f)) R = w f
    rw [List.getD_eq_getElem (l := L) (d := R) (hidx f)]
    exact List.getElem_idxOf (hidx f)
  have hbound (f : F) : L.idxOf (w f) ≤ L.length := (hidx f).le
  have hsum := log_factor_sum_eq_threshold_increment_sum L.length
    (fun f => L.idxOf (w f)) hbound r
  simpa only [r, htop, hrank] using hsum

private noncomputable def ultrametricThresholdList {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) : List ℝ :=
  ((Finset.univ.image fun p : A × A => dist p.1 p.2) ∪
    {Metric.diam (A : Set X)}).sort

private theorem ultrametricThresholdList_sorted {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) : (ultrametricThresholdList A).SortedLT := by
  classical
  exact Finset.sortedLT_sort _

private theorem dist_mem_ultrametricThresholdList {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (x y : A) :
    dist (x : X) y ∈ ultrametricThresholdList A := by
  classical
  simp only [ultrametricThresholdList, Finset.mem_sort, Finset.mem_union]
  exact Or.inl (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)

private theorem dist_mem_ultrametricThresholdList_of_subset {X : Type*} [MetricSpace X]
    [DecidableEq X] {A B : Finset X} (hBA : B ⊆ A) (x y : B) :
    dist (x : X) y ∈ ultrametricThresholdList A := by
  classical
  simp only [ultrametricThresholdList, Finset.mem_sort, Finset.mem_union]
  apply Or.inl
  apply Finset.mem_image.mpr
  refine ⟨(⟨x, hBA x.property⟩, ⟨y, hBA y.property⟩), Finset.mem_univ _, ?_⟩
  rfl

private theorem diam_mem_ultrametricThresholdList {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) :
    Metric.diam (A : Set X) ∈ ultrametricThresholdList A := by
  classical
  simp [ultrametricThresholdList]

private theorem diam_mem_ultrametricThresholdList_of_subset {X : Type*} [MetricSpace X]
    [DecidableEq X] {A B : Finset X} (hB : 2 ≤ B.card) (hBA : B ⊆ A) :
    Metric.diam (B : Set X) ∈ ultrametricThresholdList A := by
  classical
  let D : Finset ℝ := Finset.univ.image fun p : B × B => dist (p.1 : X) p.2
  have hD : D.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact ⟨dist (⟨x, hx⟩ : B) (⟨x, hx⟩ : B), Finset.mem_image.mpr
      ⟨(⟨x, hx⟩, ⟨x, hx⟩), Finset.mem_univ _, rfl⟩⟩
  let M := D.max' hD
  have hMnonneg : 0 ≤ M := by
    change 0 ≤ D.max' hD
    obtain ⟨p, hp⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
    rw [← hp.2]
    exact dist_nonneg
  have hdiam_le : Metric.diam (B : Set X) ≤ M := by
    apply Metric.diam_le_of_forall_dist_le hMnonneg
    intro x hx y hy
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), Finset.mem_univ _, rfl⟩
  have hM_le : M ≤ Metric.diam (B : Set X) := by
    apply Finset.max'_le
    intro d hd
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hd
    exact Metric.dist_le_diam_of_mem (B.finite_toSet.isBounded) p.1.property p.2.property
  have heq : Metric.diam (B : Set X) = M := le_antisymm hdiam_le hM_le
  rw [heq]
  change D.max' hD ∈ ultrametricThresholdList A
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
  rw [← hp]
  exact dist_mem_ultrametricThresholdList_of_subset hBA p.1 p.2

private theorem ultrametricThresholdList_le_diam {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) {t : ℝ} (ht : t ∈ ultrametricThresholdList A) :
    t ≤ Metric.diam (A : Set X) := by
  classical
  simp only [ultrametricThresholdList, Finset.mem_sort, Finset.mem_union] at ht
  rcases ht with ht | ht
  · rcases Finset.mem_image.mp ht with ⟨⟨x, y⟩, -, rfl⟩
    exact Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) x.property y.property
  · rcases Finset.mem_singleton.mp ht with rfl
    exact le_rfl

private theorem threshold_rank_card_eq_value_card {F : Type*} [Fintype F]
    {L : List ℝ} (hSorted : L.SortedLT) (w : F → ℝ) (hmem : ∀ f, w f ∈ L)
    {i : ℕ} (hi : i < L.length) :
    Fintype.card {f : F // L.idxOf (w f) ≤ i} =
      Fintype.card {f : F // w f ≤ L.get ⟨i, hi⟩} := by
  classical
  let rank (f : F) : Fin L.length :=
    ⟨L.idxOf (w f), List.idxOf_lt_length_iff.mpr (hmem f)⟩
  have hval (f : F) : L.get (rank f) = w f := by
    simp [rank]
  have hpred (f : F) : rank f ≤ ⟨i, hi⟩ ↔ w f ≤ L.get ⟨i, hi⟩ := by
    constructor
    · intro h
      simpa only [hval] using hSorted.strictMono_get.monotone h
    · intro h
      apply hSorted.strictMono_get.le_iff_le.mp
      simpa only [hval] using h
  let e : {f : F // L.idxOf (w f) ≤ i} ≃ {f : F // w f ≤ L.get ⟨i, hi⟩} :=
    Equiv.subtypeEquivRight (fun f => hpred f)
  exact Fintype.card_congr e

/-- For a sorted list of thresholds, the logarithmic factor sum is weighted by the number of
factors whose values are at most the current threshold. -/
theorem log_factor_sum_eq_list_value_threshold_sum {F : Type*} [Fintype F]
    (L : List ℝ) (hSorted : L.SortedLT) (R : ℝ) (w : F → ℝ)
    (hmem : ∀ f, w f ∈ L) :
    Finset.sum Finset.univ (fun f : F => Real.log R - Real.log (w f)) =
      Finset.sum (Finset.Ico 0 L.length) (fun i =>
        ((Fintype.card {f : F // w f ≤ L.getD i R} : ℝ) *
          (Real.log (L.getD (i + 1) R) - Real.log (L.getD i R)))) := by
  rw [log_factor_sum_eq_list_threshold_increment_sum L R w hmem]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < L.length := (Finset.mem_Ico.mp hi).2
  rw [List.getD_eq_getElem (l := L) (d := R) hi']
  rw [threshold_rank_card_eq_value_card hSorted w hmem hi']
  simp only [List.get_eq_getElem]

private theorem log_factor_sum_eq_list_value_threshold_sum_nat {F : Type*} [Fintype F]
    (L : List ℝ) (hSorted : L.SortedLT) (R : ℝ) (w : F → ℝ)
    (hmem : ∀ f, w f ∈ L) :
    Finset.sum Finset.univ (fun f : F => Real.log R - Real.log (w f)) =
      Finset.sum (Finset.Ico 0 L.length) (fun i =>
        ((Nat.card {f : F // w f ≤ L.getD i R} : ℝ) *
          (Real.log (L.getD (i + 1) R) - Real.log (L.getD i R)))) := by
  rw [log_factor_sum_eq_list_value_threshold_sum L hSorted R w hmem]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact (congrArg (fun n : ℕ => (n : ℝ)) Nat.card_eq_fintype_card).symm

/-- On a finite subset satisfying the ultrametric inequality, being at distance at most a
nonnegative threshold is an equivalence relation. -/
theorem dist_le_equivalence_of_ultrametric_on_finset {X : Type*} [MetricSpace X]
    (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t) :
    Equivalence (fun x y : A => dist (x : X) y ≤ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa using ht
  · intro x y hxy
    simpa [dist_comm] using hxy
  · intro x y z hxy hyz
    exact (hUltra x x.2 y y.2 z z.2).trans (max_le_iff.mpr ⟨hxy, hyz⟩)

private theorem dist_lt_equivalence_of_ultrametric_on_finset {X : Type*} [MetricSpace X]
    (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 < t) :
    Equivalence (fun x y : A => dist (x : X) y < t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa using ht
  · intro x y hxy
    simpa [dist_comm] using hxy
  · intro x y z hxy hyz
    exact lt_of_le_of_lt (hUltra x x.2 y y.2 z z.2) (max_lt_iff.mpr ⟨hxy, hyz⟩)

private def ultrametricStrictThresholdSetoid {X : Type*} [MetricSpace X]
    (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 < t) : Setoid A :=
  ⟨fun x y => dist (x : X) y < t,
    dist_lt_equivalence_of_ultrametric_on_finset A hUltra t ht⟩

private noncomputable def strictDiameterBlock {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hDpos : 0 < Metric.diam (A : Set X))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) : Finset A := by
  classical
  exact Finset.univ.filter fun x : A =>
    Quotient.mk (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos) x = q

private theorem mem_strictDiameterBlock {X : Type*} [MetricSpace X] [DecidableEq X]
    (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hDpos : 0 < Metric.diam (A : Set X))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) (x : A) :
    x ∈ strictDiameterBlock A hUltra hDpos q ↔
      Quotient.mk (ultrametricStrictThresholdSetoid A hUltra
        (Metric.diam (A : Set X)) hDpos) x = q := by
  classical
  simp [strictDiameterBlock]

private theorem strictDiameterBlock_nonempty {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hDpos : 0 < Metric.diam (A : Set X))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) :
    (strictDiameterBlock A hUltra hDpos q).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := Quotient.exists_rep q
  exact ⟨x, (mem_strictDiameterBlock A hUltra hDpos q x).2 hx⟩

private theorem inducedStrictDiameterBlockEdgeFinset_mem_iff {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X} (hUltra : ∀ x ∈ A, ∀ y ∈ A,
      ∀ z ∈ A, dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [DecidableRel T.Adj]
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))
    [DecidablePred (fun x : A => Quotient.mk _ x = q)] (e : Sym2 A) :
    e ∈ (T.induce {x : A | Quotient.mk _ x = q}).edgeFinset.map
        (Function.Embedding.subtype (· ∈ {x : A | Quotient.mk _ x = q})).sym2Map ↔
      e ∈ T.edgeFinset ∧ ∀ x ∈ e.toFinset, Quotient.mk _ x = q := by
  classical
  rw [Finset.mem_map]
  constructor
  · rintro ⟨localEdge, hlocal, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_induce] at hlocal
    refine ⟨SimpleGraph.mem_edgeFinset.mpr hlocal, ?_⟩
    intro x hx
    have hx' : x ∈ Sym2.map Subtype.val localEdge := Sym2.mem_toFinset.mp hx
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx'
    exact y.property
  · induction e using Sym2.inductionOn with
    | _ x y =>
      rintro ⟨hT, hS⟩
      have hxmem : x ∈ (s(x, y)).toFinset := by simp
      have hymem : y ∈ (s(x, y)).toFinset := by simp
      have hx := hS x hxmem
      have hy := hS y hymem
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_induce]
      change Sym2.map Subtype.val (s(⟨x, hx⟩, ⟨y, hy⟩)) ∈ T.edgeSet
      simpa using (SimpleGraph.mem_edgeFinset.mp hT)

private noncomputable def inducedStrictDiameterBlockEdgeFinset {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X} (hUltra : ∀ x ∈ A, ∀ y ∈ A,
      ∀ z ∈ A, dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [DecidableRel T.Adj]
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) : Finset (Sym2 A) := by
  classical
  exact (T.induce {x : A | Quotient.mk _ x = q}).edgeFinset.map
    (Function.Embedding.subtype (· ∈ {x : A | Quotient.mk _ x = q})).sym2Map

private theorem inducedStrictDiameterBlockEdgeFinset_mem_iff' {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X} (hUltra : ∀ x ∈ A, ∀ y ∈ A,
      ∀ z ∈ A, dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [DecidableRel T.Adj]
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) (e : Sym2 A) :
    e ∈ inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q ↔
      e ∈ T.edgeFinset ∧ ∀ x ∈ e.toFinset, Quotient.mk _ x = q := by
  classical
  unfold inducedStrictDiameterBlockEdgeFinset
  exact inducedStrictDiameterBlockEdgeFinset_mem_iff hUltra hDpos q e

private theorem inducedStrictDiameterBlockEdgeFinsets_disjoint {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X} (hUltra : ∀ x ∈ A, ∀ y ∈ A,
      ∀ z ∈ A, dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [DecidableRel T.Adj]
    (q r : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) (hqr : q ≠ r) :
    Disjoint (inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q)
      (inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) r) := by
  classical
  rw [Finset.disjoint_left]
  intro e heq her
  have hqedge := (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos
    (T := T) q e).1 heq
  have hredge := (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos
    (T := T) r e).1 her
  refine Sym2.inductionOn (f := fun e : Sym2 A =>
    e ∈ inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q →
    e ∈ inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) r → False) e ?_ heq her
  intro x y hqx hry
  have hqedge := (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos
    (T := T) q (s(x, y))).1 hqx
  have hredge := (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos
    (T := T) r (s(x, y))).1 hry
  have hxmem : x ∈ (s(x, y) : Sym2 A).toFinset := by simp
  exact hqr ((hqedge.2 x hxmem).symm.trans (hredge.2 x hxmem))

private theorem exists_pair_dist_eq_diam {X : Type*} [MetricSpace X] [DecidableEq X]
    (A : Finset X) (hA : 2 ≤ A.card) :
    ∃ x y : A, dist (x : X) y = Metric.diam (A : Set X) := by
  classical
  let D : Finset ℝ := Finset.univ.image fun p : A × A => dist (p.1 : X) p.2
  have hD : D.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact ⟨dist (⟨x, hx⟩ : A) (⟨x, hx⟩ : A), Finset.mem_image.mpr
      ⟨(⟨x, hx⟩, ⟨x, hx⟩), Finset.mem_univ _, rfl⟩⟩
  let M := D.max' hD
  have hMnonneg : 0 ≤ M := by
    change 0 ≤ D.max' hD
    obtain ⟨p, hp⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
    rw [← hp.2]
    exact dist_nonneg
  have hdiam_le : Metric.diam (A : Set X) ≤ M := by
    apply Metric.diam_le_of_forall_dist_le hMnonneg
    intro x hx y hy
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), Finset.mem_univ _, rfl⟩
  have hM_le : M ≤ Metric.diam (A : Set X) := by
    apply Finset.max'_le
    intro d hd
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hd
    exact Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) p.1.property p.2.property
  have heq : Metric.diam (A : Set X) = M := le_antisymm hdiam_le hM_le
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (Finset.max'_mem D hD)
  exact ⟨p.1, p.2, hp.trans heq.symm⟩

private theorem strict_diameter_quotient_card_ge_two {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))] :
    2 ≤ Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  obtain ⟨xD, yD, hdist⟩ := exists_pair_dist_eq_diam A hA
  let S := ultrametricStrictThresholdSetoid A hUltra (Metric.diam (A : Set X)) hDpos
  have hne : Nonempty (Quotient S) := ⟨Quotient.mk S xD⟩
  have hpos : 0 < Fintype.card (Quotient S) := Fintype.card_pos_iff.mpr hne
  have hneOne : Fintype.card (Quotient S) ≠ 1 := by
    intro hone
    have hsub : Subsingleton (Quotient S) := by
      rcases Fintype.card_eq_one_iff_nonempty_unique.mp hone with ⟨u⟩
      exact ⟨fun a b => (u.uniq a).trans (u.uniq b).symm⟩
    have hquot : Quotient.mk S xD = Quotient.mk S yD := Subsingleton.elim _ _
    have hrel := Quotient.exact hquot
    change dist (xD : X) yD < Metric.diam (A : Set X) at hrel
    rw [hdist] at hrel
    exact (lt_irrefl _) hrel
  have hcard : 2 ≤ Fintype.card (Quotient S) := by omega
  simpa [S] using hcard

private theorem strictDiameterBlock_card_lt {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) :
    (strictDiameterBlock A hUltra hDpos q).card < A.card := by
  classical
  let S := ultrametricStrictThresholdSetoid A hUltra (Metric.diam (A : Set X)) hDpos
  let Q := Quotient S
  have hQ : 2 ≤ Fintype.card Q := by
    simpa [Q, S] using strict_diameter_quotient_card_ge_two A hUltra hA hDpos
  have hlabels : 1 < (Finset.univ : Finset Q).card := by
    simpa using (show 1 < Fintype.card Q by omega)
  obtain ⟨q₁, q₂, -, -, hne⟩ :=
    (Finset.one_lt_card_iff (s := (Finset.univ : Finset Q))).mp hlabels
  let q' := if q = q₁ then q₂ else q₁
  have hq' : q' ≠ q := by
    by_cases h : q = q₁
    · simp [q', h, hne.symm]
    · simp [q', h, Ne.symm h]
  obtain ⟨y, hy⟩ := Quotient.exists_rep q'
  have hyNot : y ∉ strictDiameterBlock A hUltra hDpos q := by
    intro hyq
    have hclass := (mem_strictDiameterBlock A hUltra hDpos q y).1 hyq
    exact hq' (hy.symm.trans hclass)
  have hproper : strictDiameterBlock A hUltra hDpos q ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have : y ∈ strictDiameterBlock A hUltra hDpos q := by rw [heq]; exact Finset.mem_univ _
    exact hyNot this
  have hcard := Finset.card_lt_card hproper
  simpa [Fintype.card_coe] using hcard

private theorem exists_rooted_parent_factor_eq_diam_of_card_eq_one {X : Type*}
    [MetricSpace X] [DecidableEq X] (A : Finset X) (hA : A.card = 1) :
    ∃ r : A, ∃ p : A → A,
      p r = r ∧ (∀ x, ∃ n, p^[n] x = r) ∧
      ∏ x : A, Metric.diam (if x = r then (A : Set X)
        else insert (p x : X) ((↑) '' {y : A | ∃ n, p^[n] y = x})) =
        Metric.diam (A : Set X) ∧
      ∏ x ∈ Finset.univ.erase r,
        Metric.diam (insert (p x : X) ((↑) '' {y : A | ∃ n, p^[n] y = x})) = 1 := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA
  have haA : a ∈ A := by rw [ha]; simp
  let r : A := ⟨a, haA⟩
  have huniq : ∀ x : A, x = r := by
    intro x
    apply Subtype.ext
    have hx : (x : X) = a := by simpa [ha] using x.property
    exact hx
  have huniv : (Finset.univ : Finset A) = {r} := by
    ext x
    simp [huniq x]
  refine ⟨r, fun _ => r, rfl, ?_, ?_, ?_⟩
  · intro x
    exact ⟨0, by simpa using huniq x⟩
  · rw [huniv]
    simp [r]
  · rw [huniv]
    simp

/-- The largest distance in `A` strictly below its diameter. This threshold separates exactly
the maximal strict-diameter classes. -/
private noncomputable def largest_strict_diameter_threshold {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (hA : 2 ≤ A.card) : ℝ := by
  classical
  let D := Metric.diam (A : Set X)
  let distances := (Finset.univ.image fun p : A × A => dist (p.1 : X) p.2).filter (· < D)
  have hDpos : 0 < D := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) hx hy)
  have hnonempty : distances.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨x, hx⟩), Finset.mem_univ _, by simp⟩
    · simpa [D] using hDpos
  exact distances.max' hnonempty

private theorem largest_strict_diameter_threshold_lt {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (hA : 2 ≤ A.card) :
    largest_strict_diameter_threshold A hA < Metric.diam (A : Set X) := by
  classical
  unfold largest_strict_diameter_threshold
  let D := Metric.diam (A : Set X)
  let distances := (Finset.univ.image fun p : A × A => dist (p.1 : X) p.2).filter (· < D)
  have hDpos : 0 < D := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) hx hy)
  have hne : distances.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨x, hx⟩), Finset.mem_univ _, by simp⟩
    · simpa [D] using hDpos
  exact (Finset.mem_filter.mp (Finset.max'_mem distances hne)).2

private theorem largest_strict_diameter_threshold_nonneg {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (hA : 2 ≤ A.card) :
    0 ≤ largest_strict_diameter_threshold A hA := by
  classical
  unfold largest_strict_diameter_threshold
  let D := Metric.diam (A : Set X)
  let distances := (Finset.univ.image fun p : A × A => dist (p.1 : X) p.2).filter (· < D)
  have hDpos : 0 < D := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) hx hy)
  have hne : distances.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨x, hx⟩), Finset.mem_univ _, by simp⟩
    · simpa [D] using hDpos
  have hmem := Finset.mem_filter.mp (Finset.max'_mem distances hne)
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem.1
  rw [← hp]
  exact dist_nonneg

private theorem dist_le_largest_strict_diameter_threshold {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (hA : 2 ≤ A.card) {x y : A}
    (hxy : dist (x : X) y < Metric.diam (A : Set X)) :
    dist (x : X) y ≤ largest_strict_diameter_threshold A hA := by
  classical
  unfold largest_strict_diameter_threshold
  let D := Metric.diam (A : Set X)
  let distances := (Finset.univ.image fun p : A × A => dist (p.1 : X) p.2).filter (· < D)
  have hDpos : 0 < D := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact lt_of_lt_of_le (dist_pos.mpr hab)
      (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) ha hb)
  have hne : distances.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨(⟨a, ha⟩, ⟨a, ha⟩), Finset.mem_univ _, by simp⟩
    · simpa [D] using hDpos
  apply Finset.le_max' distances (dist (x : X) y)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩, hxy⟩

private theorem strict_diameter_relation_iff_le_largest {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (hA : 2 ≤ A.card) (x y : A) :
    dist (x : X) y < Metric.diam (A : Set X) ↔
      dist (x : X) y ≤ largest_strict_diameter_threshold A hA := by
  constructor
  · exact dist_le_largest_strict_diameter_threshold A hA
  · intro h
    exact lt_of_le_of_lt h (largest_strict_diameter_threshold_lt A hA)

private theorem iterate_reaches_nonroot_iff {α : Type*} {pLocal pGlobal : α → α}
    (isRoot : α → Prop) (globalRoot : α) (hGlobalRoot : isRoot globalRoot)
    (hLocalRoot : ∀ x, isRoot x → pLocal x = x)
    (hGlobalAtRoot : ∀ x, isRoot x → pGlobal x = globalRoot)
    (hGlobalFixed : pGlobal globalRoot = globalRoot)
    (hGlobalLocal : ∀ x, ¬ isRoot x → pGlobal x = pLocal x)
    (x y : α) (hy : ¬ isRoot y) :
    (∃ n, pGlobal^[n] x = y) ↔ ∃ n, pLocal^[n] x = y := by
  have hiter : ∀ n x, pGlobal^[n] x = y ↔ pLocal^[n] x = y := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      by_cases hx : isRoot x
      · rw [hGlobalAtRoot x hx, hLocalRoot x hx,
          Function.iterate_fixed hGlobalFixed, Function.iterate_fixed (hLocalRoot x hx)]
        have hxy : x ≠ y := fun h => hy (h ▸ hx)
        have hgy : globalRoot ≠ y := fun h => hy (h ▸ hGlobalRoot)
        simp [hxy, hgy]
      · rw [hGlobalLocal x hx]
        exact ih (pLocal x)
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (hiter n x).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (hiter n x).mpr hn⟩

private noncomputable def gluedBlockParent {α β : Type*} [DecidableEq α] [DecidableEq β]
    (cls : α → β) (q₀ : β) (root : β → α) (parent : β → α → α) : α → α :=
  fun x => if cls x = q₀ then parent q₀ x
    else if x = root (cls x) then root q₀
    else parent (cls x) x

private theorem gluedBlockParent_reaches_root {α β : Type*} [DecidableEq α] [DecidableEq β]
    (cls : α → β) (q₀ : β) (root : β → α)
    (hrootClass : ∀ q, cls (root q) = q) (parent : β → α → α)
    (hparentClass : ∀ q x, cls x = q → cls (parent q x) = q)
    (hreach : ∀ q x, cls x = q → ∃ n, (parent q)^[n] x = root q) :
    ∀ x, ∃ n, (gluedBlockParent cls q₀ root parent)^[n] x = root q₀ := by
  have hrec : ∀ n q x, cls x = q → (parent q)^[n] x = root q →
      ∃ m, (gluedBlockParent cls q₀ root parent)^[m] x = root q₀ := by
    intro n
    induction n with
    | zero =>
      intro q x hcx hx
      have hxroot : x = root q := by simpa using hx
      subst x
      by_cases hq : q = q₀
      · subst q
        exact ⟨0, rfl⟩
      · refine ⟨1, ?_⟩
        have hstep : gluedBlockParent cls q₀ root parent (root q) = root q₀ := by
          simp [gluedBlockParent, hrootClass q, hq]
        rw [Function.iterate_succ_apply, hstep]
        rfl
    | succ n ih =>
      intro q x hcx hx
      by_cases hxroot : x = root q
      · subst x
        by_cases hq : q = q₀
        · subst q
          exact ⟨0, rfl⟩
        · refine ⟨1, ?_⟩
          have hstep : gluedBlockParent cls q₀ root parent (root q) = root q₀ := by
            simp [gluedBlockParent, hrootClass q, hq]
          rw [Function.iterate_succ_apply, hstep]
          rfl
      · have hstep : gluedBlockParent cls q₀ root parent x = parent q x := by
          by_cases hq : q = q₀
          · subst q
            simp [gluedBlockParent, hq]
          · simp [gluedBlockParent, hcx, hq, hxroot]
        have htail : (parent q)^[n] (parent q x) = root q := by
          simpa [Function.iterate_succ_apply] using hx
        have htailClass : cls (parent q x) = q := hparentClass q x hcx
        obtain ⟨m, hm⟩ := ih q (parent q x) htailClass htail
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply, hstep]
        exact hm
  intro x
  exact hrec (Classical.choose (hreach (cls x) x rfl)) (cls x) x rfl
    (Classical.choose_spec (hreach (cls x) x rfl))

private theorem gluedBlockParent_root_descendant_iff {α β : Type*} [DecidableEq α]
    [DecidableEq β] (cls : α → β) (q₀ : β) (root : β → α)
    (hrootClass : ∀ q, cls (root q) = q) (parent : β → α → α)
    (hparentClass : ∀ q x, cls x = q → cls (parent q x) = q)
    (hreach : ∀ q x, cls x = q → ∃ n, (parent q)^[n] x = root q)
    (q : β) (hq : q ≠ q₀) (x : α) :
    (∃ n, (gluedBlockParent cls q₀ root parent)^[n] x = root q) ↔ cls x = q := by
  constructor
  · rintro ⟨n, hn⟩
    have hback : ∀ n x,
        (gluedBlockParent cls q₀ root parent)^[n] x = root q → cls x = q := by
      intro n
      induction n with
      | zero =>
        intro x hx
        have hx' : x = root q := by simpa using hx
        rw [hx', hrootClass]
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply] at hx
        have hnext : cls ((gluedBlockParent cls q₀ root parent) x) = q :=
          ih _ hx
        have hstep : ∀ y, cls (gluedBlockParent cls q₀ root parent y) = q → cls y = q := by
          intro y hy
          by_cases hcy : cls y = q₀
          · have hcy' : cls (gluedBlockParent cls q₀ root parent y) = q₀ := by
              unfold gluedBlockParent
              rw [ite_eq_left hcy]
              exact hparentClass q₀ y hcy
            exact (hq (hy.symm.trans hcy')).elim
          · by_cases hrootY : y = root (cls y)
            · have hcy' : cls (gluedBlockParent cls q₀ root parent y) = q₀ := by
                unfold gluedBlockParent
                rw [ite_eq_right hcy, ite_eq_left hrootY]
                exact hrootClass q₀
              exact (hq (hy.symm.trans hcy')).elim
            · have hsame : cls (gluedBlockParent cls q₀ root parent y) = cls y := by
                unfold gluedBlockParent
                rw [ite_eq_right hcy, ite_eq_right hrootY]
                exact hparentClass (cls y) y rfl
              exact hsame.symm.trans hy
        exact hstep x hnext
    exact hback n x hn
  · intro hcx
    have hrec : ∀ n x, cls x = q → (parent q)^[n] x = root q →
        ∃ m, (gluedBlockParent cls q₀ root parent)^[m] x = root q := by
      intro n
      induction n with
      | zero =>
        intro x hcx hx
        have hx' : x = root q := by simpa using hx
        subst x
        exact ⟨0, rfl⟩
      | succ n ih =>
        intro x hcx hx
        rw [Function.iterate_succ_apply] at hx
        by_cases hxroot : x = root q
        · subst x
          exact ⟨0, rfl⟩
        · have hstep : gluedBlockParent cls q₀ root parent x = parent q x := by
            simp [gluedBlockParent, hcx, hq, hxroot]
          obtain ⟨m, hm⟩ := ih (parent q x) (hparentClass q x hcx) hx
          refine ⟨m + 1, ?_⟩
          rw [Function.iterate_succ_apply, hstep]
          exact hm
    obtain ⟨n, hn⟩ := hreach q x hcx
    exact hrec n x hcx hn

private theorem gluedBlockParent_iterate_eq_local {α β : Type*} [DecidableEq α]
    [DecidableEq β] (cls : α → β) (q₀ : β) (root : β → α)
    (parent : β → α → α)
    (hparentClass : ∀ q x, cls x = q → cls (parent q x) = q)
    (q : β) (x : α) (hcx : cls x = q) (n : ℕ)
    (havoid : ∀ j ≤ n, (parent q)^[j] x ≠ root q) :
    (gluedBlockParent cls q₀ root parent)^[n] x = (parent q)^[n] x := by
  induction n generalizing q x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hxroot : x ≠ root q := by
      intro h
      exact havoid 0 (by omega) (by simpa using h)
    have hstep : gluedBlockParent cls q₀ root parent x = parent q x := by
      by_cases hq : q = q₀
      · subst q
        simp [gluedBlockParent, hq]
      · simp [gluedBlockParent, hcx, hq, hxroot]
    rw [hstep]
    apply ih
    · exact hparentClass q x hcx
    · intro j hj
      apply havoid (j + 1) (by omega)

private theorem gluedBlockParent_descendant_iff {α β : Type*} [DecidableEq α]
    [DecidableEq β] (cls : α → β) (q₀ : β) (root : β → α)
    (hrootClass : ∀ q, cls (root q) = q) (parent : β → α → α)
    (hparentClass : ∀ q x, cls x = q → cls (parent q x) = q)
    (hparentRoot : ∀ q, parent q (root q) = root q)
    (q : β) (z : α) (hz : cls z = q) (hzroot : z ≠ root q) (x : α) :
    (∃ n, (gluedBlockParent cls q₀ root parent)^[n] x = z) ↔
      cls x = q ∧ ∃ n, (parent q)^[n] x = z := by
  constructor
  · rintro ⟨n, hn⟩
    have hforward : ∀ n x,
        (gluedBlockParent cls q₀ root parent)^[n] x = z →
          cls x = q ∧ (parent q)^[n] x = z := by
      intro n
      induction n with
      | zero =>
        intro x hx
        have hx' : x = z := by simpa using hx
        subst x
        exact ⟨hz, by simp⟩
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply] at hx
        obtain ⟨hclass, hlocal⟩ := ih _ hx
        by_cases hq₀ : cls x = q₀
        · have hnextClass := hparentClass q₀ x hq₀
          have hstep : gluedBlockParent cls q₀ root parent x = parent q₀ x := by
            simp [gluedBlockParent, hq₀]
          have hclass' : cls (parent q₀ x) = q := by
            simpa [hstep] using hclass
          have hq : q = q₀ := hclass'.symm.trans hnextClass
          have hlocal' : (parent q₀)^[n + 1] x = z := by
            rw [hq, hstep] at hlocal
            rw [Function.iterate_succ_apply]
            exact hlocal
          exact ⟨hq₀.trans hq.symm, by simpa [hq] using hlocal'⟩
        · by_cases hxroot : x = root (cls x)
          · have hstep : gluedBlockParent cls q₀ root parent x = root q₀ := by
              unfold gluedBlockParent
              rw [ite_eq_right hq₀, ite_eq_left hxroot]
            have hclass' : cls (root q₀) = q := by simpa [hstep] using hclass
            have hq : q = q₀ := hclass'.symm.trans (hrootClass q₀)
            have hlocal' : (parent q₀)^[n] (root q₀) = z := by
              rw [hq, hstep] at hlocal
              exact hlocal
            rw [Function.iterate_fixed (hparentRoot q₀) n] at hlocal'
            have hbad : z = root q := by simpa [hq] using hlocal'.symm
            exact (hzroot hbad).elim
          · have hstep : gluedBlockParent cls q₀ root parent x =
                parent (cls x) x := by
              simp [gluedBlockParent, hq₀, hxroot]
            have hnextClass := hparentClass (cls x) x rfl
            have hclass' : cls (parent (cls x) x) = q := by
              simpa [hstep] using hclass
            have hcx : cls x = q := hnextClass.symm.trans hclass'
            have hlocal' : (parent q)^[n + 1] x = z := by
              rw [Function.iterate_succ_apply]
              rw [hstep] at hlocal
              simpa [hcx] using hlocal
            exact ⟨hcx, hlocal'⟩
    exact ⟨(hforward n x hn).1, n, (hforward n x hn).2⟩
  rintro ⟨hcx, ⟨n, hn⟩⟩
  have havoid : ∀ j ≤ n, (parent q)^[j] x ≠ root q := by
    intro j hj hhit
    have hfinal : (parent q)^[n] x = root q := by
      have hnj : n - j + j = n := Nat.sub_add_cancel hj
      calc
        _ = (parent q)^[(n - j) + j] x := by rw [hnj]
        _ = (parent q)^[n - j] ((parent q)^[j] x) :=
          Function.iterate_add_apply (parent q) (n - j) j x
        _ = (parent q)^[n - j] (root q) := by rw [hhit]
        _ = root q := Function.iterate_fixed (hparentRoot q) _
    exact hzroot (hn.symm.trans hfinal)
  refine ⟨n, ?_⟩
  rw [gluedBlockParent_iterate_eq_local cls q₀ root parent hparentClass
    q x hcx n havoid]
  exact hn

private theorem gluedBlockParent_nonroot_factor_set_eq {α β X : Type*}
    [DecidableEq α] [DecidableEq β] (val : α → X)
    (cls : α → β) (q₀ : β) (root : β → α)
    (hrootClass : ∀ q, cls (root q) = q) (parent : β → α → α)
    (hparentClass : ∀ q x, cls x = q → cls (parent q x) = q)
    (hparentRoot : ∀ q, parent q (root q) = root q)
    (q : β) (x : α) (hcx : cls x = q) (hxroot : x ≠ root q) :
    insert (val (gluedBlockParent cls q₀ root parent x))
        (val '' {y : α | ∃ n, (gluedBlockParent cls q₀ root parent)^[n] y = x}) =
      insert (val (parent q x))
        (val '' {y : α | cls y = q ∧ ∃ n, (parent q)^[n] y = x}) := by
  have hstep : gluedBlockParent cls q₀ root parent x = parent q x := by
    by_cases hxclass : cls x = q₀
    · have hq : q = q₀ := hcx.symm.trans hxclass
      subst q
      simp [gluedBlockParent, hxclass]
    · have hxroot' : x ≠ root (cls x) := by
        intro h
        exact hxroot (by simpa [hcx] using h)
      unfold gluedBlockParent
      rw [ite_eq_right hxclass, ite_eq_right hxroot']
      simp only [hcx]
  have hdesc : val '' {y : α | ∃ n,
      (gluedBlockParent cls q₀ root parent)^[n] y = x} =
      val '' {y : α | cls y = q ∧ ∃ n, (parent q)^[n] y = x} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨n, hn⟩, rfl⟩
      exact ⟨y, (gluedBlockParent_descendant_iff cls q₀ root hrootClass parent
        hparentClass hparentRoot q x hcx hxroot y).mp ⟨n, hn⟩, rfl⟩
    · rintro ⟨y, ⟨hyq, n, hn⟩, rfl⟩
      exact ⟨y, (gluedBlockParent_descendant_iff cls q₀ root hrootClass parent
        hparentClass hparentRoot q x hcx hxroot y).mpr ⟨hyq, n, hn⟩, rfl⟩
  rw [hstep, hdesc]

private theorem dist_eq_diam_of_strict_classes_ne {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {S : Setoid A}
    (hS : ∀ x y : A, S.r x y ↔ dist (x : X) y < Metric.diam (A : Set X))
    (x y : A) (hxy : Quotient.mk S x ≠ Quotient.mk S y) :
    dist (x : X) y = Metric.diam (A : Set X) := by
  have hnot : ¬ dist (x : X) y < Metric.diam (A : Set X) := by
    intro hlt
    apply hxy
    exact Quotient.sound ((hS x y).mpr hlt)
  have hle := Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded)
    x.property y.property
  exact le_antisymm hle (le_of_not_gt hnot)

private theorem diam_insert_root_eq_of_dist {X α : Type*} [MetricSpace X] [Fintype α]
    {A : Finset X} (val : α → X) (hval : ∀ x, val x ∈ A)
    (r₀ r : α) (s : Set α) (hr : r ∈ s)
    (hD : dist (val r₀) (val r) = Metric.diam (A : Set X)) :
    Metric.diam (insert (val r₀) (val '' s)) = Metric.diam (A : Set X) := by
  apply le_antisymm
  · apply Metric.diam_mono
      (s := insert (val r₀) (val '' s)) (t := (A : Set X)) ?_
      A.finite_toSet.isBounded
    intro x hx
    rcases Set.mem_insert_iff.mp hx with h | ⟨y, hy, rfl⟩
    · rw [h]
      exact hval r₀
    · exact hval y
  · rw [← hD]
    apply Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩

private theorem gluedBlockParent_root_factor_eq_diam {X α β : Type*}
    [MetricSpace X] [Fintype α] [DecidableEq α] [DecidableEq β]
    {A : Finset X} (val : α → X) (hval : ∀ x, val x ∈ A)
    (cls : α → β) (q₀ : β) (root : β → α)
    (hrootClass : ∀ q, cls (root q) = q) (parent : β → α → α)
    (hparentClass : ∀ q x, cls x = q → cls (parent q x) = q)
    (hreach : ∀ q x, cls x = q → ∃ n, (parent q)^[n] x = root q)
    (q : β) (hq : q ≠ q₀)
    (hD : dist (val (root q₀)) (val (root q)) = Metric.diam (A : Set X)) :
    Metric.diam (insert (val (gluedBlockParent cls q₀ root parent (root q)))
      (val '' {y : α | ∃ n, (gluedBlockParent cls q₀ root parent)^[n] y = root q})) =
        Metric.diam (A : Set X) := by
  have hstep : gluedBlockParent cls q₀ root parent (root q) = root q₀ := by
    simp [gluedBlockParent, hrootClass q, hq]
  have hdesc : {y : α | ∃ n,
      (gluedBlockParent cls q₀ root parent)^[n] y = root q} = {y | cls y = q} := by
    ext y
    exact gluedBlockParent_root_descendant_iff cls q₀ root hrootClass parent
      hparentClass hreach q hq y
  rw [hstep, hdesc]
  exact diam_insert_root_eq_of_dist val hval (root q₀) (root q)
    {y | cls y = q} (by simp [hrootClass q]) hD

private theorem prod_fiber_roots {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [DecidableEq α] (cls : α → β) (root : β → α)
    (hroot : ∀ q, cls (root q) = q) (D : ℝ) (g : β → α → ℝ) (f : α → ℝ)
    (hfac : ∀ x, f x = if x = root (cls x) then D else g (cls x) x) :
    ∏ x : α, f x = D ^ Fintype.card β *
      ∏ q : β, ∏ x ∈ (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q),
        g q x := by
  classical
  calc
    ∏ x : α, f x = ∏ q : β, ∏ x ∈ Finset.univ.filter (fun x : α => cls x = q), f x := by
      symm
      exact Finset.prod_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ) (g := cls)
        (fun _ _ => Finset.mem_univ _) f
    _ = ∏ q : β, (D * ∏ x ∈
          (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q), g q x) := by
      apply Finset.prod_congr rfl
      intro q hq
      let Fq := Finset.univ.filter fun x : α => cls x = q
      have hr : root q ∈ Fq := by simp [Fq, hroot q]
      have hErase : Fq.erase (root q) =
          Finset.univ.filter (fun x : α => cls x = q ∧ x ≠ root q) := by
        ext x
        simp [Fq, and_comm]
      have hFiber : (∏ x ∈ Fq, f x) = D * ∏ x ∈
          (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q), g q x := by
        rw [show (∏ x ∈ Fq, f x) = ∏ x ∈ Fq,
          (if x = root q then D else g q x) by
          apply Finset.prod_congr rfl
          intro x hx
          rw [hfac x]
          simp [Finset.mem_filter.mp hx |>.2]]
        calc
          _ = (∏ x ∈ Fq.erase (root q), (if x = root q then D else g q x)) * D := by
            rw [← Finset.prod_erase_mul Fq (fun x => if x = root q then D else g q x) hr]
            simp
          _ = D * ∏ x ∈ (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q), g q x := by
            rw [hErase]
            have hcond : (∏ x ∈
                (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q),
                (if x = root q then D else g q x)) =
                ∏ x ∈ (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q), g q x := by
              apply Finset.prod_congr rfl
              intro x hx
              simp [Finset.mem_filter.mp hx |>.2.2]
            rw [hcond]
            ac_rfl
      exact hFiber
    _ = D ^ Fintype.card β * ∏ q : β, ∏ x ∈
          (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q), g q x := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]


private theorem gluedBlockParent_sweep_factor_product_eq {X α β : Type*}
    [MetricSpace X] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Finset X} (val : α → X) (hval : ∀ x, val x ∈ A)
    (cls : α → β) (q₀ : β) (root : β → α)
    (hrootClass : ∀ q, cls (root q) = q) (parent : β → α → α)
    (hparentClass : ∀ q x, cls x = q → cls (parent q x) = q)
    (hparentRoot : ∀ q, parent q (root q) = root q)
    (hreach : ∀ q x, cls x = q → ∃ n, (parent q)^[n] x = root q)
    (hcross : ∀ q, q ≠ q₀ →
      dist (val (root q₀)) (val (root q)) = Metric.diam (A : Set X)) :
    ∏ x : α, (if x = root q₀ then Metric.diam (A : Set X) else
      Metric.diam (insert (val (gluedBlockParent cls q₀ root parent x))
        (val '' {y : α | ∃ n, (gluedBlockParent cls q₀ root parent)^[n] y = x}))) =
      Metric.diam (A : Set X) ^ Fintype.card β *
        ∏ q : β, ∏ x ∈ (Finset.univ.filter fun x : α => cls x = q ∧ x ≠ root q),
          Metric.diam (insert (val (parent q x))
            (val '' {y : α | cls y = q ∧ ∃ n, (parent q)^[n] y = x})) := by
  classical
  let D := Metric.diam (A : Set X)
  let f : α → ℝ := fun x => if x = root q₀ then D else
    Metric.diam (insert (val (gluedBlockParent cls q₀ root parent x))
      (val '' {y : α | ∃ n, (gluedBlockParent cls q₀ root parent)^[n] y = x}))
  let g : β → α → ℝ := fun q x => Metric.diam (insert (val (parent q x))
    (val '' {y : α | cls y = q ∧ ∃ n, (parent q)^[n] y = x}))
  have hfac : ∀ x, f x = if x = root (cls x) then D else g (cls x) x := by
    intro x
    by_cases hxroot : x = root (cls x)
    · by_cases hq : cls x = q₀
      · have hx : x = root q₀ := by simpa [hq] using hxroot
        change (if x = root q₀ then D else _) =
          (if x = root (cls x) then D else _)
        rw [ite_eq_left hx, ite_eq_left hxroot]
      · have hx0 : x ≠ root q₀ := by
          intro hx
          apply hq
          rw [hx, hrootClass q₀]
        have hfacx : Metric.diam (insert (val (gluedBlockParent cls q₀ root parent x))
            (val '' {y : α | ∃ n,
              (gluedBlockParent cls q₀ root parent)^[n] y = x})) = D := by
          have hrootx : x = root (cls x) := hxroot
          rw [hrootx]
          exact gluedBlockParent_root_factor_eq_diam val hval cls q₀ root hrootClass
            parent hparentClass hreach (cls x) hq (hcross (cls x) hq)
        change (if x = root q₀ then D else _) =
          (if x = root (cls x) then D else _)
        rw [ite_eq_right hx0, ite_eq_left hxroot]
        exact hfacx
    · have hx0 : x ≠ root q₀ := by
        intro hx
        apply hxroot
        have hcx : cls x = q₀ := by rw [hx, hrootClass]
        calc
          x = root q₀ := hx
          _ = root (cls x) := by rw [hcx]
      have hset := gluedBlockParent_nonroot_factor_set_eq val cls q₀ root hrootClass
        parent hparentClass hparentRoot (cls x) x rfl hxroot
      change (if x = root q₀ then D else _) =
        (if x = root (cls x) then D else _)
      rw [ite_eq_right hx0, ite_eq_right hxroot]
      rw [hset]
  have hprod := prod_fiber_roots cls root hrootClass D g f hfac
  simpa only [f, g, D] using hprod

private theorem iterate_coe_parent_eq {α : Type*} (P : α → Prop)
    [DecidablePred P] (p : {x : α // P x} → {x : α // P x}) (pA : α → α)
    (hp : ∀ x : {x : α // P x}, pA x = (p x : α)) :
    ∀ n (x : {x : α // P x}),
      pA^[n] (x : α) = ((p^[n] x : {x : α // P x}) : α) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [hp x, ih (p x)]

private theorem subtype_descendants_eq_ambient {α : Type*} (P : α → Prop)
    [DecidablePred P] (p : {x : α // P x} → {x : α // P x}) (pA : α → α)
    (hp : ∀ x : {x : α // P x}, pA x = (p x : α)) (x : {x : α // P x}) :
    {y : α | P y ∧ ∃ n, pA^[n] y = (x : α)} =
      Subtype.val '' {y : {x : α // P x} | ∃ n, p^[n] y = x} := by
  ext y
  constructor
  · rintro ⟨hy, n, hn⟩
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    refine ⟨n, ?_⟩
    apply Subtype.val_injective
    exact (iterate_coe_parent_eq P p pA hp n ⟨y, hy⟩).symm.trans hn
  · rintro ⟨z, ⟨n, hn⟩, rfl⟩
    refine ⟨z.property, n, ?_⟩
    exact (iterate_coe_parent_eq P p pA hp n z).trans (congrArg Subtype.val hn)

private theorem subtype_parent_factor_eq_ambient {X α : Type*} (val : α → X)
    (P : α → Prop) [DecidablePred P] (p : {x : α // P x} → {x : α // P x})
    (pA : α → α) (hp : ∀ x : {x : α // P x}, pA x = (p x : α))
    (x : {x : α // P x}) :
    insert (val (pA (x : α)))
        (val '' {y : α | P y ∧ ∃ n, pA^[n] y = (x : α)}) =
      insert (val (p x))
        ((fun y : {x : α // P x} => val y) ''
          {y : {x : α // P x} | ∃ n, p^[n] y = x}) := by
  rw [hp x, subtype_descendants_eq_ambient P p pA hp x]
  simp only [Set.image_image]

private theorem prod_subtype_parent_factor_eq_ambient {X α β : Type*}
    [MetricSpace X] [Fintype α] [DecidableEq α] [DecidableEq β]
    (val : α → X) (cls : α → β) (q : β) (root : β → α)
    (P : α → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ cls x = q)
    (rootB : {x : α // P x}) (hrootB : (rootB : α) = root q)
    [Fintype {x : α // P x}]
    (p : {x : α // P x} → {x : α // P x})
    (pA : α → α)
    (hp : ∀ x : {x : α // P x}, pA (x : α) = (p x : α)) :
    ∏ x ∈ Finset.univ.erase rootB,
      Metric.diam (insert (val (p x))
        ((fun y : {x : α // P x} => val y) ''
          {y : {x : α // P x} | ∃ n, p^[n] y = x})) =
    ∏ x ∈ Finset.univ.filter (fun x : α => cls x = q ∧ x ≠ root q),
      Metric.diam (insert (val (pA x))
        (val '' {y : α | cls y = q ∧ ∃ n, pA^[n] y = x})) := by
  classical
  refine Finset.prod_bij (s := Finset.univ.erase rootB)
    (t := Finset.univ.filter (fun x : α => cls x = q ∧ x ≠ root q))
    (f := fun x : {x : α // P x} => Metric.diam (insert (val (p x))
      ((fun y : {x : α // P x} => val y) ''
        {y : {x : α // P x} | ∃ n, p^[n] y = x})))
    (g := fun x : α => Metric.diam (insert (val (pA x))
      (val '' {y : α | cls y = q ∧ ∃ n, pA^[n] y = x})))
    (fun x _ => (x : α)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hP x).mp x.property, ?_⟩
    intro h
    apply (Finset.mem_erase.mp hx).1
    apply Subtype.ext
    exact h.trans hrootB.symm
  · intro x hx y hy hxy
    exact Subtype.ext hxy
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨-, ⟨hyq, hyroot⟩⟩
    refine ⟨⟨y, (hP y).mpr hyq⟩, ?_, rfl⟩
    simp only [Finset.mem_erase, Finset.mem_univ]
    refine ⟨?_, trivial⟩
    intro h
    apply hyroot
    calc
      y = (⟨y, hyq⟩ : {x : α // cls x = q}) := rfl
      _ = (rootB : α) := congrArg Subtype.val h
      _ = root q := hrootB
  · intro x hx
    have hfac := subtype_parent_factor_eq_ambient val P p pA hp x
    have hset : ({y : α | P y ∧ ∃ n, pA^[n] y = (x : α)} : Set α) =
        {y : α | cls y = q ∧ ∃ n, pA^[n] y = (x : α)} := by
      ext y
      simp only [Set.mem_ofPred_eq, hP y]
    rw [hset] at hfac
    exact (congrArg Metric.diam hfac).symm


private theorem reachable_in_induce_of_walk {V : Type*} (H T : SimpleGraph V)
    (P : V → Prop) [DecidablePred P]
    (hEdge : ∀ ⦃x y⦄, H.Adj x y → T.Adj x y)
    (hBlock : ∀ ⦃x y⦄, H.Adj x y → (P x ↔ P y))
    {x y : V} (w : H.Walk x y) (hx : P x) (hy : P y) :
    (T.induce {x | P x}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z huv tail ih =>
    have hv : P v := (hBlock huv).mp hx
    have hAdj : (T.induce {x | P x}).Adj ⟨u, hx⟩ ⟨v, hv⟩ := by
      simpa using hEdge huv
    exact (SimpleGraph.Adj.reachable hAdj).trans (ih hv hy)


private theorem exists_two_class_union_partition {α : Type*} [Fintype α] [DecidableEq α]
    (S : Setoid α) [Fintype (Quotient S)] [DecidableEq (Quotient S)]
    (hcard : 2 ≤ Fintype.card (Quotient S)) :
    ∃ P Q : Finset α,
      P ∪ Q = Finset.univ ∧ Disjoint P Q ∧ P.Nonempty ∧ Q.Nonempty ∧
      (∀ x y : α, S.r x y → (x ∈ P ↔ y ∈ P)) ∧
      (∀ x y : α, S.r x y → (x ∈ Q ↔ y ∈ Q)) := by
  classical
  have hlabelsCard : 1 < (Finset.univ : Finset (Quotient S)).card := by
    simpa using (by omega : 1 < Fintype.card (Quotient S))
  obtain ⟨a, b, ha, hb, hab⟩ :=
    (Finset.one_lt_card_iff (s := (Finset.univ : Finset (Quotient S)))).mp hlabelsCard
  let q : α → Quotient S := Quotient.mk S
  let P : Finset α := Finset.univ.filter (fun x => q x = a)
  let Q : Finset α := Finset.univ \ P
  have hcover : P ∪ Q = Finset.univ := by
    ext x
    simp [Q]
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    exact (Finset.mem_sdiff.mp hxQ).2 hxP
  have hP : P.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective a
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hQ : Q.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective b
    refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hxP
    exact hab (hx.symm.trans (Finset.mem_filter.mp hxP).2).symm
  have hPsat : ∀ x y : α, S.r x y → (x ∈ P ↔ y ∈ P) := by
    intro x y hxy
    have hqxy : q x = q y := Quotient.sound hxy
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hqxy]
  have hQsat : ∀ x y : α, S.r x y → (x ∈ Q ↔ y ∈ Q) := by
    intro x y hxy
    have hPs := hPsat x y hxy
    simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hPs]
  exact ⟨P, Q, hcover, hPQ, hP, hQ, hPsat, hQsat⟩

private theorem combine_nested_two_partitions {α : Type*} [Fintype α] [DecidableEq α]
    (B C : Finset α) (hcover : B ∪ C = Finset.univ) (hBC : Disjoint B C)
    (hC : C.Nonempty)
    (U V : Finset B) (hinner : U ∪ V = Finset.univ) (hUV : Disjoint U V)
    (hU : U.Nonempty) (hV : V.Nonempty) :
    ∃ P Q R : Finset α,
      P ∪ Q ∪ R = Finset.univ ∧ Disjoint P Q ∧ Disjoint Q R ∧ Disjoint R P ∧
      P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty := by
  classical
  let P : Finset α := U.image fun x : B => (x : α)
  let Q : Finset α := V.image fun x : B => (x : α)
  let R : Finset α := C
  have hunivImage : (Finset.univ : Finset B).image (fun x : B => (x : α)) = B := by
    ext x
    simp
  have hPQcover : P ∪ Q = B := by
    calc
      P ∪ Q = (U ∪ V).image (fun x : B => (x : α)) := by
        simp [P, Q, Finset.image_union]
      _ = _ := by rw [hinner, hunivImage]
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_image (f := fun x : B => (x : α)) Subtype.val_injective]
    exact hUV
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro x hxQ hxR
    rcases Finset.mem_image.mp hxQ with ⟨y, hy, rfl⟩
    exact (Finset.disjoint_left.mp hBC) y.property hxR
  have hRP : Disjoint R P := by
    apply Finset.disjoint_left.mpr
    intro x hxR hxP
    rcases Finset.mem_image.mp hxP with ⟨y, hy, rfl⟩
    exact (Finset.disjoint_left.mp hBC) y.property hxR
  have hP : P.Nonempty := hU.image _
  have hQ : Q.Nonempty := hV.image _
  have hR : R.Nonempty := hC
  refine ⟨P, Q, R, ?_, hPQ, hQR, hRP, hP, hQ, hR⟩
  rw [hPQcover]
  simpa [R] using hcover

/-- For three subsets covering a finite type, the sum of their three pairwise-union cardinalities
is at least twice the cardinality of the whole type. -/
theorem pairwise_union_card_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    (s₁ s₂ s₃ : Finset Q) (hcover : s₁ ∪ s₂ ∪ s₃ = Finset.univ) :
    2 * (Finset.univ : Finset Q).card ≤
      (s₁ ∪ s₂).card + (s₂ ∪ s₃).card + (s₃ ∪ s₁).card := by
  classical
  let p₁₂ := s₁ ∪ s₂
  let p₂₃ := s₂ ∪ s₃
  let p₃₁ := s₃ ∪ s₁
  have hmem : ∀ x : Q, x ∈ s₁ ∨ x ∈ s₂ ∨ x ∈ s₃ := by
    intro x
    have hx : x ∈ s₁ ∪ s₂ ∪ s₃ := by rw [hcover]; simp
    rcases (Finset.mem_union.mp hx) with hx | hx
    · rcases (Finset.mem_union.mp hx) with h₁ | h₂
      · exact Or.inl h₁
      · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr hx)
  have hcoverP : p₁₂ ∪ p₂₃ = Finset.univ := by
    ext x
    simp only [p₁₂, p₂₃, Finset.mem_union, Finset.mem_univ]
    have hx := hmem x
    tauto
  have hcoverI : (p₁₂ ∩ p₂₃) ∪ p₃₁ = Finset.univ := by
    ext x
    simp only [p₁₂, p₂₃, p₃₁, Finset.mem_union, Finset.mem_inter, Finset.mem_univ]
    have hx := hmem x
    tauto
  have hIE : p₁₂.card + p₂₃.card = (Finset.univ : Finset Q).card + (p₁₂ ∩ p₂₃).card := by
    calc
      p₁₂.card + p₂₃.card = (p₁₂ ∪ p₂₃).card + (p₁₂ ∩ p₂₃).card := by
        rw [Finset.card_union_add_card_inter]
      _ = (Finset.univ : Finset Q).card + (p₁₂ ∩ p₂₃).card := by rw [hcoverP]
  have hrest : (Finset.univ : Finset Q).card ≤ (p₁₂ ∩ p₂₃).card + p₃₁.card := by
    rw [← hcoverI]
    exact Finset.card_union_le _ _
  calc
    2 * (Finset.univ : Finset Q).card ≤
        ((Finset.univ : Finset Q).card + (p₁₂ ∩ p₂₃).card) + p₃₁.card := by omega
    _ = p₁₂.card + p₂₃.card + p₃₁.card := by rw [hIE]
    _ = (s₁ ∪ s₂).card + (s₂ ∪ s₃).card + (s₃ ∪ s₁).card := by rfl

private theorem pairwise_union_adjusted_count_first_singleton {Q : Type*} [Fintype Q]
    [DecidableEq Q] (s₁ s₂ s₃ : Finset Q)
    (hcover : s₁ ∪ s₂ ∪ s₃ = Finset.univ) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty)
    (hcard : 2 ≤ (Finset.univ : Finset Q).card) (h12 : (s₁ ∪ s₂).card = 1) :
    (if (s₁ ∪ s₂).card = 1 then 0 else (s₁ ∪ s₂).card) +
      (if (s₂ ∪ s₃).card = 1 then 0 else (s₂ ∪ s₃).card) +
      (if (s₃ ∪ s₁).card = 1 then 0 else (s₃ ∪ s₁).card) ≥
      2 * (Finset.univ : Finset Q).card := by
  classical
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h12
  rcases h₁ with ⟨x, hx⟩
  rcases h₂ with ⟨y, hy⟩
  have hxq : x = q := by
    have hmem : x ∈ ({q} : Finset Q) := by
      rw [← hq]
      exact Finset.mem_union.mpr (Or.inl hx)
    simpa using hmem
  have hyq : y = q := by
    have hmem : y ∈ ({q} : Finset Q) := by
      rw [← hq]
      exact Finset.mem_union.mpr (Or.inr hy)
    simpa using hmem
  have hq₁ : q ∈ s₁ := by simpa [hxq] using hx
  have hq₂ : q ∈ s₂ := by simpa [hyq] using hy
  have hs₁ : s₁ = {q} := by
    ext z
    constructor
    · intro hz
      have hmem : z ∈ ({q} : Finset Q) := by
        rw [← hq]
        exact Finset.mem_union.mpr (Or.inl hz)
      simpa using hmem
    · intro hz
      have hzq : z = q := by simpa using hz
      simpa [hzq] using hq₁
  have hs₂ : s₂ = {q} := by
    ext z
    constructor
    · intro hz
      have hmem : z ∈ ({q} : Finset Q) := by
        rw [← hq]
        exact Finset.mem_union.mpr (Or.inr hz)
      simpa using hmem
    · intro hz
      have hzq : z = q := by simpa using hz
      simpa [hzq] using hq₂
  have h13 : s₁ ∪ s₃ = Finset.univ := by
    ext z
    constructor
    · intro _
      simp
    · intro _
      have hz : z ∈ s₁ ∪ s₂ ∪ s₃ := by rw [hcover]; simp
      rcases Finset.mem_union.mp hz with h12z | hz3
      · rcases Finset.mem_union.mp h12z with hz1 | hz2
        · exact Finset.mem_union.mpr (Or.inl hz1)
        · rw [hs₂] at hz2
          have hzq : z = q := by simpa using hz2
          subst z
          exact Finset.mem_union.mpr (Or.inl hq₁)
      · exact Finset.mem_union.mpr (Or.inr hz3)
  have h23 : s₂ ∪ s₃ = Finset.univ := by
    ext z
    constructor
    · intro _
      simp
    · intro _
      have hz : z ∈ s₁ ∪ s₂ ∪ s₃ := by rw [hcover]; simp
      rcases Finset.mem_union.mp hz with h12z | hz3
      · rcases Finset.mem_union.mp h12z with hz1 | hz2
        · rw [hs₁] at hz1
          have hzq : z = q := by simpa using hz1
          subst z
          exact Finset.mem_union.mpr (Or.inl hq₂)
        · exact Finset.mem_union.mpr (Or.inl hz2)
      · exact Finset.mem_union.mpr (Or.inr hz3)
  have hcard_ne : (Finset.univ : Finset Q).card ≠ 1 := by omega
  have hcard_ne' : Fintype.card Q ≠ 1 := by simpa using hcard_ne
  simp [h12, h13, h23, Finset.union_comm, hcard_ne']
  omega

/-- With three nonempty parts and at least two classes, replacing a one-class pairwise union by
zero still leaves the sum of the adjusted class counts at least twice the total count. -/
theorem pairwise_union_adjusted_count_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    (s₁ s₂ s₃ : Finset Q) (hcover : s₁ ∪ s₂ ∪ s₃ = Finset.univ)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (h₃ : s₃.Nonempty)
    (hcard : 2 ≤ (Finset.univ : Finset Q).card) :
    (if (s₁ ∪ s₂).card = 1 then 0 else (s₁ ∪ s₂).card) +
      (if (s₂ ∪ s₃).card = 1 then 0 else (s₂ ∪ s₃).card) +
      (if (s₃ ∪ s₁).card = 1 then 0 else (s₃ ∪ s₁).card) ≥
      2 * (Finset.univ : Finset Q).card := by
  classical
  by_cases h12 : (s₁ ∪ s₂).card = 1
  · exact pairwise_union_adjusted_count_first_singleton s₁ s₂ s₃ hcover h₁ h₂ hcard h12
  · by_cases h23 : (s₂ ∪ s₃).card = 1
    · have hcover' : s₂ ∪ s₃ ∪ s₁ = Finset.univ := by
        simpa [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hcover
      have h := pairwise_union_adjusted_count_first_singleton s₂ s₃ s₁ hcover' h₂ h₃ hcard h23
      simpa [add_assoc, add_comm, add_left_comm, Finset.union_assoc, Finset.union_comm,
        Finset.union_left_comm] using h
    · by_cases h31 : (s₃ ∪ s₁).card = 1
      · have hcover' : s₃ ∪ s₁ ∪ s₂ = Finset.univ := by
          simpa [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using hcover
        have h := pairwise_union_adjusted_count_first_singleton s₃ s₁ s₂ hcover' h₃ h₁ hcard h31
        simpa [add_assoc, add_comm, add_left_comm, Finset.union_assoc, Finset.union_comm,
          Finset.union_left_comm] using h
      · have hraw := pairwise_union_card_bound s₁ s₂ s₃ hcover
        have hp12 : 2 ≤ (s₁ ∪ s₂).card := by
          have hp : 0 < (s₁ ∪ s₂).card := Finset.card_pos.mpr h₁.inl
          omega
        have hp23 : 2 ≤ (s₂ ∪ s₃).card := by
          have hp : 0 < (s₂ ∪ s₃).card := Finset.card_pos.mpr h₂.inl
          omega
        have hp31 : 2 ≤ (s₃ ∪ s₁).card := by
          have hp : 0 < (s₃ ∪ s₁).card := Finset.card_pos.mpr h₃.inl
          omega
        simpa [h12, h23, h31] using hraw

/-- Applying the finite class-count inequality to equivalence classes of a finite type. Each
pairwise union is first mapped to the quotient, so its cardinality is its number of classes. -/
theorem pairwise_union_quotient_class_count_bound {α : Type*} [Fintype α] [DecidableEq α]
    (S : Setoid α) [Fintype (Quotient S)] [DecidableEq (Quotient S)]
    (s₁ s₂ s₃ : Finset α) (hcover : s₁ ∪ s₂ ∪ s₃ = Finset.univ)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (h₃ : s₃.Nonempty)
    (hcard : 2 ≤ Fintype.card (Quotient S)) :
    (if ((s₁ ∪ s₂).image (Quotient.mk S)).card = 1 then 0
      else ((s₁ ∪ s₂).image (Quotient.mk S)).card) +
      (if ((s₂ ∪ s₃).image (Quotient.mk S)).card = 1 then 0
        else ((s₂ ∪ s₃).image (Quotient.mk S)).card) +
      (if ((s₃ ∪ s₁).image (Quotient.mk S)).card = 1 then 0
        else ((s₃ ∪ s₁).image (Quotient.mk S)).card) ≥
      2 * Fintype.card (Quotient S) := by
  classical
  let q : α → Quotient S := Quotient.mk S
  have himage : (s₁ ∪ s₂ ∪ s₃).image q = Finset.univ := by
    ext z
    constructor
    · intro _
      simp
    · intro _
      rw [hcover]
      simpa [q] using (Quotient.mk_surjective z)
  have hcoverQ : s₁.image q ∪ s₂.image q ∪ s₃.image q = Finset.univ := by
    simpa [Finset.image_union] using himage
  have h₁Q : (s₁.image q).Nonempty := h₁.image q
  have h₂Q : (s₂.image q).Nonempty := h₂.image q
  have h₃Q : (s₃.image q).Nonempty := h₃.image q
  have hbound := pairwise_union_adjusted_count_bound
    (s₁.image q) (s₂.image q) (s₃.image q) hcoverQ h₁Q h₂Q h₃Q hcard
  simpa [Finset.image_union, q] using hbound

private theorem spanningTree_delete_edge_separates_of_mem_path {V : Type*}
    [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath)
    (e : Sym2 V) (he : e ∈ p.edges) : ¬ (T.deleteEdges {e}).Reachable u v := by
  induction e using Sym2.ind with
  | h a b =>
    intro hreach
    obtain ⟨q, hqe⟩ := (T.reachable_deleteEdges_iff_exists_walk).mp hreach
    have hEq : p = (q.toPath : T.Walk u v) :=
      (hT.existsUnique_path u v).unique hp q.toPath.property
    have he' : s(a, b) ∈ (q.toPath : T.Walk u v).edges := by
      rw [← congrArg (fun r : T.Walk u v => r.edges) hEq]
      exact he
    exact hqe (q.edges_toPath_subset_edges he')

private theorem spanningTree_exchange_edge {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (u v : V) (e : Sym2 V)
    [Fintype T.edgeSet] [Fintype (T.deleteEdges {e}).edgeSet]
    (hT : T.IsTree)
    [Fintype ((T.deleteEdges {e}) ⊔ SimpleGraph.edge u v).edgeSet]
    (he : e ∈ T.edgeFinset) (hsep : ¬ (T.deleteEdges {e}).Reachable u v)
    (huv : u ≠ v) :
    (T.deleteEdges {e} ⊔ SimpleGraph.edge u v).IsTree ∧
      (T.deleteEdges {e} ⊔ SimpleGraph.edge u v).edgeFinset =
        insert s(u, v) (T.edgeFinset.erase e) := by
  classical
  let T' := T.deleteEdges {e} ⊔ SimpleGraph.edge u v
  have hac : (T.deleteEdges {e}).IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le _) hT.isAcyclic
  have hac' : T'.IsAcyclic := by
    dsimp [T']
    exact hac.sup_edge_of_not_reachable hsep
  have hnotAdj : ¬ (T.deleteEdges {e}).Adj u v := fun hadj => hsep hadj.reachable
  have hfs : T'.edgeFinset = insert s(u, v) (T.edgeFinset.erase e) := by
    dsimp [T']
    rw [(T.deleteEdges {e}).edgeFinset_sup_edge hnotAdj huv]
    ext f
    simp [and_comm]
  have hnewNot : s(u, v) ∉ (T.edgeFinset.erase e) := by
    intro hmem
    have hmem' : s(u, v) ∈ (T.deleteEdges {e}).edgeFinset := by
      simpa [SimpleGraph.edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase,
        and_comm] using hmem
    exact hsep ((SimpleGraph.mem_edgeFinset.mp hmem').reachable)
  have hcard : T'.edgeFinset.card + 1 = Fintype.card V := by
    rw [hfs, Finset.card_insert_of_notMem hnewNot]
    have herase := Finset.card_erase_add_one he
    have htreecard := hT.card_edgeFinset
    omega
  have htree : T'.IsTree := by
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    refine ⟨hac', ?_⟩
    simpa [SimpleGraph.edgeFinset, Nat.card_eq_fintype_card] using hcard
  exact ⟨htree, hfs⟩

private theorem spanningTree_exchange_edge_of_path {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (u v : V) (e : Sym2 V)
    [Fintype T.edgeSet] [Fintype (T.deleteEdges {e}).edgeSet]
    (hT : T.IsTree)
    [Fintype ((T.deleteEdges {e}) ⊔ SimpleGraph.edge u v).edgeSet]
    (p : T.Walk u v) (hp : p.IsPath) (he : e ∈ p.edges) (huv : u ≠ v) :
    (T.deleteEdges {e} ⊔ SimpleGraph.edge u v).IsTree ∧
      (T.deleteEdges {e} ⊔ SimpleGraph.edge u v).edgeFinset =
        insert s(u, v) (T.edgeFinset.erase e) := by
  apply spanningTree_exchange_edge T u v e hT ?_ ?_ huv
  · exact T.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  · exact spanningTree_delete_edge_separates_of_mem_path T hT p hp e he

private theorem prod_lt_of_edge_replacement {E : Type*} [DecidableEq E]
    (s : Finset E) (e e' : E) (f : E → ℝ) (he : e ∈ s) (he' : e' ∉ s.erase e)
    (hpos : 0 < ∏ x ∈ s.erase e, f x) (hweight : f e' < f e) :
    ∏ x ∈ insert e' (s.erase e), f x < ∏ x ∈ s, f x := by
  calc
    ∏ x ∈ insert e' (s.erase e), f x = f e' * ∏ x ∈ s.erase e, f x :=
      Finset.prod_insert he'
    _ < f e * ∏ x ∈ s.erase e, f x := mul_lt_mul_of_pos_right hweight hpos
    _ = (∏ x ∈ s.erase e, f x) * f e := mul_comm _ _
    _ = ∏ x ∈ s, f x := Finset.prod_erase_mul s f he

private theorem min_product_path_edges_le_dist {X : Type*} [MetricSpace X]
    {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (x y : A) (e : Sym2 A)
    [Fintype (T.deleteEdges {e}).edgeSet]
    [Fintype (T.deleteEdges {e} ⊔ SimpleGraph.edge x y).edgeSet]
    (p : T.Walk x y) (hp : p.IsPath) (he : e ∈ p.edges) :
    Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      dist (x : X) y := by
  classical
  let w : Sym2 A → ℝ :=
    Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩
  by_contra hle
  have hlong : dist (x : X) y < w e := lt_of_not_ge hle
  have hxy : x ≠ y := by
    intro h
    subst y
    have hpath : p = SimpleGraph.Walk.nil :=
      (hT.existsUnique_path x x).unique hp (by simp)
    rw [hpath] at he
    simp at he
  have hex := spanningTree_exchange_edge_of_path T x y e hT p hp he hxy
  let T' : SimpleGraph A := T.deleteEdges {e} ⊔ SimpleGraph.edge x y
  have htree' : T'.IsTree := by simpa [T'] using hex.1
  have hnewNot : s(x, y) ∉ T.edgeFinset.erase e := by
    intro hmem
    have hmem' : s(x, y) ∈ (T.deleteEdges {e}).edgeFinset := by
      simpa [SimpleGraph.edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase,
        and_comm] using hmem
    exact spanningTree_delete_edge_separates_of_mem_path T hT p hp e he
      ((SimpleGraph.mem_edgeFinset.mp hmem').reachable)
  have hprodpos : 0 < ∏ z ∈ T.edgeFinset.erase e, w z := by
    apply Finset.prod_pos
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      have hadj : T.Adj a b := T.mem_edgeFinset.mp (Finset.mem_of_mem_erase hz)
      simpa [w] using (dist_pos.mpr hadj.ne)
  have hweight : w s(x, y) < w e := by
    have hlt : dist (x : X) y < w e := hlong
    simpa [w] using hlt
  have hprodlt := prod_lt_of_edge_replacement T.edgeFinset e s(x, y) w
    (T.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)) hnewNot hprodpos hweight
  have hprodlt' : ∏ z ∈ T'.edgeFinset, w z < ∏ z ∈ T.edgeFinset, w z := by
    simpa [T', hex.2] using hprodlt
  exact (not_lt_of_ge (hmin T' htree')) hprodlt'

/-- If every edge of a walk in a finite ultrametric has length at most `t`, then its endpoints
are at distance at most `t`. -/
theorem ultrametric_dist_le_of_walk_edges_le {X : Type*} [MetricSpace X]
    (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t)
    {T : SimpleGraph A} {x y : A} (p : T.Walk x y)
    (hedge : ∀ e ∈ p.edges,
      Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤ t) :
    dist (x : X) y ≤ t := by
  induction p with
  | nil => simpa using ht
  | @cons u v w huv q ih =>
    have hfirst := hedge s(u, v) (by simp)
    have htail : ∀ e ∈ q.edges,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤ t := by
      intro e he
      exact hedge e (by simp [he])
    have hrest := ih htail
    exact (hUltra u u.2 v v.2 w w.2).trans
      (max_le_iff.mpr ⟨by simpa using hfirst, hrest⟩)

/-- On a minimum-product tree in an ultrametric, an edge on the unique path between two vertices
has length at most the distance between those vertices. Conversely, if all path edges are at most
`t`, then ultrametricity bounds the endpoint distance by `t`. -/
theorem minimum_product_tree_path_threshold_iff {X : Type*} [MetricSpace X]
    {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t)
    {x y : A} (p : T.Walk x y) (hp : p.IsPath) :
    (dist (x : X) y ≤ t) ↔ ∀ e ∈ p.edges,
      Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤ t := by
  constructor
  · intro hxy e he
    classical
    have hdelete : Fintype (T.deleteEdges {e}).edgeSet := Fintype.ofFinite _
    have hadd : Fintype (T.deleteEdges {e} ⊔ SimpleGraph.edge x y).edgeSet :=
      Fintype.ofFinite _
    exact (min_product_path_edges_le_dist hT hmin x y e p hp he).trans hxy
  · exact ultrametric_dist_le_of_walk_edges_le A hUltra t ht p

/-- The subgraph of a tree retaining exactly those edges whose metric length is at most `t`. -/
def thresholdSubtree {X : Type*} [MetricSpace X] (A : Finset X)
    (T : SimpleGraph A) (t : ℝ) : SimpleGraph A :=
  T.deleteEdges {e | t < Sym2.lift
    ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e}

def ultrametricTreeEdgeLength {X : Type*} [MetricSpace X]
    {A : Finset X} (e : Sym2 A) : ℝ :=
  Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e

private theorem inducedStrictDiameterBlock_product_eq {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A}
    [DecidableRel T.Adj]
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) :
    ∏ e ∈ (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeFinset,
        ultrametricTreeEdgeLength (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) =
      ∏ e ∈ inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q,
        ultrametricTreeEdgeLength e := by
  classical
  let B := strictDiameterBlock A hUltra hDpos q
  let i : B ↪ A := Function.Embedding.subtype fun x => x ∈ (B : Set A)
  have hmap :
      ((T.induce (B : Set A)).edgeFinset.map i.sym2Map) =
        inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q := by
    ext e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      apply (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos
        (T := T) q (i.sym2Map e')).2
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_induce] at he'
        exact SimpleGraph.mem_edgeFinset.mpr he'
      · intro x hx
        have hx' : x ∈ Sym2.map Subtype.val e' := Sym2.mem_toFinset.mp hx
        obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx'
        exact (mem_strictDiameterBlock A hUltra hDpos q y.val).1 y.property
    · intro he
      have hmem :=
        (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos
          (T := T) q e).1 he
      induction e using Sym2.inductionOn with
      | _ x y =>
        rcases hmem with ⟨hT, hclass⟩
        have hx : x ∈ B := by
          apply (mem_strictDiameterBlock A hUltra hDpos q x).2
          exact hclass x (by simp)
        have hy : y ∈ B := by
          apply (mem_strictDiameterBlock A hUltra hDpos q y).2
          exact hclass y (by simp)
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_induce]
        change Sym2.map Subtype.val (s(⟨x, hx⟩, ⟨y, hy⟩)) ∈ T.edgeSet
        simpa using (SimpleGraph.mem_edgeFinset.mp hT)
  change ∏ e ∈ (T.induce (B : Set A)).edgeFinset,
      ultrametricTreeEdgeLength (e : Sym2 B) = _
  rw [← hmap, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => rfl


private noncomputable def strictDiameterSym2BlockClass {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X)) (e : Sym2 A) :
    Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos) :=
  Quotient.mk _ e.out.1

private theorem ultrametricTreeEdgeLength_le_largest_iff_same_strict_class
    {X : Type*} [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X)) (e : Sym2 A) :
    ultrametricTreeEdgeLength e ≤ largest_strict_diameter_threshold A hA ↔
      strictDiameterSym2BlockClass hUltra hDpos e = Quotient.mk _ e.out.2 := by
  constructor
  · intro hle
    have hdist : dist (e.out.1 : X) e.out.2 ≤
        largest_strict_diameter_threshold A hA := by
      have h' : ultrametricTreeEdgeLength (s(e.out.1, e.out.2)) ≤
          largest_strict_diameter_threshold A hA := by
        rw [Sym2.mk_fst_out_snd_out]
        exact hle
      simpa [ultrametricTreeEdgeLength] using h'
    exact Quotient.sound
      ((strict_diameter_relation_iff_le_largest A hA e.out.1 e.out.2).2 hdist)
  · intro hsame
    have hrel := Quotient.exact hsame
    change dist (e.out.1 : X) e.out.2 < Metric.diam (A : Set X) at hrel
    have hdist := dist_le_largest_strict_diameter_threshold A hA hrel
    have hlen : ultrametricTreeEdgeLength e = dist (e.out.1 : X) e.out.2 := by
      calc
        ultrametricTreeEdgeLength e = ultrametricTreeEdgeLength
            (s(e.out.1, e.out.2)) :=
          congrArg ultrametricTreeEdgeLength (Sym2.mk_fst_out_snd_out e).symm
        _ = dist (e.out.1 : X) e.out.2 := by simp [ultrametricTreeEdgeLength]
    rw [hlen]
    exact hdist

private theorem threshold_class_fiber_eq_induced_edgeFinset {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [DecidableRel T.Adj]
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))
    [DecidablePred (fun e : Sym2 A =>
      ultrametricTreeEdgeLength e ≤ largest_strict_diameter_threshold A hA)]
    [DecidablePred (fun e : Sym2 A =>
      strictDiameterSym2BlockClass hUltra hDpos e = q)] :
    (T.edgeFinset.filter (fun e => ultrametricTreeEdgeLength e ≤
        largest_strict_diameter_threshold A hA)).filter
        (fun e => strictDiameterSym2BlockClass hUltra hDpos e = q) =
      inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q := by
  classical
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, hlen⟩, hclass⟩
    apply (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos (T := T) q e).2
    refine ⟨he, ?_⟩
    intro x hx
    have hx' : x ∈ e := Sym2.mem_toFinset.mp hx
    rw [← Sym2.mk_fst_out_snd_out e] at hx'
    rcases Sym2.mem_iff.mp hx' with rfl | rfl
    · exact hclass
    · have hendpoints := (ultrametricTreeEdgeLength_le_largest_iff_same_strict_class
        hUltra hA hDpos e).mp hlen
      exact hendpoints.symm.trans hclass
  · intro he
    have hmem :=
      (inducedStrictDiameterBlockEdgeFinset_mem_iff' hUltra hDpos (T := T) q e).1 he
    have hfirst := hmem.2 e.out.1
      (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e))
    have hsecond := hmem.2 e.out.2
      (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem e))
    have hsame : strictDiameterSym2BlockClass hUltra hDpos e = Quotient.mk _ e.out.2 :=
      hfirst.trans hsecond.symm
    refine ⟨⟨hmem.1, ?_⟩, hfirst⟩
    exact (ultrametricTreeEdgeLength_le_largest_iff_same_strict_class
      hUltra hA hDpos e).mpr hsame

private theorem threshold_internal_edge_product_eq_block_products {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [DecidableRel T.Adj]
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    [DecidableEq (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))] :
    ∏ e ∈ T.edgeFinset.filter (fun e => ultrametricTreeEdgeLength e ≤
        largest_strict_diameter_threshold A hA), ultrametricTreeEdgeLength e =
      ∏ q ∈ (Finset.univ : Finset (Quotient
        (ultrametricStrictThresholdSetoid A hUltra
          (Metric.diam (A : Set X)) hDpos))),
        ∏ e ∈ (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeFinset,
          ultrametricTreeEdgeLength
            (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) := by
  classical
  let S := ultrametricStrictThresholdSetoid A hUltra (Metric.diam (A : Set X)) hDpos
  let E := T.edgeFinset.filter fun e => ultrametricTreeEdgeLength e ≤
    largest_strict_diameter_threshold A hA
  let blockClass : Sym2 A → Quotient S := strictDiameterSym2BlockClass hUltra hDpos
  have hfiber (q : Quotient S) :
      E.filter (fun e => blockClass e = q) =
        inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q := by
    simpa [E, blockClass, S] using
      (threshold_class_fiber_eq_induced_edgeFinset hUltra hA hDpos (T := T) q)
  calc
    _ = ∏ q ∈ (Finset.univ : Finset (Quotient S)),
          ∏ e ∈ E with blockClass e = q, ultrametricTreeEdgeLength e :=
      (Finset.prod_fiberwise_of_maps_to
        (fun _ _ => Finset.mem_univ _) ultrametricTreeEdgeLength).symm
    _ = ∏ q ∈ (Finset.univ : Finset (Quotient S)),
          ∏ e ∈ inducedStrictDiameterBlockEdgeFinset hUltra hDpos (T := T) q,
            ultrametricTreeEdgeLength e := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [← hfiber q]
    _ = ∏ q ∈ (Finset.univ : Finset (Quotient S)),
          ∏ e ∈ (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeFinset,
            ultrametricTreeEdgeLength
              (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) := by
      apply Finset.prod_congr rfl
      intro q hq
      exact (inducedStrictDiameterBlock_product_eq hUltra hDpos (T := T) q).symm

private noncomputable def strictDiameterEdgeBlockClass {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} (e : T.edgeSet) :
    Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos) :=
  Quotient.mk _ e.val.out.1

private theorem strictDiameterEdgeBlockClass_eq_snd_of_le_threshold {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} (e : T.edgeSet)
    (hEdge : ultrametricTreeEdgeLength (e : Sym2 A) ≤
      largest_strict_diameter_threshold A hA) :
    strictDiameterEdgeBlockClass hUltra hDpos e = Quotient.mk _ e.val.out.2 := by
  have hdist : dist (e.val.out.1 : X) e.val.out.2 ≤
      largest_strict_diameter_threshold A hA := by
    have h' : ultrametricTreeEdgeLength (s(e.val.out.1, e.val.out.2)) ≤
        largest_strict_diameter_threshold A hA := by
      rw [Sym2.mk_fst_out_snd_out]
      exact hEdge
    simpa [ultrametricTreeEdgeLength] using h'
  exact Quotient.sound
    ((strict_diameter_relation_iff_le_largest A hA e.val.out.1 e.val.out.2).2 hdist)

private theorem ultrametricTreeEdgeLength_eq_diam_of_gt_largest {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hA : 2 ≤ A.card)
    (e : Sym2 A) (hEdge : largest_strict_diameter_threshold A hA <
      ultrametricTreeEdgeLength e) :
    ultrametricTreeEdgeLength e = Metric.diam (A : Set X) := by
  have hlen : ultrametricTreeEdgeLength e = dist (e.out.1 : X) e.out.2 := by
    calc
      ultrametricTreeEdgeLength e = ultrametricTreeEdgeLength
          (s(e.out.1, e.out.2)) :=
        congrArg ultrametricTreeEdgeLength (Sym2.mk_fst_out_snd_out e).symm
      _ = dist (e.out.1 : X) e.out.2 := by simp [ultrametricTreeEdgeLength]
  have hdiam : dist (e.out.1 : X) e.out.2 ≤ Metric.diam (A : Set X) :=
    Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded)
      e.out.1.property e.out.2.property
  have hDle : Metric.diam (A : Set X) ≤ dist (e.out.1 : X) e.out.2 := by
    apply le_of_not_gt
    intro hlt
    have hsmall := (strict_diameter_relation_iff_le_largest A hA e.out.1 e.out.2).mp hlt
    exact (not_le_of_gt hEdge) (by simpa [hlen] using hsmall)
  calc
    ultrametricTreeEdgeLength e = dist (e.out.1 : X) e.out.2 := hlen
    _ = Metric.diam (A : Set X) := le_antisymm hdiam hDle

private noncomputable def ultrametricTreeFactorWeight {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet] :
    Option T.edgeSet → ℝ
  | none => Metric.diam (A : Set X)
  | some e => ultrametricTreeEdgeLength (e : Sym2 A)

private theorem ultrametricTreeFactorWeight_mem_thresholdList {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (f : Option T.edgeSet) : ultrametricTreeFactorWeight f ∈ ultrametricThresholdList A := by
  classical
  cases f with
  | none => exact diam_mem_ultrametricThresholdList A
  | some e =>
    change (fun z : Sym2 A => ultrametricTreeEdgeLength z ∈
      ultrametricThresholdList A) (e : Sym2 A)
    exact Sym2.inductionOn (e : Sym2 A) (fun x y => by
      simpa [ultrametricTreeEdgeLength, Sym2.lift_mk] using
        dist_mem_ultrametricThresholdList A x y)

private theorem ultrametricTreeFactorWeight_mem_thresholdList_of_subset
    {X : Type*} [MetricSpace X] [DecidableEq X] {A B : Finset X}
    {T : SimpleGraph B} [Fintype T.edgeSet] (hBA : B ⊆ A) (hB : 2 ≤ B.card)
    (f : Option T.edgeSet) : ultrametricTreeFactorWeight f ∈ ultrametricThresholdList A := by
  classical
  cases f with
  | none => exact diam_mem_ultrametricThresholdList_of_subset hB hBA
  | some e =>
    change ultrametricTreeEdgeLength (e : Sym2 B) ∈ ultrametricThresholdList A
    exact Sym2.inductionOn (e : Sym2 B) (fun x y => by
      simpa [ultrametricTreeEdgeLength, Sym2.lift_mk] using
        dist_mem_ultrametricThresholdList_of_subset hBA x y)

private theorem option_factor_card_le {E : Type*} [Fintype E]
    (d : ℝ) (w : E → ℝ) (t : ℝ)
    [edgeFactors : Fintype {e : E // w e ≤ t}]
    [optionFactors : Fintype {f : Option E // (match f with | none => d | some e => w e) ≤ t}] :
    Fintype.card {f : Option E // (match f with
      | none => d
      | some e => w e) ≤ t} =
      Fintype.card {e : E // w e ≤ t} + (if d ≤ t then 1 else 0) := by
  classical
  by_cases hd : d ≤ t
  · rw [Fintype.card_subtype]
    change (Finset.univ.filter fun f : Option E => (match f with
      | none => d
      | some e => w e) ≤ t).card = _
    rw [univ_option]
    simp [Finset.insertNone, Finset.filter_insert, Finset.filter_map, hd,
      Fintype.card_subtype]
  · rw [Fintype.card_subtype]
    change (Finset.univ.filter fun f : Option E => (match f with
      | none => d
      | some e => w e) ≤ t).card = _
    rw [univ_option]
    simp [Finset.insertNone, Finset.filter_insert, Finset.filter_map, hd,
      Fintype.card_subtype]

private theorem option_factor_card_le_nat {E : Type*} [Fintype E]
    (d : ℝ) (w : E → ℝ) (t : ℝ)
    [edgeFactors : Fintype {e : E // w e ≤ t}]
    [optionFactors : Fintype {f : Option E // (match f with | none => d | some e => w e) ≤ t}] :
    Nat.card {f : Option E // (match f with | none => d | some e => w e) ≤ t} =
      Nat.card {e : E // w e ≤ t} + (if d ≤ t then 1 else 0) := by
  have h := option_factor_card_le d w t
  calc
    Nat.card {f : Option E // (match f with | none => d | some e => w e) ≤ t} =
        Fintype.card {f : Option E // (match f with | none => d | some e => w e) ≤ t} :=
      Nat.card_eq_fintype_card
    _ = Fintype.card {e : E // w e ≤ t} + (if d ≤ t then 1 else 0) := h
    _ = Nat.card {e : E // w e ≤ t} + (if d ≤ t then 1 else 0) := by
      rw [← Nat.card_eq_fintype_card]

private theorem option_factor_card_le_nat_transport {E : Type*} [Fintype E]
    (d : ℝ) (w : E → ℝ) (v : Option E → ℝ) (t : ℝ)
    (hv : ∀ f, v f = (match f with | none => d | some e => w e))
    [edgeFactors : Fintype {e : E // w e ≤ t}]
    [optionFactors : Fintype {f : Option E // (match f with | none => d | some e => w e) ≤ t}] :
    Nat.card {f : Option E // v f ≤ t} =
      Nat.card {e : E // w e ≤ t} + (if d ≤ t then 1 else 0) := by
  classical
  let P : Option E → Prop := fun f => v f ≤ t
  let Q : Option E → Prop := fun f => (match f with | none => d | some e => w e) ≤ t
  have hpred (f : Option E) : P f ↔ Q f := by
    change v f ≤ t ↔ (match f with | none => d | some e => w e) ≤ t
    rw [hv f]
  let e : {f : Option E // P f} ≃ {f : Option E // Q f} :=
    Equiv.subtypeEquivRight hpred
  have hoption := option_factor_card_le_nat d w t
  calc
    Nat.card {f : Option E // P f} = Nat.card {f : Option E // Q f} :=
      Nat.card_congr e
    _ = Nat.card {e : E // w e ≤ t} + (if d ≤ t then 1 else 0) := by
      simpa only [Q] using hoption

private theorem option_tree_factor_card_le {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (t : ℝ) :
    Nat.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤ t} =
      Nat.card {e : T.edgeSet // ultrametricTreeEdgeLength (e : Sym2 A) ≤ t} +
        (if Metric.diam (A : Set X) ≤ t then 1 else 0) := by
  apply option_factor_card_le_nat_transport (Metric.diam (A : Set X))
    (fun e : T.edgeSet => ultrametricTreeEdgeLength (e : Sym2 A))
    ultrametricTreeFactorWeight t
  intro f
  cases f <;> rfl

/-- The logarithmic gaps from the diameter to all factors of a tree are accumulated across the
sorted list of pairwise distances, with each increment weighted by the factors already reached. -/
private theorem tree_factor_log_gap_eq_threshold_sum {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet] :
    Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (Metric.diam (A : Set X)) -
        Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i =>
        (Fintype.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤
          (ultrametricThresholdList A).getD i (Metric.diam (A : Set X))} : ℝ) *
          (Real.log ((ultrametricThresholdList A).getD (i + 1)
            (Metric.diam (A : Set X))) -
            Real.log ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X))))) := by
  exact log_factor_sum_eq_list_value_threshold_sum (ultrametricThresholdList A)
    (ultrametricThresholdList_sorted A) (Metric.diam (A : Set X))
    ultrametricTreeFactorWeight ultrametricTreeFactorWeight_mem_thresholdList

private theorem thresholdSubtree_edgeFinset_eq_filter {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (T : SimpleGraph A) (t : ℝ)
    [Fintype T.edgeSet] [Fintype (thresholdSubtree A T t).edgeSet] :
    (thresholdSubtree A T t).edgeFinset =
      T.edgeFinset.filter (fun e => ultrametricTreeEdgeLength e ≤ t) := by
  classical
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  simp only [Finset.mem_filter]
  rw [SimpleGraph.mem_edgeFinset]
  simp [thresholdSubtree, ultrametricTreeEdgeLength,
    SimpleGraph.edgeSet_deleteEdges, not_lt]

/-- The components of the threshold subgraph of a minimum-product tree are the
distance-threshold classes of the ultrametric. -/
private theorem thresholdSubtree_reachable_iff {X : Type*} [MetricSpace X]
    {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t)
    {x y : A} :
    (thresholdSubtree A T t).Reachable x y ↔ dist (x : X) y ≤ t := by
  classical
  let w : Sym2 A → ℝ :=
    Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩
  constructor
  · rintro ⟨q⟩
    let qT := q.mapLe (SimpleGraph.deleteEdges_le _)
    apply ultrametric_dist_le_of_walk_edges_le A hUltra t ht qT
    intro e he
    have hEdges : qT.edges = q.edges := by
      dsimp [qT]
      exact q.edges_mapLe_eq_edges _
    have hmem : e ∈ (thresholdSubtree A T t).edgeSet :=
      q.edges_subset_edgeSet (hEdges ▸ he)
    have hmem' : e ∈ T.edgeSet ∧ ¬ t < w e := by
      simpa [thresholdSubtree, w, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] using hmem
    exact le_of_not_gt hmem'.2
  · intro hxy
    obtain ⟨p, hp, -⟩ := hT.existsUnique_path x y
    have hpEdges := (minimum_product_tree_path_threshold_iff hT hmin hUltra t ht p hp).mp hxy
    exact ⟨p.toDeleteEdges _ (by
      intro e he hdel
      exact (not_lt_of_ge (hpEdges e he)) hdel)⟩

/-- Threshold classes in the ultrametric are in bijection with components of the corresponding
threshold subgraph of a minimum-product tree. -/
theorem threshold_subtree_component_card_eq_quotient_card {X : Type*} [MetricSpace X]
    {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t)
    (S : Setoid A) (hS : ∀ x y, S.r x y ↔ dist (x : X) y ≤ t)
    [Fintype (Quotient S)] [Fintype ((thresholdSubtree A T t).ConnectedComponent)] :
    Fintype.card ((thresholdSubtree A T t).ConnectedComponent) = Fintype.card (Quotient S) := by
  classical
  let H := thresholdSubtree A T t
  let e : Quotient S ≃ Quotient H.reachableSetoid := Quotient.congr (Equiv.refl A) fun x y => by
    change S.r x y ↔ H.Reachable x y
    exact (hS x y).trans (thresholdSubtree_reachable_iff hT hmin hUltra t ht).symm
  have e' : H.ConnectedComponent ≃ Quotient S := e.symm
  exact Fintype.card_congr e'

/-- In the threshold subgraph of a minimum-product tree, the number of retained edges plus the
number of ultrametric threshold classes equals the number of vertices. -/
theorem threshold_subtree_edge_count_add_class_count {X : Type*} [MetricSpace X]
    {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t)
    (S : Setoid A) (hS : ∀ x y, S.r x y ↔ dist (x : X) y ≤ t)
    [Fintype (Quotient S)]
    [Fintype ((thresholdSubtree A T t).edgeSet)]
    [Fintype ((thresholdSubtree A T t).ConnectedComponent)] :
    ((thresholdSubtree A T t).edgeFinset).card + Fintype.card (Quotient S) = Fintype.card A := by
  let H := thresholdSubtree A T t
  have hacyc : H.IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le _) hT.isAcyclic
  have hforest := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hedge : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset H.edgeFinset, H.coe_edgeFinset]
  rw [hedge, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hforest
  rw [threshold_subtree_component_card_eq_quotient_card hT hmin hUltra t ht S hS] at hforest
  simpa [H] using hforest

/-- The logarithm of the diameter times a positive tree-edge product is the sum of the
logarithms of its factors. -/
theorem log_diam_mul_tree_edge_product {X : Type*} [MetricSpace X]
    {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (hDiam : 0 < Metric.diam (A : Set X))
    (hEdge : ∀ e ∈ T.edgeFinset, 0 <
      Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e) :
    Real.log (Metric.diam (A : Set X) *
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e) =
      Real.log (Metric.diam (A : Set X)) +
        ∑ e ∈ T.edgeFinset,
          Real.log (Sym2.lift
            ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e) := by
  have hprod : (∏ e ∈ T.edgeFinset,
      Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e he => (hEdge e he).ne'
  rw [Real.log_mul hDiam.ne' hprod]
  rw [Real.log_prod fun e he => (hEdge e he).ne']

/-- The retained tree-edge factors and the diameter factor, together with the number of
threshold classes, give the layer-cake coefficient at any threshold. -/
private theorem threshold_factor_card_add_class_card {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : A.Nonempty) (t : ℝ) (ht : 0 ≤ t)
    (S : Setoid A) (hS : ∀ x y, S.r x y ↔ dist (x : X) y ≤ t)
    [Fintype (Quotient S)] [Fintype (thresholdSubtree A T t).edgeSet]
    [Fintype ((thresholdSubtree A T t).ConnectedComponent)] :
    Fintype.card {e : T.edgeSet // Sym2.lift
      ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ (e : Sym2 A) ≤
        t} + (if Metric.diam (A : Set X) ≤ t then 1 else 0) +
        Fintype.card (Quotient S) = Fintype.card A +
          (if Metric.diam (A : Set X) ≤ t then 1 else 0) := by
  classical
  have hcount := threshold_subtree_edge_count_add_class_count hT hmin hUltra t ht S hS
  rw [Fintype.card_coe] at hcount
  have hfilter := thresholdSubtree_edgeFinset_eq_filter T t
  rw [hfilter] at hcount
  have hcard : ((T.edgeFinset.filter fun e => ultrametricTreeEdgeLength e ≤ t).card) =
      Fintype.card {e : T.edgeSet //
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩
          (e : Sym2 A) ≤ t} := by
    classical
    rw [Fintype.card_subtype]
    change (T.edgeFinset.filter fun e => ultrametricTreeEdgeLength e ≤ t).card =
      (Finset.univ.filter fun e : T.edgeSet =>
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩
          (e : Sym2 A) ≤ t).card
    apply Finset.card_bij (fun e he => ⟨e, SimpleGraph.mem_edgeFinset.mp
      (Finset.mem_filter.mp he |>.1)⟩)
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [ultrametricTreeEdgeLength] using (Finset.mem_filter.mp he).2⟩
    · intro e₁ he₁ e₂ he₂ h
      exact congrArg Subtype.val h
    · intro e he
      refine ⟨(e : Sym2 A), Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr e.property, ?_⟩, ?_⟩
      · simpa [ultrametricTreeEdgeLength] using he
      · rfl
  by_cases hd : Metric.diam (A : Set X) ≤ t
  · have hdiam : Fintype.card (Quotient S) = 1 := by
      have hRel : ∀ x y : A, S.r x y := by
        intro x y
        apply (hS x y).2
        exact (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded)
          x.property y.property).trans hd
      rcases hA with ⟨a, ha⟩
      apply Fintype.card_eq_one_iff.mpr
      let a' : A := ⟨a, ha⟩
      refine ⟨Quotient.mk S a', ?_⟩
      intro q
      refine Quotient.inductionOn q ?_
      intro b
      exact Quotient.sound (hRel b a')
    rw [hcard, hdiam] at hcount
    simpa [hd, hdiam, Nat.add_assoc] using
      congrArg (fun n : ℕ => n + 1) hcount
  · rw [hcard] at hcount
    simpa [hd] using hcount

private theorem tree_factor_card_add_class_card {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : A.Nonempty) (t : ℝ) (ht : 0 ≤ t)
    (S : Setoid A) (hS : ∀ x y, S.r x y ↔ dist (x : X) y ≤ t)
    [Fintype (Quotient S)] [Fintype (thresholdSubtree A T t).edgeSet]
    [Fintype ((thresholdSubtree A T t).ConnectedComponent)] :
    Nat.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤ t} +
      Fintype.card (Quotient S) = Fintype.card A +
        (if Metric.diam (A : Set X) ≤ t then 1 else 0) := by
  classical
  have hoption := option_tree_factor_card_le (A := A) (T := T) t
  have hedge : Nat.card {e : T.edgeSet // ultrametricTreeEdgeLength (e : Sym2 A) ≤ t} =
      Nat.card {e : T.edgeSet // Sym2.lift
        ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ (e : Sym2 A) ≤ t} := by
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by
      simp [ultrametricTreeEdgeLength]))
  have hclasses := threshold_factor_card_add_class_card hT hmin hUltra hA t ht S hS
  rw [← Nat.card_eq_fintype_card] at hclasses
  calc
    Nat.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤ t} +
        Fintype.card (Quotient S) =
      (Nat.card {e : T.edgeSet // Sym2.lift
        ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ (e : Sym2 A) ≤ t} +
        (if Metric.diam (A : Set X) ≤ t then 1 else 0)) + Fintype.card (Quotient S) := by
          rw [hoption, hedge]
    _ = Fintype.card A + (if Metric.diam (A : Set X) ≤ t then 1 else 0) := hclasses

private theorem tree_factor_card_add_adjusted_class_card {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : A.Nonempty) (t : ℝ) (ht : 0 ≤ t)
    (S : Setoid A) (hS : ∀ x y, S.r x y ↔ dist (x : X) y ≤ t)
    [Fintype (Quotient S)] [Fintype (thresholdSubtree A T t).edgeSet]
    [Fintype ((thresholdSubtree A T t).ConnectedComponent)] :
    Nat.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤ t} +
      (if Fintype.card (Quotient S) = 1 then 0 else Fintype.card (Quotient S)) =
        Fintype.card A := by
  classical
  have hclasses := tree_factor_card_add_class_card hT hmin hUltra hA t ht S hS
  by_cases hd : Metric.diam (A : Set X) ≤ t
  · have hrel : ∀ x y : A, S.r x y := by
      intro x y
      apply (hS x y).2
      exact (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded)
        x.property y.property).trans hd
    rcases hA with ⟨a, ha⟩
    have hcardF : Fintype.card (Quotient S) = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨Quotient.mk S (⟨a, ha⟩ : A), ?_⟩
      intro q
      refine Quotient.inductionOn q ?_
      intro b
      exact Quotient.sound (hrel b ⟨a, ha⟩)
    rw [hcardF] at hclasses
    simp [hd, hcardF] at hclasses ⊢
    omega
  · have hcardNe : Fintype.card (Quotient S) ≠ 1 := by
      intro hcard
      have hsub : Subsingleton (Quotient S) := by
        rcases Fintype.card_eq_one_iff_nonempty_unique.mp hcard with ⟨u⟩
        exact ⟨fun a b => (u.uniq a).trans (u.uniq b).symm⟩
      have hdiam : Metric.diam (A : Set X) ≤ t :=
        Metric.diam_le_of_forall_dist_le ht (by
          intro x hx y hy
          apply (hS ⟨x, hx⟩ ⟨y, hy⟩).1
          exact Quotient.exact (Subsingleton.elim
            (Quotient.mk S (⟨x, hx⟩ : A)) (Quotient.mk S (⟨y, hy⟩ : A))))
      exact hd hdiam
    simpa [hd, hcardNe] using hclasses

private def ultrametricThresholdSetoid {X : Type*} [MetricSpace X]
    (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t) : Setoid A :=
  ⟨fun x y => dist (x : X) y ≤ t,
    dist_le_equivalence_of_ultrametric_on_finset A hUltra t ht⟩

private theorem minTree_private_product_le_raw {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) :
    ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : A => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e := by
  intro T' inst hT'
  simpa only [ultrametricTreeEdgeLength] using hmin T' hT'

private theorem strict_diameter_long_edge_card_add_one_eq_class_card {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [Fintype T.edgeSet]
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) :
    (T.edgeFinset.filter fun e => largest_strict_diameter_threshold A hA <
      ultrametricTreeEdgeLength e).card + 1 =
      Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
        (Metric.diam (A : Set X)) hDpos)) := by
  classical
  let t := largest_strict_diameter_threshold A hA
  let S := ultrametricStrictThresholdSetoid A hUltra (Metric.diam (A : Set X)) hDpos
  have ht : 0 ≤ t := by simpa [t] using largest_strict_diameter_threshold_nonneg A hA
  have hS : ∀ x y : A, S.r x y ↔ dist (x : X) y ≤ t := by
    intro x y
    change dist (x : X) y < Metric.diam (A : Set X) ↔ dist (x : X) y ≤ t
    simpa [t] using strict_diameter_relation_iff_le_largest A hA x y
  let H := thresholdSubtree A T t
  let : Fintype H.edgeSet := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hminRaw := minTree_private_product_le_raw hmin
  have hcount := threshold_subtree_edge_count_add_class_count hT hminRaw hUltra t ht S hS
  rw [thresholdSubtree_edgeFinset_eq_filter] at hcount
  have hparts := Finset.card_filter_add_card_filter_not
    (s := T.edgeFinset) (p := fun e => ultrametricTreeEdgeLength e ≤ t)
  have hparts' : (T.edgeFinset.filter fun e => ultrametricTreeEdgeLength e ≤ t).card +
      (T.edgeFinset.filter fun e => t < ultrametricTreeEdgeLength e).card =
        T.edgeFinset.card := by
    simpa [not_le] using hparts
  have htreecard : T.edgeFinset.card + 1 = Fintype.card A := hT.card_edgeFinset
  have hcount' : (T.edgeFinset.filter fun e => ultrametricTreeEdgeLength e ≤ t).card +
      Fintype.card (Quotient S) = Fintype.card A := by
    simpa [H] using hcount
  have hresult : (T.edgeFinset.filter fun e => t < ultrametricTreeEdgeLength e).card + 1 =
      Fintype.card (Quotient S) := by omega
  simpa [t, S] using hresult

private theorem strict_diameter_long_edge_product_eq_diam_pow {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X} (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A} [Fintype T.edgeSet]
    (hT : T.IsTree)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))] :
    ∏ e ∈ T.edgeFinset.filter (fun e => largest_strict_diameter_threshold A hA <
        ultrametricTreeEdgeLength e), ultrametricTreeEdgeLength e =
      (Metric.diam (A : Set X)) ^
        (Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
          (Metric.diam (A : Set X)) hDpos)) - 1) := by
  classical
  have hcount := strict_diameter_long_edge_card_add_one_eq_class_card
    hUltra hA hDpos hT hmin
  have hlen : ∀ e ∈ T.edgeFinset.filter (fun e => largest_strict_diameter_threshold A hA <
      ultrametricTreeEdgeLength e), ultrametricTreeEdgeLength e =
        Metric.diam (A : Set X) := by
    intro e he
    exact ultrametricTreeEdgeLength_eq_diam_of_gt_largest hA e
      (Finset.mem_filter.mp he).2
  rw [Finset.prod_eq_pow_card hlen]
  congr 1
  omega

private theorem strict_diameter_tree_product_eq_diameter_pow_mul_block_products
    {X : Type*} [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X)) {T : SimpleGraph A}
    [DecidableRel T.Adj] [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))] :
    ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) =
      (Metric.diam (A : Set X)) ^
        (Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
          (Metric.diam (A : Set X)) hDpos)) - 1) *
      ∏ q ∈ (Finset.univ : Finset (Quotient
        (ultrametricStrictThresholdSetoid A hUltra
          (Metric.diam (A : Set X)) hDpos))),
        ∏ e ∈ (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeFinset,
          ultrametricTreeEdgeLength
            (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) := by
  classical
  let t := largest_strict_diameter_threshold A hA
  let S := ultrametricStrictThresholdSetoid A hUltra
    (Metric.diam (A : Set X)) hDpos
  have hsplit := Finset.prod_filter_mul_prod_filter_not T.edgeFinset
    (fun e => ultrametricTreeEdgeLength e ≤ t) ultrametricTreeEdgeLength
  have hsplit' :
      (∏ e ∈ T.edgeFinset.filter (fun e => ultrametricTreeEdgeLength e ≤ t),
        ultrametricTreeEdgeLength e) *
      ∏ e ∈ T.edgeFinset.filter (fun e => t < ultrametricTreeEdgeLength e),
        ultrametricTreeEdgeLength e =
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength e := by
    simpa [t, not_le] using hsplit
  have hshort := threshold_internal_edge_product_eq_block_products
    hUltra hA hDpos (T := T)
  have hlong := strict_diameter_long_edge_product_eq_diam_pow
    hA hDpos hT hUltra hmin
  have hedge : @SimpleGraph.edgeFinset A T (SimpleGraph.fintypeEdgeSet T) =
      T.edgeFinset := by
    ext e
    simp [SimpleGraph.edgeFinset]
  have hshort' :
      (∏ e ∈ T.edgeFinset.filter (fun e => ultrametricTreeEdgeLength e ≤ t),
        ultrametricTreeEdgeLength e) =
      ∏ q ∈ (Finset.univ : Finset (Quotient S)),
        ∏ e ∈ (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeFinset,
          ultrametricTreeEdgeLength
            (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) := by
    calc
      _ = ∏ e ∈ (@SimpleGraph.edgeFinset A T (SimpleGraph.fintypeEdgeSet T)).filter
          (fun e => ultrametricTreeEdgeLength e ≤ t), ultrametricTreeEdgeLength e := by
        rw [← hedge]
      _ = _ := by simpa [t, S] using hshort
  have hlong' :
      (∏ e ∈ T.edgeFinset.filter (fun e => t < ultrametricTreeEdgeLength e),
        ultrametricTreeEdgeLength e) = (Metric.diam (A : Set X)) ^
        (Fintype.card (Quotient S) - 1) := by simpa [t, S] using hlong
  calc
    _ = (∏ e ∈ T.edgeFinset.filter
        (fun e => ultrametricTreeEdgeLength e ≤ t), ultrametricTreeEdgeLength e) *
        ∏ e ∈ T.edgeFinset.filter
          (fun e => t < ultrametricTreeEdgeLength e), ultrametricTreeEdgeLength e :=
      hsplit'.symm
    _ = (Metric.diam (A : Set X)) ^
          (Fintype.card (Quotient S) - 1) *
        ∏ q ∈ (Finset.univ : Finset (Quotient S)),
          ∏ e ∈ (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeFinset,
            ultrametricTreeEdgeLength
              (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) := by
      rw [hshort', hlong']
      exact mul_comm _ _
    _ = _ := rfl

private theorem minimum_tree_induce_strict_diameter_block_isTree {X : Type*}
    [MetricSpace X] [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hA : 2 ≤ A.card)
    (hDpos : 0 < Metric.diam (A : Set X))
    {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))
    [Fintype (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeSet] :
    (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).IsTree := by
  classical
  let D := Metric.diam (A : Set X)
  let S := ultrametricStrictThresholdSetoid A hUltra D hDpos
  let t := largest_strict_diameter_threshold A hA
  have htD : t < D := by simpa [D] using largest_strict_diameter_threshold_lt A hA
  have ht : 0 ≤ t := by
    unfold t largest_strict_diameter_threshold
    let D' := Metric.diam (A : Set X)
    let distances := (Finset.univ.image fun p : A × A => dist (p.1 : X) p.2).filter (· < D')
    have hD'pos : 0 < D' := by simpa [D'] using hDpos
    have hne : distances.Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      refine ⟨0, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, ⟨x, hx⟩), Finset.mem_univ _, by simp⟩
      · simpa [D'] using hD'pos
    have htmem := Finset.max'_mem distances hne
    rcases Finset.mem_filter.mp htmem with ⟨himg, -⟩
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp himg
    rw [← hp]
    exact dist_nonneg
  let R := ultrametricThresholdSetoid A hUltra t ht
  let H := thresholdSubtree A T t
  let P : Set A := strictDiameterBlock A hUltra hDpos q
  let Pfun : A → Prop := fun x => x ∈ P
  have hR : ∀ x y : A, R.r x y ↔ dist (x : X) y ≤ t := fun _ _ => Iff.rfl
  let : Fintype (Quotient R) := Fintype.ofFinite _
  let : Fintype H.edgeSet := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hminRaw := minTree_private_product_le_raw hmin
  have hconn : (T.induce P).Connected := by
    have hnonempty : Nonempty {x : A // x ∈ P} := by
      obtain ⟨x, hx⟩ := strictDiameterBlock_nonempty A hUltra hDpos q
      exact ⟨⟨x, hx⟩⟩
    let : Nonempty {x : A // x ∈ P} := hnonempty
    refine ⟨?_⟩
    intro x y
    have hxq := (mem_strictDiameterBlock A hUltra hDpos q x.val).1 x.property
    have hyq := (mem_strictDiameterBlock A hUltra hDpos q y.val).1 y.property
    have hxyq : Quotient.mk S x.val = Quotient.mk S y.val := hxq.trans hyq.symm
    have hxyS : dist (x.val : X) y.val < D := by
      change S.r x.val y.val at *
      exact Quotient.exact hxyq
    have hxyLe : dist (x.val : X) y.val ≤ t :=
      (strict_diameter_relation_iff_le_largest A hA x.val y.val).mp hxyS
    obtain ⟨w⟩ := (thresholdSubtree_reachable_iff hT hminRaw hUltra t ht).mpr hxyLe
    have hEdge : ∀ ⦃u v : A⦄, H.Adj u v → T.Adj u v := by
      intro u v huv
      exact SimpleGraph.deleteEdges_le _ huv
    have hBlock : ∀ ⦃u v : A⦄, H.Adj u v → (Pfun u ↔ Pfun v) := by
      intro u v huv
      have he : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      have hle : ultrametricTreeEdgeLength (s(u, v)) ≤ t := by
        rw [thresholdSubtree_edgeFinset_eq_filter] at he
        exact (Finset.mem_filter.mp he).2
      have hrel : S.r u v :=
        (strict_diameter_relation_iff_le_largest A hA u v).mpr hle
      have hq : Quotient.mk S u = Quotient.mk S v := Quotient.sound hrel
      constructor
      · intro hu
        apply (mem_strictDiameterBlock A hUltra hDpos q v).2
        exact hq.symm.trans ((mem_strictDiameterBlock A hUltra hDpos q u).1 hu)
      · intro hv
        apply (mem_strictDiameterBlock A hUltra hDpos q u).2
        exact hq.trans ((mem_strictDiameterBlock A hUltra hDpos q v).1 hv)
    exact reachable_in_induce_of_walk H T Pfun hEdge hBlock w x.property y.property
  exact ⟨hconn, hT.isAcyclic.induce _⟩

private theorem induced_strict_diameter_block_path_edges_le {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hDpos : 0 < Metric.diam (A : Set X))
    {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) (t : ℝ) (ht : 0 ≤ t)
    {x y : strictDiameterBlock A hUltra hDpos q}
    (p : (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).Walk x y)
    (hp : p.IsPath) (hxy : dist (x : X) y ≤ t) :
    ∀ e ∈ p.edges,
      Sym2.lift ⟨fun x y : strictDiameterBlock A hUltra hDpos q => dist (x : X) y,
        fun _ _ => dist_comm _ _⟩ e ≤ t := by
  classical
  let B := strictDiameterBlock A hUltra hDpos q
  let P : Set A := B
  let H := T.induce P
  let f : H →g T := {
    toFun := fun x => x.val
    map_rel' := by intro u v huv; exact huv }
  have hf : Function.Injective f := by
    intro u v huv
    exact Subtype.ext huv
  have hp' : (p.map f).IsPath := hp.map hf
  have hxy' : dist ((f x : A) : X) (f y : A) ≤ t := by
    change dist (x : X) y ≤ t
    exact hxy
  have hpath := (minimum_product_tree_path_threshold_iff hT hmin hUltra t ht
    (p.map f) hp').mp hxy'
  intro e he
  have he' : Sym2.map f e ∈ (p.map f).edges := by
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    exact ⟨e, he, rfl⟩
  have hlen := hpath (Sym2.map f e) he'
  have hmap : Sym2.lift ⟨fun x y : A => dist (x : X) y,
        fun _ _ => dist_comm _ _⟩ (Sym2.map f e) =
      Sym2.lift ⟨fun x y : strictDiameterBlock A hUltra hDpos q => dist (x : X) y,
        fun _ _ => dist_comm _ _⟩ e := by
    refine Sym2.inductionOn (f := fun e : Sym2 (strictDiameterBlock A hUltra hDpos q) =>
      Sym2.lift ⟨fun x y : A => dist (x : X) y,
        fun _ _ => dist_comm _ _⟩ (Sym2.map f e) =
      Sym2.lift ⟨fun x y : strictDiameterBlock A hUltra hDpos q => dist (x : X) y,
        fun _ _ => dist_comm _ _⟩ e) e ?_
    intro u v
    simp only [Sym2.map_mk]
    rfl
  simpa [hmap] using hlen

private theorem induced_strict_diameter_block_threshold_reachable_iff {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hDpos : 0 < Metric.diam (A : Set X))
    (hA : 2 ≤ A.card)
    {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) (t : ℝ) (ht : 0 ≤ t)
    {x y : strictDiameterBlock A hUltra hDpos q} :
    (thresholdSubtree (strictDiameterBlock A hUltra hDpos q)
      (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)) t).Reachable x y ↔
        dist (x : X) y ≤ t := by
  classical
  let B := strictDiameterBlock A hUltra hDpos q
  let H := T.induce (B : Set A)
  let hUltra' : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x x.property y y.property z z.property
  let hT' := minimum_tree_induce_strict_diameter_block_isTree A hUltra hA hDpos hT hmin q
  change (thresholdSubtree B H t).Reachable x y ↔ dist (x : X) y ≤ t
  constructor
  · rintro ⟨w⟩
    let w' := w.mapLe (SimpleGraph.deleteEdges_le _)
    apply ultrametric_dist_le_of_walk_edges_le B hUltra' t ht w'
    intro e he
    have hEdges : w'.edges = w.edges := by
      dsimp [w']
      exact w.edges_mapLe_eq_edges _
    have hmem : e ∈ (thresholdSubtree B H t).edgeSet :=
      w.edges_subset_edgeSet (hEdges ▸ he)
    have hmem' : e ∈ H.edgeSet ∧ ¬ t < Sym2.lift
        ⟨fun u v : B => dist (u : X) v, fun _ _ => dist_comm _ _⟩ e := by
      simpa [thresholdSubtree, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
        Subtype.dist_eq] using hmem
    exact le_of_not_gt hmem'.2
  · intro hxy
    obtain ⟨p, hp, -⟩ := hT'.existsUnique_path x y
    have hpEdges := (induced_strict_diameter_block_path_edges_le
      hUltra hDpos hT hmin q t ht p hp hxy)
    exact ⟨p.toDeleteEdges _ (by
      intro e he hdel
      exact (not_lt_of_ge (hpEdges e he)) hdel)⟩

private theorem threshold_subtree_edge_count_add_quotient_card_of_reachable_iff
    {X : Type*} [MetricSpace X] {A : Finset X}
    {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree) (t : ℝ)
    (S : Setoid A)
    (hreach : ∀ x y : A,
      (thresholdSubtree A T t).Reachable x y ↔ S.r x y)
    [Fintype (Quotient S)]
    [Fintype ((thresholdSubtree A T t).edgeSet)]
    [Fintype ((thresholdSubtree A T t).ConnectedComponent)] :
    ((thresholdSubtree A T t).edgeFinset).card + Fintype.card (Quotient S) = Fintype.card A := by
  classical
  let H := thresholdSubtree A T t
  have hacyc : H.IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le _) hT.isAcyclic
  have hforest := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hedge : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset H.edgeFinset, H.coe_edgeFinset]
  let e : Quotient S ≃ Quotient H.reachableSetoid :=
    Quotient.congr (Equiv.refl A) (fun x y => by
      change S.r x y ↔ H.Reachable x y
      exact (hreach x y).symm)
  have e' : H.ConnectedComponent ≃ Quotient S := e.symm
  rw [hedge, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hforest
  have hcomp := Fintype.card_congr e'
  rw [hcomp] at hforest
  simpa [H] using hforest

private theorem induced_block_threshold_edge_card_eq_minimum {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hDpos : 0 < Metric.diam (A : Set X))
    (hA : 2 ≤ A.card) {T : SimpleGraph A} [Fintype T.edgeSet]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))
    (S : SimpleGraph (strictDiameterBlock A hUltra hDpos q)) [Fintype S.edgeSet]
    (hS : S.IsTree)
    (hSmin : ∀ (S' : SimpleGraph (strictDiameterBlock A hUltra hDpos q))
      [Fintype S'.edgeSet], S'.IsTree →
      ∏ e ∈ S.edgeFinset,
        ultrametricTreeEdgeLength (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) ≤
      ∏ e ∈ S'.edgeFinset,
        ultrametricTreeEdgeLength (e : Sym2 (strictDiameterBlock A hUltra hDpos q)))
    (t : ℝ) (ht : 0 ≤ t) :
    Nat.card (thresholdSubtree (strictDiameterBlock A hUltra hDpos q)
      (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)) t).edgeSet =
    Nat.card (thresholdSubtree (strictDiameterBlock A hUltra hDpos q) S t).edgeSet := by
  classical
  let B := strictDiameterBlock A hUltra hDpos q
  let U : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist x z ≤ max (dist x y) (dist y z) := by
    intro x hx y hy z hz
    exact hUltra x x.property y y.property z z.property
  let T' := T.induce (B : Set A)
  have hT' : T'.IsTree := minimum_tree_induce_strict_diameter_block_isTree
    A hUltra hA hDpos hT hmin q
  let R := ultrametricThresholdSetoid B U t ht
  have hR : ∀ x y : B, R.r x y ↔ dist (x : X) y ≤ t := by
    intro x y
    rfl
  let : Fintype (Quotient R) := Fintype.ofFinite _
  let : Fintype (thresholdSubtree B T' t).edgeSet := Fintype.ofFinite _
  let : Fintype ((thresholdSubtree B T' t).ConnectedComponent) := Fintype.ofFinite _
  let : Fintype (thresholdSubtree B S t).edgeSet := Fintype.ofFinite _
  let : Fintype ((thresholdSubtree B S t).ConnectedComponent) := Fintype.ofFinite _
  have hreachT : ∀ x y : B, (thresholdSubtree B T' t).Reachable x y ↔ R.r x y := by
    intro x y
    exact (induced_strict_diameter_block_threshold_reachable_iff
      hUltra hDpos hA hT hmin q t ht).trans (hR x y).symm
  have hreachS : ∀ x y : B, (thresholdSubtree B S t).Reachable x y ↔ R.r x y := by
    intro x y
    exact (thresholdSubtree_reachable_iff hS hSmin U t ht).trans (hR x y).symm
  have hcountT := threshold_subtree_edge_count_add_quotient_card_of_reachable_iff
    hT' t R hreachT
  have hcountS := threshold_subtree_edge_count_add_class_count hS hSmin U t ht R hR
  change (thresholdSubtree B S t).edgeFinset.card + Fintype.card (Quotient R) =
    Fintype.card B at hcountS
  have hcards : (thresholdSubtree B T' t).edgeFinset.card =
      (thresholdSubtree B S t).edgeFinset.card := by omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet, SimpleGraph.card_edgeSet]
  exact hcards


private noncomputable def ultrametricLiftFinset {X : Type*} [DecidableEq X] {A B : Finset X}
    (_hBA : B ⊆ A) : Finset A := by
  classical
  exact Finset.univ.filter (fun x : A => (x : X) ∈ B)

private theorem mem_ultrametricLiftFinset {X : Type*} [DecidableEq X] {A B : Finset X} (hBA : B ⊆ A)
    (x : A) : x ∈ ultrametricLiftFinset hBA ↔ (x : X) ∈ B := by
  classical
  simp [ultrametricLiftFinset]

private theorem ultrametricLift_image_card {X : Type*} [DecidableEq X]
    {A B : Finset X} (hBA : B ⊆ A) (S : Setoid A) [DecidableEq (Quotient S)] :
    (B.attach.image (fun x : B =>
      Quotient.mk S (⟨x, hBA x.property⟩ : A))).card =
      ((ultrametricLiftFinset hBA).image (Quotient.mk S)).card := by
  classical
  apply congrArg Finset.card
  ext q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨x, hBA x.property⟩, ?_, rfl⟩
    exact (mem_ultrametricLiftFinset hBA _).2 x.property
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, hq⟩
    have hxB : (x : X) ∈ B := (mem_ultrametricLiftFinset hBA x).1 hx
    refine Finset.mem_image.mpr ⟨⟨x, hxB⟩, Finset.mem_attach _ _, ?_⟩
    apply hq.trans
    congr 1

private theorem quotient_card_eq_image_card {α β : Type*} [DecidableEq β]
    (S : Setoid α) [Fintype (Quotient S)] [DecidableEq (Quotient S)]
    (B : Finset β) (j : B → α) (R : Setoid B) [Fintype (Quotient R)]
    (hR : ∀ x y : B, R.r x y ↔ S.r (j x) (j y)) :
    Fintype.card (Quotient R) =
      (B.attach.image (fun x : B => Quotient.mk S (j x))).card := by
  classical
  let Q := B.attach.image (fun x : B => Quotient.mk S (j x))
  let f : Quotient R → {q : Quotient S // q ∈ Q} :=
    Quotient.lift (fun x : B =>
      ⟨Quotient.mk S (j x), Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, rfl⟩⟩)
      (by
        intro x y hxy
        apply Subtype.ext
        exact Quotient.sound ((hR x y).mp hxy))
  have hInj : Function.Injective f := by
    intro a b hab
    revert hab
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    apply Quotient.sound
    have hquot : Quotient.mk S (j x) = Quotient.mk S (j y) := by
      simpa [f] using congrArg Subtype.val hxy
    exact (hR x y).mpr (Quotient.exact hquot)
  have hSurj : Function.Surjective f := by
    intro q
    rcases Finset.mem_image.mp q.property with ⟨x, hx, hq⟩
    refine ⟨Quotient.mk R x, ?_⟩
    apply Subtype.ext
    exact hq
  have e : Quotient R ≃ {q : Quotient S // q ∈ Q} := Equiv.ofBijective f ⟨hInj, hSurj⟩
  rw [Fintype.card_congr e, Fintype.card_coe]

private noncomputable def ultrametricAdjustedClassCard {X : Type*} [MetricSpace X]
    {A : Finset X} (S : Setoid A) : ℕ :=
  if Nat.card (Quotient S) = 1 then 0 else Nat.card (Quotient S)

private theorem ultrametricAdjustedClassCard_eq_image_card {X : Type*} [MetricSpace X]
    [DecidableEq X] {A B : Finset X} (hBA : B ⊆ A)
    (hUltraA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hUltraB : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t)
    [Fintype (Quotient (ultrametricThresholdSetoid A hUltraA t ht))]
    [DecidableEq (Quotient (ultrametricThresholdSetoid A hUltraA t ht))] :
    ultrametricAdjustedClassCard (ultrametricThresholdSetoid B hUltraB t ht) =
      if (B.attach.image (fun x : B =>
        Quotient.mk (ultrametricThresholdSetoid A hUltraA t ht)
          (⟨x, hBA x.property⟩ : A))).card = 1 then 0 else
        (B.attach.image (fun x : B =>
          Quotient.mk (ultrametricThresholdSetoid A hUltraA t ht)
            (⟨x, hBA x.property⟩ : A))).card := by
  classical
  let S := ultrametricThresholdSetoid A hUltraA t ht
  let R := ultrametricThresholdSetoid B hUltraB t ht
  let : Fintype (Quotient R) := Fintype.ofFinite _
  have hcard : Nat.card (Quotient R) = (B.attach.image
      (fun x : B => Quotient.mk S (⟨x, hBA x.property⟩ : A))).card := by
    rw [Nat.card_eq_fintype_card, quotient_card_eq_image_card S B
      (fun x : B => ⟨x, hBA x.property⟩) R (fun _ _ => Iff.rfl)]
  simp only [S, R, ultrametricAdjustedClassCard, hcard]

private theorem ultrametricThresholdList_getD_nonneg {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (i : ℕ) :
    0 ≤ (ultrametricThresholdList A).getD i (Metric.diam (A : Set X)) := by
  classical
  let L := ultrametricThresholdList A
  let R := Metric.diam (A : Set X)
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem (l := L) (d := R) hi]
    rw [← List.get_eq_getElem (i := ⟨i, hi⟩)]
    have hm := List.get_mem L ⟨i, hi⟩
    simp only [L, ultrametricThresholdList, Finset.mem_sort,
      Finset.mem_union] at hm
    rcases hm with hdist | hdiam
    · rcases Finset.mem_image.mp hdist with ⟨⟨x, y⟩, -, hp⟩
      have hp' : dist x y = L.get ⟨i, hi⟩ := by
        simpa only [L, ultrametricThresholdList] using hp
      rw [← hp']
      exact dist_nonneg
    · rcases Finset.mem_singleton.mp hdiam with hp
      have hp' : L.get ⟨i, hi⟩ = Metric.diam (A : Set X) := by
        simpa only [L, ultrametricThresholdList] using hp
      rw [hp']
      exact Metric.diam_nonneg
  · rw [List.getD_eq_default (l := L) (d := R) (le_of_not_gt hi)]
    exact Metric.diam_nonneg

private theorem ultrametricThresholdList_getD_zero {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (hA : A.Nonempty) :
    (ultrametricThresholdList A).getD 0 (Metric.diam (A : Set X)) = 0 := by
  classical
  let V := (Finset.univ.image fun p : A × A => dist p.1 p.2) ∪
    {Metric.diam (A : Set X)}
  let a : A := ⟨Classical.choose hA, Classical.choose_spec hA⟩
  have hzero : 0 ∈ V := by
    dsimp [V]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(a, a), Finset.mem_univ _, by simp⟩
  have hV : V.Nonempty := ⟨0, hzero⟩
  have hmin_nonneg : 0 ≤ V.min' hV := by
    have hm := Finset.min'_mem V hV
    rcases Finset.mem_union.mp hm with hdist | hdiam
    · rcases Finset.mem_image.mp hdist with ⟨p, -, hp⟩
      rw [← hp]
      exact dist_nonneg
    · have heq := Finset.mem_singleton.mp hdiam
      rw [heq]
      exact Metric.diam_nonneg
  have hmin_le : V.min' hV ≤ 0 := Finset.min'_le V 0 hzero
  have hmin : V.min' hV = 0 := le_antisymm hmin_le hmin_nonneg
  have hlen : 0 < V.sort.length := by
    rw [Finset.length_sort]
    exact Finset.card_pos.mpr hV
  change V.sort.getD 0 (Metric.diam (A : Set X)) = 0
  rw [List.getD_eq_getElem (l := V.sort (· ≤ ·))
    (d := Metric.diam (A : Set X)) hlen]
  exact (Finset.sorted_zero_eq_min' (s := V) (h := hlen)).trans hmin

private theorem threshold_zero_quotient_card_eq_card {X : Type*} [MetricSpace X]
    [DecidableEq X] (B : Finset X)
    (hUltra : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist x z ≤ max (dist x y) (dist y z)) :
    Nat.card (Quotient (ultrametricThresholdSetoid B hUltra 0 (by positivity))) = B.card := by
  classical
  let S := ultrametricThresholdSetoid B hUltra 0 (by positivity)
  let R : Setoid B := {
    r := fun x y => x = y
    iseqv := ⟨by intro x; rfl, by intro x y h; exact h.symm,
      by intro x y z h₁ h₂; exact h₁.trans h₂⟩ }
  let : Fintype (Quotient S) := Fintype.ofFinite _
  let : Fintype (Quotient R) := Fintype.ofFinite _
  have hrel : ∀ x y : B, S.r x y ↔ R.r x y := by
    intro x y
    change dist (x : X) y ≤ 0 ↔ x = y
    constructor
    · intro h
      apply Subtype.ext
      exact dist_eq_zero.mp (le_antisymm h (dist_nonneg))
    · intro h
      subst y
      simp
  let e₁ : Quotient S ≃ Quotient R := Quotient.congr (Equiv.refl B) hrel
  let e₂ : Quotient R ≃ B := by
    refine ⟨Quotient.lift id (by intro x y h; exact h), Quotient.mk R, ?_, ?_⟩
    · intro q
      refine Quotient.inductionOn q ?_
      intro x
      rfl
    · intro x
      rfl
  calc
    Nat.card (Quotient S) = Fintype.card (Quotient S) := by rw [Nat.card_eq_fintype_card]
    _ = Fintype.card (Quotient R) := Fintype.card_congr e₁
    _ = Fintype.card B := Fintype.card_congr e₂
    _ = B.card := by simp

private noncomputable def ultrametricAdjustedClassCardAt {X : Type*} [MetricSpace X]
    [DecidableEq X] (A B : Finset X)
    (hUltra : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist x z ≤ max (dist x y) (dist y z)) (i : ℕ) : ℕ := by
  classical
  let t := (ultrametricThresholdList A).getD i (Metric.diam (A : Set X))
  let S := ultrametricThresholdSetoid B hUltra t
    (ultrametricThresholdList_getD_nonneg A i)
  exact ultrametricAdjustedClassCard S

private theorem ultrametricAdjustedClassCardAt_zero_eq_card {X : Type*} [MetricSpace X]
    [DecidableEq X] {A B : Finset X} (hA : A.Nonempty)
    (hUltraB : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist x z ≤ max (dist x y) (dist y z)) (hBcard : 2 ≤ B.card) :
    ultrametricAdjustedClassCardAt A B hUltraB 0 = B.card := by
  classical
  have hzero := ultrametricThresholdList_getD_zero hA
  change ultrametricAdjustedClassCard (ultrametricThresholdSetoid B hUltraB
    ((ultrametricThresholdList A).getD 0 (Metric.diam (A : Set X)))
    (ultrametricThresholdList_getD_nonneg A 0)) = B.card
  simp only [hzero]
  have hquot := threshold_zero_quotient_card_eq_card B hUltraB
  unfold ultrametricAdjustedClassCard
  rw [hquot]
  split_ifs with h
  · omega
  · rfl

private theorem ultrametricThresholdList_getD_mono {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X) (i : ℕ) :
    (ultrametricThresholdList A).getD i (Metric.diam (A : Set X)) ≤
      (ultrametricThresholdList A).getD (i + 1) (Metric.diam (A : Set X)) := by
  classical
  let L := ultrametricThresholdList A
  let D := Metric.diam (A : Set X)
  have hsorted := ultrametricThresholdList_sorted A
  by_cases hi : i < L.length
  · by_cases hi' : i + 1 < L.length
    · rw [List.getD_eq_getElem (l := L) (d := D) hi,
        List.getD_eq_getElem (l := L) (d := D) hi']
      rw [← List.get_eq_getElem (l := L) (i := ⟨i, hi⟩),
        ← List.get_eq_getElem (l := L) (i := ⟨i + 1, hi'⟩)]
      exact hsorted.strictMono_get.monotone (by simp)
    · rw [List.getD_eq_getElem (l := L) (d := D) hi,
        List.getD_eq_default (l := L) (d := D) (Nat.le_of_not_gt hi')]
      exact ultrametricThresholdList_le_diam A (List.get_mem L ⟨i, hi⟩)
  · have hi' : L.length ≤ i := Nat.le_of_not_gt hi
    rw [List.getD_eq_default (l := L) (d := D) hi',
      List.getD_eq_default (l := L) (d := D) (by omega)]

private theorem ultrametricThresholdList_getD_pos_of_pos {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (hAcard : 2 ≤ A.card) {i : ℕ} (hi : 0 < i) :
    0 < (ultrametricThresholdList A).getD i (Metric.diam (A : Set X)) := by
  classical
  let L := ultrametricThresholdList A
  let D := Metric.diam (A : Set X)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega : 0 < A.card)
  by_cases hi' : i < L.length
  · have hlen : 0 < L.length := lt_of_le_of_lt (Nat.zero_le i) hi'
    have hzero := ultrametricThresholdList_getD_zero hA
    have hfirst : L.get ⟨0, hlen⟩ = 0 := by
      rw [List.getD_eq_getElem (l := L) (d := D) hlen] at hzero
      rw [← List.get_eq_getElem (l := L) (i := ⟨0, hlen⟩)] at hzero
      exact hzero
    rw [List.getD_eq_getElem (l := L) (d := D) hi']
    rw [← List.get_eq_getElem (l := L) (i := ⟨i, hi'⟩)]
    have hfin : (⟨0, hlen⟩ : Fin L.length) < ⟨i, hi'⟩ := Fin.mk_lt_mk.mpr hi
    have hlt := (ultrametricThresholdList_sorted A).strictMono_get hfin
    linarith
  · rw [List.getD_eq_default (l := L) (d := D) (Nat.le_of_not_gt hi')]
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) hx hy)

private theorem ultrametricThresholdList_log_gap_nonneg {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (hAcard : 2 ≤ A.card) {i : ℕ} (hi : 0 < i) :
    0 ≤ Real.log ((ultrametricThresholdList A).getD (i + 1)
        (Metric.diam (A : Set X))) -
      Real.log ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X))) := by
  have hpos := ultrametricThresholdList_getD_pos_of_pos hAcard hi
  have hmono := ultrametricThresholdList_getD_mono A i
  exact sub_nonneg.mpr (Real.log_le_log hpos hmono)

private theorem pairwise_union_adjusted_class_card_bound_at {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (P Q R : Finset X) (hPA : P ⊆ A) (hQA : Q ⊆ A) (hRA : R ⊆ A)
    (hcover : (P ∪ Q) ∪ R = A)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hRP : Disjoint R P)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hR : R.Nonempty) (i : ℕ) :
    ultrametricAdjustedClassCardAt A (P ∪ Q)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hPA hQA hx)
          y (Finset.union_subset hPA hQA hy) z (Finset.union_subset hPA hQA hz)) i +
      ultrametricAdjustedClassCardAt A (Q ∪ R)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hQA hRA hx)
          y (Finset.union_subset hQA hRA hy) z (Finset.union_subset hQA hRA hz)) i +
      ultrametricAdjustedClassCardAt A (R ∪ P)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hRA hPA hx)
          y (Finset.union_subset hRA hPA hy) z (Finset.union_subset hRA hPA hz)) i ≥
      2 * ultrametricAdjustedClassCardAt A A hUltra i := by
  classical
  let t := (ultrametricThresholdList A).getD i (Metric.diam (A : Set X))
  have ht := ultrametricThresholdList_getD_nonneg A i
  let S := ultrametricThresholdSetoid A hUltra t ht
  let : Fintype (Quotient S) := Fintype.ofFinite _
  let P' := ultrametricLiftFinset hPA
  let Q' := ultrametricLiftFinset hQA
  let R' := ultrametricLiftFinset hRA
  have hcover' : P' ∪ Q' ∪ R' = Finset.univ := by
    ext x
    simp only [P', Q', R', ultrametricLiftFinset, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      have hmem : (x : X) ∈ (P ∪ Q) ∪ R := by
        have heq := congrArg (fun s : Finset X => (x : X) ∈ s) hcover
        exact heq.mpr x.property
      simpa only [Finset.mem_union] using hmem
  have hP' : P'.Nonempty := by
    rcases hP with ⟨x, hx⟩
    exact ⟨⟨x, hPA hx⟩, (mem_ultrametricLiftFinset hPA _).2 hx⟩
  have hQ' : Q'.Nonempty := by
    rcases hQ with ⟨x, hx⟩
    exact ⟨⟨x, hQA hx⟩, (mem_ultrametricLiftFinset hQA _).2 hx⟩
  have hR' : R'.Nonempty := by
    rcases hR with ⟨x, hx⟩
    exact ⟨⟨x, hRA hx⟩, (mem_ultrametricLiftFinset hRA _).2 hx⟩
  let U12 := P ∪ Q
  let U23 := Q ∪ R
  let U31 := R ∪ P
  have hU12A : U12 ⊆ A := Finset.union_subset hPA hQA
  have hU23A : U23 ⊆ A := Finset.union_subset hQA hRA
  have hU31A : U31 ⊆ A := Finset.union_subset hRA hPA
  have hU12card : 2 ≤ U12.card := by
    have hp := Finset.card_pos.mpr hP
    have hq := Finset.card_pos.mpr hQ
    rw [Finset.card_union_of_disjoint hPQ]
    omega
  have hU23card : 2 ≤ U23.card := by
    have hq := Finset.card_pos.mpr hQ
    have hr := Finset.card_pos.mpr hR
    rw [Finset.card_union_of_disjoint hQR]
    omega
  have hU31card : 2 ≤ U31.card := by
    have hr := Finset.card_pos.mpr hR
    have hp := Finset.card_pos.mpr hP
    rw [Finset.card_union_of_disjoint hRP]
    omega
  have hUltra12 : ∀ x ∈ U12, ∀ y ∈ U12, ∀ z ∈ U12,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU12A hx) y (hU12A hy) z (hU12A hz)
  have hUltra23 : ∀ x ∈ U23, ∀ y ∈ U23, ∀ z ∈ U23,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU23A hx) y (hU23A hy) z (hU23A hz)
  have hUltra31 : ∀ x ∈ U31, ∀ y ∈ U31, ∀ z ∈ U31,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU31A hx) y (hU31A hy) z (hU31A hz)
  have hLift12 : ultrametricLiftFinset hU12A = P' ∪ Q' := by
    ext x
    simp [P', Q', U12, ultrametricLiftFinset, Finset.mem_union]
  have hLift23 : ultrametricLiftFinset hU23A = Q' ∪ R' := by
    ext x
    simp [Q', R', U23, ultrametricLiftFinset, Finset.mem_union]
  have hLift31 : ultrametricLiftFinset hU31A = R' ∪ P' := by
    ext x
    simp [R', P', U31, ultrametricLiftFinset, Finset.mem_union]
  have hImage12 : (U12.attach.image (fun x : U12 =>
      Quotient.mk S (⟨x, hU12A x.property⟩ : A))).card =
      ((P' ∪ Q').image (Quotient.mk S)).card := by
    calc
      _ = ((ultrametricLiftFinset hU12A).image (Quotient.mk S)).card := by
        exact ultrametricLift_image_card hU12A S
      _ = _ := congrArg (fun B : Finset A => (B.image (Quotient.mk S)).card) hLift12
  have hImage23 : (U23.attach.image (fun x : U23 =>
      Quotient.mk S (⟨x, hU23A x.property⟩ : A))).card =
      ((Q' ∪ R').image (Quotient.mk S)).card := by
    calc
      _ = ((ultrametricLiftFinset hU23A).image (Quotient.mk S)).card := by
        exact ultrametricLift_image_card hU23A S
      _ = _ := congrArg (fun B : Finset A => (B.image (Quotient.mk S)).card) hLift23
  have hImage31 : (U31.attach.image (fun x : U31 =>
      Quotient.mk S (⟨x, hU31A x.property⟩ : A))).card =
      ((R' ∪ P').image (Quotient.mk S)).card := by
    calc
      _ = ((ultrametricLiftFinset hU31A).image (Quotient.mk S)).card := by
        exact ultrametricLift_image_card hU31A S
      _ = _ := congrArg (fun B : Finset A => (B.image (Quotient.mk S)).card) hLift31
  have hAt12 : ultrametricAdjustedClassCardAt A U12 hUltra12 i =
      (if ((P' ∪ Q').image (Quotient.mk S)).card = 1 then 0
        else ((P' ∪ Q').image (Quotient.mk S)).card) := by
    have h := ultrametricAdjustedClassCard_eq_image_card hU12A hUltra hUltra12 t ht
    simpa [ultrametricAdjustedClassCardAt, S, t, hImage12] using h
  have hAt23 : ultrametricAdjustedClassCardAt A U23 hUltra23 i =
      (if ((Q' ∪ R').image (Quotient.mk S)).card = 1 then 0
        else ((Q' ∪ R').image (Quotient.mk S)).card) := by
    have h := ultrametricAdjustedClassCard_eq_image_card hU23A hUltra hUltra23 t ht
    simpa [ultrametricAdjustedClassCardAt, S, t, hImage23] using h
  have hAt31 : ultrametricAdjustedClassCardAt A U31 hUltra31 i =
      (if ((R' ∪ P').image (Quotient.mk S)).card = 1 then 0
        else ((R' ∪ P').image (Quotient.mk S)).card) := by
    have h := ultrametricAdjustedClassCard_eq_image_card hU31A hUltra hUltra31 t ht
    simpa [ultrametricAdjustedClassCardAt, S, t, hImage31] using h
  have hAtA : ultrametricAdjustedClassCardAt A A hUltra i =
      (if Fintype.card (Quotient S) = 1 then 0 else Fintype.card (Quotient S)) := by
    simp [ultrametricAdjustedClassCardAt, S, t, ultrametricAdjustedClassCard,
      Nat.card_eq_fintype_card]
  by_cases hcard : Fintype.card (Quotient S) = 1
  · simp [hAtA, hcard]
  · have hnonempty : Nonempty (Quotient S) := by
      rcases hP with ⟨p, hp⟩
      exact ⟨Quotient.mk S (⟨p, hPA hp⟩ : A)⟩
    have hcard2 : 2 ≤ Fintype.card (Quotient S) := by
      have hpos : 0 < Fintype.card (Quotient S) := Fintype.card_pos_iff.mpr hnonempty
      omega
    have hcount := pairwise_union_quotient_class_count_bound S P' Q' R'
      hcover' hP' hQ' hR' hcard2
    rw [hAt12, hAt23, hAt31, hAtA]
    simpa only [ite_eq_right hcard] using hcount

private theorem pairwise_union_card_sum_eq_of_partition {X : Type*} [DecidableEq X]
    (A P Q R : Finset X) (hcover : (P ∪ Q) ∪ R = A)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hRP : Disjoint R P) :
    (P ∪ Q).card + (Q ∪ R).card + (R ∪ P).card = 2 * A.card := by
  have hPQR : ((P ∪ Q) ∪ R).card = A.card := by rw [hcover]
  have hPR : Disjoint (P ∪ Q) R := by
    rw [Finset.disjoint_union_left]
    exact ⟨hRP.symm, hQR⟩
  have hPQR' : ((P ∪ Q) ∪ R).card = P.card + Q.card + R.card := by
    calc
      ((P ∪ Q) ∪ R).card = (P ∪ Q).card + R.card :=
        Finset.card_union_of_disjoint hPR
      _ = P.card + Q.card + R.card := by
        rw [Finset.card_union_of_disjoint hPQ]
  have h12 := Finset.card_union_of_disjoint hPQ
  have h23 := Finset.card_union_of_disjoint hQR
  have h31 := Finset.card_union_of_disjoint hRP
  omega

/-- If three disjoint nonempty blocks partition a finite set, then their adjusted
pairwise-union counts have no singleton correction and sum to twice the total count. -/
private theorem pairwise_union_adjusted_count_eq_of_partition {Q : Type*} [Fintype Q]
    [DecidableEq Q] (s₁ s₂ s₃ : Finset Q)
    (hcover : s₁ ∪ s₂ ∪ s₃ = Finset.univ)
    (h₁₂ : Disjoint s₁ s₂) (h₂₃ : Disjoint s₂ s₃) (h₃₁ : Disjoint s₃ s₁)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (h₃ : s₃.Nonempty) :
    (if (s₁ ∪ s₂).card = 1 then 0 else (s₁ ∪ s₂).card) +
      (if (s₂ ∪ s₃).card = 1 then 0 else (s₂ ∪ s₃).card) +
      (if (s₃ ∪ s₁).card = 1 then 0 else (s₃ ∪ s₁).card) =
      2 * (Finset.univ : Finset Q).card := by
  have hcard₁₂ : 2 ≤ (s₁ ∪ s₂).card := by
    rw [Finset.card_union_of_disjoint h₁₂]
    have h₁pos : 0 < s₁.card := Finset.card_pos.mpr h₁
    have h₂pos : 0 < s₂.card := Finset.card_pos.mpr h₂
    omega
  have hcard₂₃ : 2 ≤ (s₂ ∪ s₃).card := by
    rw [Finset.card_union_of_disjoint h₂₃]
    have h₂pos : 0 < s₂.card := Finset.card_pos.mpr h₂
    have h₃pos : 0 < s₃.card := Finset.card_pos.mpr h₃
    omega
  have hcard₃₁ : 2 ≤ (s₃ ∪ s₁).card := by
    rw [Finset.card_union_of_disjoint h₃₁]
    have h₃pos : 0 < s₃.card := Finset.card_pos.mpr h₃
    have h₁pos : 0 < s₁.card := Finset.card_pos.mpr h₁
    omega
  have hcards := pairwise_union_card_sum_eq_of_partition Finset.univ s₁ s₂ s₃
    (by simpa using hcover) h₁₂ h₂₃ h₃₁
  simp only [ite_eq_right (by omega : (s₁ ∪ s₂).card ≠ 1),
    ite_eq_right (by omega : (s₂ ∪ s₃).card ≠ 1),
    ite_eq_right (by omega : (s₃ ∪ s₁).card ≠ 1)]
  exact hcards

private theorem pairwise_union_class_image_count_eq_of_saturated_partition
    {α : Type*} [Fintype α] [DecidableEq α] (S : Setoid α)
    [Fintype (Quotient S)] [DecidableEq (Quotient S)]
    (P Q R : Finset α) (hcover : P ∪ Q ∪ R = Finset.univ)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hRP : Disjoint R P)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hR : R.Nonempty)
    (hPsat : ∀ x y : α, S.r x y → (x ∈ P ↔ y ∈ P))
    (hQsat : ∀ x y : α, S.r x y → (x ∈ Q ↔ y ∈ Q))
    (hRsat : ∀ x y : α, S.r x y → (x ∈ R ↔ y ∈ R)) :
    (if ((P ∪ Q).image (Quotient.mk S)).card = 1 then 0
      else ((P ∪ Q).image (Quotient.mk S)).card) +
      (if ((Q ∪ R).image (Quotient.mk S)).card = 1 then 0
        else ((Q ∪ R).image (Quotient.mk S)).card) +
      (if ((R ∪ P).image (Quotient.mk S)).card = 1 then 0
        else ((R ∪ P).image (Quotient.mk S)).card) =
      2 * (if Fintype.card (Quotient S) = 1 then 0
        else Fintype.card (Quotient S)) := by
  classical
  let q : α → Quotient S := Quotient.mk S
  let s₁ := P.image q
  let s₂ := Q.image q
  let s₃ := R.image q
  have hcoverQ : s₁ ∪ s₂ ∪ s₃ = Finset.univ := by
    ext z
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
      have hx : x ∈ P ∪ Q ∪ R := by rw [hcover]; simp
      change q x ∈ (s₁ ∪ s₂) ∪ s₃
      rcases Finset.mem_union.mp hx with hxPQ | hxR
      · rcases Finset.mem_union.mp hxPQ with hxP | hxQ
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x, hxP, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x, hxQ, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxR, rfl⟩)
  have hPQ' : Disjoint s₁ s₂ := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzQ
    rcases Finset.mem_image.mp hzP with ⟨x, hxP, rfl⟩
    rcases Finset.mem_image.mp hzQ with ⟨y, hyQ, hzy⟩
    have hxy : S.r x y := Quotient.exact hzy.symm
    exact (Finset.disjoint_left.mp hPQ) ((hPsat x y hxy).mp hxP) hyQ
  have hQR' : Disjoint s₂ s₃ := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzR
    rcases Finset.mem_image.mp hzQ with ⟨x, hxQ, rfl⟩
    rcases Finset.mem_image.mp hzR with ⟨y, hyR, hzy⟩
    have hxy : S.r x y := Quotient.exact hzy.symm
    exact (Finset.disjoint_left.mp hQR) ((hQsat x y hxy).mp hxQ) hyR
  have hRP' : Disjoint s₃ s₁ := by
    apply Finset.disjoint_left.mpr
    intro z hzR hzP
    rcases Finset.mem_image.mp hzR with ⟨x, hxR, rfl⟩
    rcases Finset.mem_image.mp hzP with ⟨y, hyP, hzy⟩
    have hxy : S.r x y := Quotient.exact hzy.symm
    exact (Finset.disjoint_left.mp hRP) ((hRsat x y hxy).mp hxR) hyP
  have hP' : s₁.Nonempty := hP.image q
  have hQ' : s₂.Nonempty := hQ.image q
  have hR' : s₃.Nonempty := hR.image q
  have hcount := pairwise_union_adjusted_count_eq_of_partition s₁ s₂ s₃
    hcoverQ hPQ' hQR' hRP' hP' hQ' hR'
  have hcardNe : Fintype.card (Quotient S) ≠ 1 := by
    intro hcard
    have hsub : Subsingleton (Quotient S) := by
      rcases Fintype.card_eq_one_iff_nonempty_unique.mp hcard with ⟨u⟩
      exact ⟨fun a b => (u.uniq a).trans (u.uniq b).symm⟩
    rcases hP with ⟨x, hx⟩
    rcases hQ with ⟨y, hy⟩
    have hxy : S.r x y := Quotient.exact (Subsingleton.elim (q x) (q y))
    exact (Finset.disjoint_left.mp hPQ) ((hPsat x y hxy).mp hx) hy
  simpa [s₁, s₂, s₃, q, Finset.image_union, Finset.card_univ, hcardNe] using hcount

private theorem adjusted_pairwise_count_eq_of_middle_merge {Q : Type*} [Fintype Q]
    [DecidableEq Q] (s₁₂ s₂₃ s₃₁ : Finset Q)
    (h₁₂ : s₁₂.card = 1) (h₂₃ : s₂₃ = Finset.univ) (h₃₁ : s₃₁ = Finset.univ) :
    (if s₁₂.card = 1 then 0 else s₁₂.card) +
      (if s₂₃.card = 1 then 0 else s₂₃.card) +
      (if s₃₁.card = 1 then 0 else s₃₁.card) =
      2 * (if (Finset.univ : Finset Q).card = 1 then 0
        else (Finset.univ : Finset Q).card) := by
  rw [h₁₂, h₂₃, h₃₁]
  by_cases hcard : (Finset.univ : Finset Q).card = 1
  · simp [hcard]
  · simp
    omega

private theorem quotient_image_card_eq_one_of_related {α : Type*} [DecidableEq α]
    (S : Setoid α) [DecidableEq (Quotient S)] (B : Finset α) (hB : B.Nonempty)
    (hrel : ∀ x ∈ B, ∀ y ∈ B, S.r x y) :
    (B.image (Quotient.mk S)).card = 1 := by
  classical
  obtain ⟨b, hb⟩ := hB
  have himage : B.image (Quotient.mk S) = {Quotient.mk S b} := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mem_singleton.mpr (Quotient.sound (hrel x hx b hb))
    · intro hz
      have hz' : z = Quotient.mk S b := Finset.mem_singleton.mp hz
      subst z
      exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  rw [himage]
  simp

private theorem quotient_image_eq_univ_of_class_representatives {α : Type*}
    [DecidableEq α] (S : Setoid α) [Fintype (Quotient S)]
    [DecidableEq (Quotient S)] (A B : Finset α)
    (hsurj : ∀ z : Quotient S, ∃ x ∈ A, Quotient.mk S x = z)
    (hrep : ∀ x ∈ A, ∃ y ∈ B, S.r x y) :
    B.image (Quotient.mk S) = Finset.univ := by
  classical
  ext z
  constructor
  · intro _
    simp
  · intro _
    obtain ⟨x, hxA, hxz⟩ := hsurj z
    obtain ⟨y, hyB, hxy⟩ := hrep x hxA
    exact Finset.mem_image.mpr ⟨y, hyB, (Quotient.sound hxy).symm.trans hxz⟩

private theorem pairwise_union_class_image_count_eq_of_middle_block
    {α : Type*} [Fintype α] [DecidableEq α] (S : Setoid α)
    [Fintype (Quotient S)] [DecidableEq (Quotient S)]
    (P Q B C : Finset α) (hcover : B ∪ C = Finset.univ) (hPQ : P ∪ Q = B)
    (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hBrel : ∀ x ∈ B, ∀ y ∈ B, S.r x y) :
    (if ((P ∪ Q).image (Quotient.mk S)).card = 1 then 0
      else ((P ∪ Q).image (Quotient.mk S)).card) +
      (if ((Q ∪ C).image (Quotient.mk S)).card = 1 then 0
        else ((Q ∪ C).image (Quotient.mk S)).card) +
      (if ((C ∪ P).image (Quotient.mk S)).card = 1 then 0
        else ((C ∪ P).image (Quotient.mk S)).card) =
      2 * (if (Finset.univ : Finset (Quotient S)).card = 1 then 0
        else (Finset.univ : Finset (Quotient S)).card) := by
  classical
  let q : α → Quotient S := Quotient.mk S
  have hPB : P ⊆ B := by rw [← hPQ]; exact Finset.subset_union_left
  have hQB : Q ⊆ B := by rw [← hPQ]; exact Finset.subset_union_right
  have hB : B.Nonempty := by
    rcases hP with ⟨x, hx⟩
    exact ⟨x, hPB hx⟩
  have h12 : ((P ∪ Q).image q).card = 1 := by
    rw [show (P ∪ Q).image q = B.image q by rw [hPQ]]
    exact quotient_image_card_eq_one_of_related S B hB hBrel
  have hsurj : ∀ z : Quotient S, ∃ x ∈ (Finset.univ : Finset α), q x = z := by
    intro z
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    exact ⟨x, Finset.mem_univ _, rfl⟩
  have hrepQC : ∀ x ∈ (Finset.univ : Finset α), ∃ y ∈ Q ∪ C, S.r x y := by
    intro x hx
    have hxBC : x ∈ B ∪ C := by rw [hcover]; exact hx
    rcases Finset.mem_union.mp hxBC with hxB | hxC
    · rcases hQ with ⟨y, hy⟩
      exact ⟨y, Finset.mem_union_left C hy, hBrel x hxB y (hQB hy)⟩
    · exact ⟨x, Finset.mem_union_right Q hxC, S.refl x⟩
  have hrepCP : ∀ x ∈ (Finset.univ : Finset α), ∃ y ∈ C ∪ P, S.r x y := by
    intro x hx
    have hxBC : x ∈ B ∪ C := by rw [hcover]; exact hx
    rcases Finset.mem_union.mp hxBC with hxB | hxC
    · rcases hP with ⟨y, hy⟩
      exact ⟨y, Finset.mem_union_right C hy, hBrel x hxB y (hPB hy)⟩
    · exact ⟨x, Finset.mem_union_left P hxC, S.refl x⟩
  have h23 : (Q ∪ C).image q = Finset.univ :=
    quotient_image_eq_univ_of_class_representatives S Finset.univ (Q ∪ C) hsurj hrepQC
  have h31 : (C ∪ P).image q = Finset.univ :=
    quotient_image_eq_univ_of_class_representatives S Finset.univ (C ∪ P) hsurj hrepCP
  exact adjusted_pairwise_count_eq_of_middle_merge
    ((P ∪ Q).image q) ((Q ∪ C).image q) ((C ∪ P).image q)
    h12 h23 h31

private theorem nested_pairwise_adjusted_class_count_eq {α : Type*} [MetricSpace α]
    [Fintype α] [DecidableEq α] (S : Setoid α) [Fintype (Quotient S)]
    [DecidableEq (Quotient S)] (P Q B C : Finset α) (D DB t : ℝ)
    (hS : ∀ x y : α, S.r x y ↔ dist x y ≤ t)
    (hBCcover : B ∪ C = Finset.univ) (hBCdisj : Disjoint B C)
    (hPQcover : P ∪ Q = B) (hPQdisj : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hC : C.Nonempty)
    (hPB : P ⊆ B) (hQB : Q ⊆ B)
    (hBdiam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ DB) (hDBleD : DB ≤ D)
    (hCdiam : ∀ x ∈ C, ∀ y ∈ C, dist x y < D)
    (hCross : ∀ x ∈ B, ∀ y ∈ C, dist x y = D)
    (hPinner : ∀ x ∈ B, ∀ y ∈ B, dist x y < DB → (x ∈ P ↔ y ∈ P))
    (hQinner : ∀ x ∈ B, ∀ y ∈ B, dist x y < DB → (x ∈ Q ↔ y ∈ Q)) :
    (if ((P ∪ Q).image (Quotient.mk S)).card = 1 then 0
      else ((P ∪ Q).image (Quotient.mk S)).card) +
      (if ((Q ∪ C).image (Quotient.mk S)).card = 1 then 0
        else ((Q ∪ C).image (Quotient.mk S)).card) +
      (if ((C ∪ P).image (Quotient.mk S)).card = 1 then 0
        else ((C ∪ P).image (Quotient.mk S)).card) =
      2 * (if Fintype.card (Quotient S) = 1 then 0
        else Fintype.card (Quotient S)) := by
  classical
  have hcover : P ∪ Q ∪ C = Finset.univ := by rw [hPQcover, hBCcover]
  have hQC : Disjoint Q C := by
    apply Finset.disjoint_left.mpr
    intro x hxQ hxC
    exact (Finset.disjoint_left.mp hBCdisj) (hQB hxQ) hxC
  have hCP : Disjoint C P := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxP
    exact (Finset.disjoint_left.mp hBCdisj) (hPB hxP) hxC
  by_cases hlow : t < DB
  · have htD : t < D := lt_of_lt_of_le hlow hDBleD
    have hPsat : ∀ x y : α, S.r x y → (x ∈ P ↔ y ∈ P) := by
      intro x y hxy
      have hdist := hS x y |>.mp hxy
      constructor
      · intro hxP
        have hxB := hPB hxP
        have hyBC : y ∈ B ∨ y ∈ C := by
          have : y ∈ B ∪ C := by rw [hBCcover]; exact Finset.mem_univ _
          exact Finset.mem_union.mp this
        rcases hyBC with hyB | hyC
        · exact (hPinner x hxB y hyB (lt_of_le_of_lt hdist hlow)).mp hxP
        · have hxyD := hCross x hxB y hyC
          rw [hxyD] at hdist
          linarith
      · intro hyP
        have hyB := hPB hyP
        have hxBC : x ∈ B ∨ x ∈ C := by
          have : x ∈ B ∪ C := by rw [hBCcover]; exact Finset.mem_univ _
          exact Finset.mem_union.mp this
        rcases hxBC with hxB | hxC
        · exact (hPinner x hxB y hyB (lt_of_le_of_lt hdist hlow)).mpr hyP
        · have hyxD := hCross y hyB x hxC
          have hxyD : dist x y = D := by simpa [dist_comm] using hyxD
          rw [hxyD] at hdist
          linarith
    have hQsat : ∀ x y : α, S.r x y → (x ∈ Q ↔ y ∈ Q) := by
      intro x y hxy
      have hdist := hS x y |>.mp hxy
      constructor
      · intro hxQ
        have hxB := hQB hxQ
        have hyBC : y ∈ B ∨ y ∈ C := by
          have : y ∈ B ∪ C := by rw [hBCcover]; exact Finset.mem_univ _
          exact Finset.mem_union.mp this
        rcases hyBC with hyB | hyC
        · exact (hQinner x hxB y hyB (lt_of_le_of_lt hdist hlow)).mp hxQ
        · have hxyD := hCross x hxB y hyC
          rw [hxyD] at hdist
          linarith
      · intro hyQ
        have hyB := hQB hyQ
        have hxBC : x ∈ B ∨ x ∈ C := by
          have : x ∈ B ∪ C := by rw [hBCcover]; exact Finset.mem_univ _
          exact Finset.mem_union.mp this
        rcases hxBC with hxB | hxC
        · exact (hQinner x hxB y hyB (lt_of_le_of_lt hdist hlow)).mpr hyQ
        · have hyxD := hCross y hyB x hxC
          have hxyD : dist x y = D := by simpa [dist_comm] using hyxD
          rw [hxyD] at hdist
          linarith
    have hCsat : ∀ x y : α, S.r x y → (x ∈ C ↔ y ∈ C) := by
      intro x y hxy
      have hdist := hS x y |>.mp hxy
      constructor
      · intro hxC
        have hyBC : y ∈ B ∨ y ∈ C := by
          have : y ∈ B ∪ C := by rw [hBCcover]; exact Finset.mem_univ _
          exact Finset.mem_union.mp this
        rcases hyBC with hyB | hyC
        · have hyxD := hCross y hyB x hxC
          have hxyD : dist x y = D := by simpa [dist_comm] using hyxD
          rw [hxyD] at hdist
          linarith
        · exact hyC
      · intro hyC
        have hxBC : x ∈ B ∨ x ∈ C := by
          have : x ∈ B ∪ C := by rw [hBCcover]; exact Finset.mem_univ _
          exact Finset.mem_union.mp this
        rcases hxBC with hxB | hxC
        · have hxyD := hCross x hxB y hyC
          rw [hxyD] at hdist
          linarith
        · exact hxC
    exact pairwise_union_class_image_count_eq_of_saturated_partition S P Q C
      hcover hPQdisj hQC hCP hP hQ hC hPsat hQsat hCsat
  · by_cases hmid : t < D
    · have hBrel : ∀ x ∈ B, ∀ y ∈ B, S.r x y := by
        intro x hx y hy
        apply (hS x y).2
        exact (hBdiam x hx y hy).trans (le_of_not_gt hlow)
      exact pairwise_union_class_image_count_eq_of_middle_block S P Q B C
        hBCcover hPQcover hP hQ hBrel
    · have htD : D ≤ t := le_of_not_gt hmid
      have hAll : ∀ x y : α, S.r x y := by
        intro x y
        apply (hS x y).2
        have hxBC : x ∈ B ∨ x ∈ C := Finset.mem_union.mp (by rw [hBCcover]; simp)
        have hyBC : y ∈ B ∨ y ∈ C := Finset.mem_union.mp (by rw [hBCcover]; simp)
        rcases hxBC with hxB | hxC <;> rcases hyBC with hyB | hyC
        · exact (hBdiam x hxB y hyB).trans (hDBleD.trans htD)
        · rw [hCross x hxB y hyC]
          exact htD
        · rw [dist_comm, hCross y hyB x hxC]
          exact htD
        · exact (le_of_lt (hCdiam x hxC y hyC)).trans htD
      have hUniv : (Finset.univ : Finset α).Nonempty := by
        rcases hP with ⟨x, hx⟩
        exact ⟨x, Finset.mem_univ _⟩
      have hqImage :
          (Finset.univ : Finset α).image (Quotient.mk S) = Finset.univ := by
        ext z
        constructor
        · intro _
          simp
        · intro _
          obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
          exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      have hqcard : Fintype.card (Quotient S) = 1 := by
        have h := quotient_image_card_eq_one_of_related S Finset.univ hUniv
          (by intro x _ y _; exact hAll x y)
        rw [hqImage, Finset.card_univ] at h
        exact h
      have h12 : ((P ∪ Q).image (Quotient.mk S)).card = 1 :=
        quotient_image_card_eq_one_of_related S (P ∪ Q)
          (by rcases hP with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left Q hx⟩)
          (by intro x _ y _; exact hAll x y)
      have h23 : ((Q ∪ C).image (Quotient.mk S)).card = 1 :=
        quotient_image_card_eq_one_of_related S (Q ∪ C)
          (by rcases hQ with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left C hx⟩)
          (by intro x _ y _; exact hAll x y)
      have h31 : ((C ∪ P).image (Quotient.mk S)).card = 1 :=
        quotient_image_card_eq_one_of_related S (C ∪ P)
          (by rcases hC with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left P hx⟩)
          (by intro x _ y _; exact hAll x y)
      simp [h12, h23, h31, hqcard]

/-- Any finite set with at least three elements admits a three-block partition whose adjusted
pairwise-union counts sum exactly to twice its cardinality. -/
private theorem exists_three_block_partition_adjusted_count_eq {Q : Type*} [Fintype Q]
    [DecidableEq Q] (hcard : 2 < Fintype.card Q) :
    ∃ s₁ s₂ s₃ : Finset Q,
      s₁ ∪ s₂ ∪ s₃ = Finset.univ ∧ Disjoint s₁ s₂ ∧ Disjoint s₂ s₃ ∧
      Disjoint s₃ s₁ ∧ s₁.Nonempty ∧ s₂.Nonempty ∧ s₃.Nonempty ∧
      (if (s₁ ∪ s₂).card = 1 then 0 else (s₁ ∪ s₂).card) +
        (if (s₂ ∪ s₃).card = 1 then 0 else (s₂ ∪ s₃).card) +
        (if (s₃ ∪ s₁).card = 1 then 0 else (s₃ ∪ s₁).card) =
        2 * (Finset.univ : Finset Q).card := by
  classical
  have hcard' : 2 < (Finset.univ : Finset Q).card := by simpa using hcard
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    (Finset.two_lt_card_iff (s := (Finset.univ : Finset Q))).mp hcard'
  let s₁ : Finset Q := {a}
  let s₂ : Finset Q := {b}
  let s₃ : Finset Q := Finset.univ \ {a, b}
  have hcover : s₁ ∪ s₂ ∪ s₃ = Finset.univ := by
    ext x
    simp only [s₁, s₂, s₃, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have h₁₂ : Disjoint s₁ s₂ := by
    apply Finset.disjoint_left.mpr
    intro x hx₁ hx₂
    have hx₁' : x = a := Finset.mem_singleton.mp hx₁
    have hx₂' : x = b := Finset.mem_singleton.mp hx₂
    exact hab (hx₁'.symm.trans hx₂')
  have h₂₃ : Disjoint s₂ s₃ := by
    apply Finset.disjoint_left.mpr
    intro x hx₂ hx₃
    have hx₂' : x = b := Finset.mem_singleton.mp hx₂
    have hx₃' : x ∉ ({a, b} : Finset Q) := (Finset.mem_sdiff.mp hx₃).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃'
    exact hx₃'.2 hx₂'
  have h₃₁ : Disjoint s₃ s₁ := by
    apply Finset.disjoint_left.mpr
    intro x hx₃ hx₁
    have hx₃' : x ∉ ({a, b} : Finset Q) := (Finset.mem_sdiff.mp hx₃).2
    have hx₁' : x = a := Finset.mem_singleton.mp hx₁
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃'
    exact hx₃'.1 hx₁'
  have h₁ : s₁.Nonempty := ⟨a, by simp [s₁]⟩
  have h₂ : s₂.Nonempty := ⟨b, by simp [s₂]⟩
  have h₃ : s₃.Nonempty := ⟨c, by
    simp only [s₃, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hac h.symm, fun h => hbc h.symm⟩⟩
  refine ⟨s₁, s₂, s₃, hcover, h₁₂, h₂₃, h₃₁, h₁, h₂, h₃, ?_⟩
  exact pairwise_union_adjusted_count_eq_of_partition s₁ s₂ s₃ hcover
    h₁₂ h₂₃ h₃₁ h₁ h₂ h₃

/-- A finite set with at least three equivalence classes can be partitioned into three
nonempty unions of classes. -/
private theorem exists_three_class_union_partition {X : Type*} [DecidableEq X]
    (A : Finset X) (S : Setoid A) [Fintype (Quotient S)] [DecidableEq (Quotient S)]
    (hcard : 2 < Fintype.card (Quotient S)) :
    ∃ P Q R : Finset A,
      P ∪ Q ∪ R = Finset.univ ∧ Disjoint P Q ∧ Disjoint Q R ∧ Disjoint R P ∧
      P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty ∧
      (∀ x y : A, S.r x y → (x ∈ P ↔ y ∈ P)) ∧
      (∀ x y : A, S.r x y → (x ∈ Q ↔ y ∈ Q)) ∧
      (∀ x y : A, S.r x y → (x ∈ R ↔ y ∈ R)) ∧
      (if ((P ∪ Q).image (Quotient.mk S)).card = 1 then 0
        else ((P ∪ Q).image (Quotient.mk S)).card) +
        (if ((Q ∪ R).image (Quotient.mk S)).card = 1 then 0
          else ((Q ∪ R).image (Quotient.mk S)).card) +
        (if ((R ∪ P).image (Quotient.mk S)).card = 1 then 0
          else ((R ∪ P).image (Quotient.mk S)).card) =
        2 * Fintype.card (Quotient S) := by
  classical
  have hcard' : 2 < (Finset.univ : Finset (Quotient S)).card := by simpa using hcard
  obtain ⟨a, b, c, -, -, -, hab, hac, hbc⟩ :=
    (Finset.two_lt_card_iff (s := (Finset.univ : Finset (Quotient S)))).mp hcard'
  let q : A → Quotient S := Quotient.mk S
  let P : Finset A := Finset.univ.filter (fun x => q x = a)
  let Q : Finset A := Finset.univ.filter (fun x => q x = b)
  let R : Finset A := Finset.univ \ (P ∪ Q)
  have hcover : P ∪ Q ∪ R = Finset.univ := by
    ext x
    simp only [P, Q, R, q, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    tauto
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    have hp := (Finset.mem_filter.mp hxP).2
    have hq := (Finset.mem_filter.mp hxQ).2
    exact hab (hp.symm.trans hq)
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro x hxQ hxR
    have hxnot := (Finset.mem_sdiff.mp hxR).2
    exact hxnot (Finset.mem_union_right P hxQ)
  have hRP : Disjoint R P := by
    apply Finset.disjoint_left.mpr
    intro x hxR hxP
    have hxnot := (Finset.mem_sdiff.mp hxR).2
    exact hxnot (Finset.mem_union_left Q hxP)
  have hP : P.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective a
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hQ : Q.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective b
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hR : R.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective c
    refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hxPQ
    rcases Finset.mem_union.mp hxPQ with hxP | hxQ
    · have hxa := (Finset.mem_filter.mp hxP).2
      exact hac (hx.symm.trans hxa).symm
    · have hxb := (Finset.mem_filter.mp hxQ).2
      exact hbc (hx.symm.trans hxb).symm
  have hPsat : ∀ x y : A, S.r x y → (x ∈ P ↔ y ∈ P) := by
    intro x y hxy
    have hqxy : q x = q y := Quotient.sound hxy
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hqxy]
  have hQsat : ∀ x y : A, S.r x y → (x ∈ Q ↔ y ∈ Q) := by
    intro x y hxy
    have hqxy : q x = q y := Quotient.sound hxy
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hqxy]
  have hRsat : ∀ x y : A, S.r x y → (x ∈ R ↔ y ∈ R) := by
    intro x y hxy
    have hqxy : q x = q y := Quotient.sound hxy
    have hPs := hPsat x y hxy
    have hQs := hQsat x y hxy
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    rw [hPs, hQs]
  have hPimg : P.image q = {a} := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    · intro hz
      have hza : z = a := Finset.mem_singleton.mp hz
      subst z
      obtain ⟨x, hx⟩ := Quotient.mk_surjective a
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hx⟩
  have hQimg : Q.image q = {b} := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    · intro hz
      have hzb : z = b := Finset.mem_singleton.mp hz
      subst z
      obtain ⟨x, hx⟩ := Quotient.mk_surjective b
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hx⟩
  have hRimg : R.image q = Finset.univ \ {a, b} := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hxnot : x ∉ P ∪ Q := (Finset.mem_sdiff.mp hx).2
      have hza : q x ≠ a := by
        intro hxa
        exact hxnot (Finset.mem_union_left Q
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩))
      have hzb : q x ≠ b := by
        intro hxb
        exact hxnot (Finset.mem_union_right P
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩))
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hza, hzb⟩
    · intro hz
      have hzab : z ≠ a ∧ z ≠ b := by
        simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, not_or] using hz
      obtain ⟨x, hx⟩ := Quotient.mk_surjective z
      have hxP : x ∉ P := by
        intro hxP
        exact hzab.1 (hx.symm.trans (Finset.mem_filter.mp hxP).2)
      have hxQ : x ∉ Q := by
        intro hxQ
        exact hzab.2 (hx.symm.trans (Finset.mem_filter.mp hxQ).2)
      apply Finset.mem_image.mpr
      refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hx⟩
      intro hxPQ
      rcases Finset.mem_union.mp hxPQ with hxP' | hxQ'
      · exact hxP hxP'
      · exact hxQ hxQ'
  let s₁ : Finset (Quotient S) := {a}
  let s₂ : Finset (Quotient S) := {b}
  let s₃ : Finset (Quotient S) := Finset.univ \ {a, b}
  have hscover : s₁ ∪ s₂ ∪ s₃ = Finset.univ := by
    ext z
    simp only [s₁, s₂, s₃, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hs₁₂ : Disjoint s₁ s₂ := by
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    exact hab ((Finset.mem_singleton.mp hz₁).symm.trans (Finset.mem_singleton.mp hz₂))
  have hs₂₃ : Disjoint s₂ s₃ := by
    apply Finset.disjoint_left.mpr
    intro z hz₂ hz₃
    have hnz := (Finset.mem_sdiff.mp hz₃).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnz
    exact hnz.2 (Finset.mem_singleton.mp hz₂)
  have hs₃₁ : Disjoint s₃ s₁ := by
    apply Finset.disjoint_left.mpr
    intro z hz₃ hz₁
    have hnz := (Finset.mem_sdiff.mp hz₃).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnz
    exact hnz.1 (Finset.mem_singleton.mp hz₁)
  have hs₁ : s₁.Nonempty := ⟨a, by simp [s₁]⟩
  have hs₂ : s₂.Nonempty := ⟨b, by simp [s₂]⟩
  have hs₃ : s₃.Nonempty := ⟨c, by
    simp only [s₃, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hac h.symm, fun h => hbc h.symm⟩⟩
  have hcounts := pairwise_union_adjusted_count_eq_of_partition s₁ s₂ s₃
    hscover hs₁₂ hs₂₃ hs₃₁ hs₁ hs₂ hs₃
  have h12 : (P ∪ Q).image q = s₁ ∪ s₂ := by
    simp [Finset.image_union, hPimg, hQimg, s₁, s₂]
  have h23 : (Q ∪ R).image q = s₂ ∪ s₃ := by
    simp [Finset.image_union, hQimg, hRimg, s₂, s₃]
  have h31 : (R ∪ P).image q = s₃ ∪ s₁ := by
    simp [Finset.image_union, hRimg, hPimg, s₃, s₁]
  have hcountImage :
      (if ((P ∪ Q).image q).card = 1 then 0 else ((P ∪ Q).image q).card) +
        (if ((Q ∪ R).image q).card = 1 then 0 else ((Q ∪ R).image q).card) +
        (if ((R ∪ P).image q).card = 1 then 0 else ((R ∪ P).image q).card) =
        2 * (Finset.univ : Finset (Quotient S)).card := by
    rw [h12, h23, h31]
    exact hcounts
  refine ⟨P, Q, R, hcover, hPQ, hQR, hRP, hP, hQ, hR, hPsat, hQsat, hRsat, ?_⟩
  simpa only [q, Finset.card_univ] using hcountImage

/-- If a finite set has exactly two equivalence classes and at least three elements, one class
contains at least two elements. -/
private theorem exists_two_class_partition_with_nonsingleton_class {X : Type*}
    [DecidableEq X] (A : Finset X) (S : Setoid A) [Fintype (Quotient S)]
    [DecidableEq (Quotient S)] (hquot : Fintype.card (Quotient S) = 2)
    (hA : 3 ≤ A.card) :
    ∃ B C : Finset A,
      B ∪ C = Finset.univ ∧ Disjoint B C ∧ B.Nonempty ∧ C.Nonempty ∧ 2 ≤ B.card ∧
      (∀ x ∈ B, ∀ y ∈ B, S.r x y) ∧ (∀ x ∈ C, ∀ y ∈ C, S.r x y) ∧
      (∀ x y, S.r x y → (x ∈ B ↔ y ∈ B)) ∧
      (∀ x y, S.r x y → (x ∈ C ↔ y ∈ C)) := by
  classical
  have hlabelsCard : 1 < (Finset.univ : Finset (Quotient S)).card := by
    rw [Finset.card_univ, hquot]
    omega
  obtain ⟨a, b, ha, hb, hab⟩ :=
    (Finset.one_lt_card_iff (s := (Finset.univ : Finset (Quotient S)))).mp hlabelsCard
  have hlabels : (Finset.univ : Finset (Quotient S)) = {a, b} := by
    ext z
    constructor
    · intro _
      by_cases hza : z = a
      · simp [hza]
      · by_cases hzb : z = b
        · simp [hzb]
        · have hznot : z ∉ ({a, b} : Finset (Quotient S)) := by
            simp [Finset.mem_insert, Finset.mem_singleton, hza, hzb]
          have htriple : ({a, b, z} : Finset (Quotient S)) = insert z {a, b} := by
            ext w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hthree : 3 ≤ ({a, b, z} : Finset (Quotient S)).card := by
            rw [htriple, Finset.card_insert_of_notMem hznot,
              Finset.card_pair_eq_two_iff.mpr hab]
          have hle := Finset.card_le_card (Finset.subset_univ ({a, b, z} : Finset (Quotient S)))
          rw [Finset.card_univ, hquot] at hle
          omega
    · intro _
      simp
  let q : A → Quotient S := Quotient.mk S
  let B : Finset A := Finset.univ.filter (fun x => q x = a)
  let C : Finset A := Finset.univ.filter (fun x => q x = b)
  have hcover : B ∪ C = Finset.univ := by
    ext x
    have hxlabels : q x ∈ ({a, b} : Finset (Quotient S)) := by
      rw [← hlabels]
      exact Finset.mem_univ _
    simpa [B, C, q] using hxlabels
  have hBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxC
    have hqa := (Finset.mem_filter.mp hxB).2
    have hqb := (Finset.mem_filter.mp hxC).2
    exact hab (hqa.symm.trans hqb)
  have hB : B.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective a
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hC : C.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective b
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hcardSum : B.card + C.card = A.card := by
    have := congrArg Finset.card hcover
    rw [Finset.card_union_of_disjoint hBC] at this
    simpa using this
  have hBrel : ∀ x ∈ B, ∀ y ∈ B, S.r x y := by
    intro x hx y hy
    exact Quotient.exact (((Finset.mem_filter.mp hx).2).trans
      ((Finset.mem_filter.mp hy).2).symm)
  have hCrel : ∀ x ∈ C, ∀ y ∈ C, S.r x y := by
    intro x hx y hy
    exact Quotient.exact (((Finset.mem_filter.mp hx).2).trans
      ((Finset.mem_filter.mp hy).2).symm)
  have hBsat : ∀ x y, S.r x y → (x ∈ B ↔ y ∈ B) := by
    intro x y hxy
    have hqxy : q x = q y := Quotient.sound hxy
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hqxy]
  have hCsat : ∀ x y, S.r x y → (x ∈ C ↔ y ∈ C) := by
    intro x y hxy
    have hqxy : q x = q y := Quotient.sound hxy
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hqxy]
  by_cases hBcard : 2 ≤ B.card
  · exact ⟨B, C, hcover, hBC, hB, hC, hBcard, hBrel, hCrel, hBsat, hCsat⟩
  · have hCcard : 2 ≤ C.card := by
      have hCpos : 0 < C.card := Finset.card_pos.mpr hC
      omega
    have hcover' : C ∪ B = Finset.univ := by
      simpa [Finset.union_comm] using hcover
    exact ⟨C, B, hcover', hBC.symm, hC, hB, hCcard, hCrel, hBrel, hCsat, hBsat⟩

private theorem exists_nested_pairwise_partition {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : 3 ≤ A.card) (hDpos : 0 < Metric.diam (A : Set X))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    (hquot : Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) = 2) :
    ∃ P Q B C : Finset A,
      B ∪ C = Finset.univ ∧ Disjoint B C ∧ B.Nonempty ∧ C.Nonempty ∧
      P ∪ Q = B ∧ Disjoint P Q ∧ P.Nonempty ∧ Q.Nonempty ∧
      (∀ x ∈ B, ∀ y ∈ B, dist (x : X) y ≤ Metric.diam (B : Set A)) ∧
      Metric.diam (B : Set A) ≤ Metric.diam (A : Set X) ∧
      (∀ x ∈ C, ∀ y ∈ C, dist (x : X) y < Metric.diam (A : Set X)) ∧
      (∀ x ∈ B, ∀ y ∈ C, dist (x : X) y = Metric.diam (A : Set X)) ∧
      (∀ x ∈ B, ∀ y ∈ B, dist (x : X) y < Metric.diam (B : Set A) →
        (x ∈ P ↔ y ∈ P)) ∧
      (∀ x ∈ B, ∀ y ∈ B, dist (x : X) y < Metric.diam (B : Set A) →
        (x ∈ Q ↔ y ∈ Q)) := by
  classical
  let D := Metric.diam (A : Set X)
  let S := ultrametricStrictThresholdSetoid A hUltra D hDpos
  obtain ⟨B, C, hBCcover, hBCdisj, hB, hC, hBcard, hBrel, hCrel, hBsat, hCsat⟩ :=
    exists_two_class_partition_with_nonsingleton_class A S hquot hA
  let hUltraB : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist (x : X) z ≤ max (dist (x : X) y) (dist y z) :=
    fun x hx y hy z hz => hUltra x x.property y y.property z z.property
  let DB := Metric.diam (B : Set A)
  have hDBpos : 0 < DB := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hxyval : (x : X) ≠ y := by
      intro heq
      exact hxy (Subtype.ext heq)
    have hdist : 0 < dist (x : X) y := dist_pos.mpr hxyval
    have hle : dist (x : X) y ≤ DB :=
      Metric.dist_le_diam_of_mem (B.finite_toSet.isBounded) hx hy
    exact hdist.trans_le hle
  let Sinner := ultrametricStrictThresholdSetoid B hUltraB DB hDBpos
  have hFiniteInner : Fintype (Quotient Sinner) := Fintype.ofFinite _
  have hinnerCard : 2 ≤ Fintype.card (Quotient Sinner) :=
    @strict_diameter_quotient_card_ge_two (↥A) _ _ B hUltraB hBcard hDBpos hFiniteInner
  obtain ⟨U, V, hUVcover, hUVdisj, hU, hV, hUsat, hVsat⟩ :=
    @exists_two_class_union_partition B (Fintype.ofFinite _) inferInstance Sinner
      hFiniteInner inferInstance hinnerCard
  let P : Finset A := U.image Subtype.val
  let Q : Finset A := V.image Subtype.val
  let fB : Fintype B := Finset.Subtype.fintype B
  have hBimage : (@Finset.univ B fB).image Subtype.val = B := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, -, hy⟩
      exact hy ▸ y.property
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have hPQcover : P ∪ Q = B := by
    calc
      P ∪ Q = (U ∪ V).image Subtype.val := by simp [P, Q, Finset.image_union]
      _ = (@Finset.univ B fB).image Subtype.val := by
        rw [hUVcover]
        ext x
        simp
      _ = B := hBimage
  have hPQdisj : Disjoint P Q := by
    rw [Finset.disjoint_image (f := Subtype.val) Subtype.val_injective]
    exact hUVdisj
  have hP : P.Nonempty := hU.image Subtype.val
  have hQ : Q.Nonempty := hV.image Subtype.val
  have hBdiam : ∀ x ∈ B, ∀ y ∈ B, dist (x : X) y ≤ DB := by
    intro x hx y hy
    exact Metric.dist_le_diam_of_mem (B.finite_toSet.isBounded) hx hy
  have hDBleD : DB ≤ D := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro x hx y hy
    exact Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) x.property y.property
  have hCdiam : ∀ x ∈ C, ∀ y ∈ C, dist (x : X) y < D := by
    intro x hx y hy
    exact hCrel x hx y hy
  have hCross : ∀ x ∈ B, ∀ y ∈ C, dist (x : X) y = D := by
    intro x hx y hy
    have hnot : ¬ dist (x : X) y < D := by
      intro hxy
      have hrel : S.r x y := hxy
      have hyB : y ∈ B := (hBsat x y hrel).mp hx
      exact (Finset.disjoint_left.mp hBCdisj) hyB hy
    have hupper : dist (x : X) y ≤ D :=
      Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) x.property y.property
    exact le_antisymm hupper (le_of_not_gt hnot)
  have hPinner : ∀ x ∈ B, ∀ y ∈ B, dist (x : X) y < DB → (x ∈ P ↔ y ∈ P) := by
    intro x hx y hy hxy
    have hrel : Sinner.r (⟨x, hx⟩ : B) (⟨y, hy⟩ : B) := hxy
    have hmem : ((⟨x, hx⟩ : B) ∈ U) ↔ ((⟨y, hy⟩ : B) ∈ U) := hUsat _ _ hrel
    constructor
    · intro hxP
      have hz : (⟨x, hx⟩ : B) ∈ U := by
        rcases Finset.mem_image.mp hxP with ⟨z, hz, hzx⟩
        exact hzx ▸ hz
      exact Finset.mem_image.mpr ⟨(⟨y, hy⟩ : B), hmem.mp hz, rfl⟩
    · intro hyP
      have hz : (⟨y, hy⟩ : B) ∈ U := by
        rcases Finset.mem_image.mp hyP with ⟨z, hz, hzy⟩
        exact hzy ▸ hz
      exact Finset.mem_image.mpr ⟨(⟨x, hx⟩ : B), hmem.mpr hz, rfl⟩
  have hQinner : ∀ x ∈ B, ∀ y ∈ B, dist (x : X) y < DB → (x ∈ Q ↔ y ∈ Q) := by
    intro x hx y hy hxy
    have hrel : Sinner.r (⟨x, hx⟩ : B) (⟨y, hy⟩ : B) := hxy
    have hmem : ((⟨x, hx⟩ : B) ∈ V) ↔ ((⟨y, hy⟩ : B) ∈ V) := hVsat _ _ hrel
    constructor
    · intro hxQ
      have hz : (⟨x, hx⟩ : B) ∈ V := by
        rcases Finset.mem_image.mp hxQ with ⟨z, hz, hzx⟩
        exact hzx ▸ hz
      exact Finset.mem_image.mpr ⟨(⟨y, hy⟩ : B), hmem.mp hz, rfl⟩
    · intro hyQ
      have hz : (⟨y, hy⟩ : B) ∈ V := by
        rcases Finset.mem_image.mp hyQ with ⟨z, hz, hzy⟩
        exact hzy ▸ hz
      exact Finset.mem_image.mpr ⟨(⟨x, hx⟩ : B), hmem.mpr hz, rfl⟩
  exact ⟨P, Q, B, C, hBCcover, hBCdisj, hB, hC, hPQcover, hPQdisj, hP, hQ,
    hBdiam, hDBleD, hCdiam, hCross, hPinner, hQinner⟩

private theorem nested_partition_threshold_count_eq {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : 3 ≤ A.card) (hDpos : 0 < Metric.diam (A : Set X))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    (hquot : Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos)) = 2) :
    ∃ P Q R : Finset A,
      P ∪ Q ∪ R = Finset.univ ∧ Disjoint P Q ∧ Disjoint Q R ∧ Disjoint R P ∧
      P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty ∧
      ∀ t (ht : 0 ≤ t),
        ∀ [Fintype (Quotient (ultrametricThresholdSetoid A hUltra t ht))],
        ∀ [DecidableEq (Quotient (ultrametricThresholdSetoid A hUltra t ht))],
        (if ((P ∪ Q).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((P ∪ Q).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) +
        (if ((Q ∪ R).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((Q ∪ R).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) +
        (if ((R ∪ P).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((R ∪ P).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) =
        2 * (if Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra t ht)) = 1
          then 0 else Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra t ht))) := by
  classical
  let D := Metric.diam (A : Set X)
  let SI := ultrametricStrictThresholdSetoid A hUltra D hDpos
  obtain ⟨P, Q, B, C, hBCcover, hBCdisj, hB, hC, hPQcover, hPQdisj,
      hP, hQ, hBdiam, hDBleD, hCdiam, hCross, hPinner, hQinner⟩ :=
    exists_nested_pairwise_partition A hUltra hA hDpos hquot
  have hPB : P ⊆ B := by rw [← hPQcover]; exact Finset.subset_union_left
  have hQB : Q ⊆ B := by rw [← hPQcover]; exact Finset.subset_union_right
  refine ⟨P, Q, C, ?_, hPQdisj, ?_, ?_, hP, hQ, hC, ?_⟩
  · simp [hPQcover, hBCcover]
  · exact (Finset.disjoint_left.mpr fun x hxQ hxC =>
      (Finset.disjoint_left.mp hBCdisj) (hQB hxQ) hxC)
  · exact (Finset.disjoint_left.mpr fun x hxC hxP =>
      (Finset.disjoint_left.mp hBCdisj) (hPB hxP) hxC)
  · intro t ht hFintype hDecEq
    let S := ultrametricThresholdSetoid A hUltra t ht
    have hS : ∀ x y : A, S.r x y ↔ dist (x : X) y ≤ t := by
      intro x y
      rfl
    have hcount := @nested_pairwise_adjusted_class_count_eq (↥A) _ _ _ S
      hFintype hDecEq
      P Q B C D (Metric.diam (B : Set A)) t hS
      hBCcover hBCdisj hPQcover hPQdisj hP hQ hC hPB hQB
      hBdiam hDBleD hCdiam hCross hPinner hQinner
    simpa [S] using hcount

private theorem three_class_partition_threshold_count_eq {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hDpos : 0 < Metric.diam (A : Set X))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    (hquot : 2 < Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))) :
    ∃ P Q R : Finset A,
      P ∪ Q ∪ R = Finset.univ ∧ Disjoint P Q ∧ Disjoint Q R ∧ Disjoint R P ∧
      P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty ∧
      ∀ t (ht : 0 ≤ t),
        ∀ [Fintype (Quotient (ultrametricThresholdSetoid A hUltra t ht))],
        ∀ [DecidableEq (Quotient (ultrametricThresholdSetoid A hUltra t ht))],
        (if ((P ∪ Q).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((P ∪ Q).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) +
        (if ((Q ∪ R).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((Q ∪ R).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) +
        (if ((R ∪ P).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((R ∪ P).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) =
        2 * (if Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra t ht)) = 1
          then 0 else Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra t ht))) := by
  classical
  let D := Metric.diam (A : Set X)
  let SD := ultrametricStrictThresholdSetoid A hUltra D hDpos
  obtain ⟨P, Q, R, hcover, hPQ, hQR, hRP, hP, hQ, hR,
      hPsatD, hQsatD, hRsatD, _⟩ := exists_three_class_union_partition A SD hquot
  refine ⟨P, Q, R, hcover, hPQ, hQR, hRP, hP, hQ, hR, ?_⟩
  intro t ht hF hDec
  let S := ultrametricThresholdSetoid A hUltra t ht
  have hS : ∀ x y : A, S.r x y ↔ dist (x : X) y ≤ t := by
    intro x y
    rfl
  by_cases hlow : t < D
  · have hPsat : ∀ x y : A, S.r x y → (x ∈ P ↔ y ∈ P) := by
      intro x y hxy
      exact hPsatD x y (lt_of_le_of_lt ((hS x y).mp hxy) hlow)
    have hQsat : ∀ x y : A, S.r x y → (x ∈ Q ↔ y ∈ Q) := by
      intro x y hxy
      exact hQsatD x y (lt_of_le_of_lt ((hS x y).mp hxy) hlow)
    have hRsat : ∀ x y : A, S.r x y → (x ∈ R ↔ y ∈ R) := by
      intro x y hxy
      exact hRsatD x y (lt_of_le_of_lt ((hS x y).mp hxy) hlow)
    have hcount := @pairwise_union_class_image_count_eq_of_saturated_partition A
      (Finset.Subtype.fintype A) inferInstance S hF hDec P Q R hcover hPQ hQR hRP hP hQ hR
      hPsat hQsat hRsat
    simpa [S] using hcount
  · have htD : D ≤ t := le_of_not_gt hlow
    have hAll : ∀ x y : A, S.r x y := by
      intro x y
      apply (hS x y).2
      exact (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) x.property y.property).trans htD
    have hAne : (Finset.univ : Finset A).Nonempty := by
      rcases hP with ⟨x, hx⟩
      exact ⟨x, Finset.mem_univ _⟩
    have hqImage : (Finset.univ : Finset A).image (Quotient.mk S) = Finset.univ := by
      ext z
      constructor
      · intro _
        simp
      · intro _
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hqcard : Fintype.card (Quotient S) = 1 := by
      have h := quotient_image_card_eq_one_of_related S Finset.univ hAne
        (by intro x _ y _; exact hAll x y)
      rw [hqImage, Finset.card_univ] at h
      exact h
    have h12 : ((P ∪ Q).image (Quotient.mk S)).card = 1 :=
      quotient_image_card_eq_one_of_related S (P ∪ Q)
        (by rcases hP with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left Q hx⟩)
        (by intro x _ y _; exact hAll x y)
    have h23 : ((Q ∪ R).image (Quotient.mk S)).card = 1 :=
      quotient_image_card_eq_one_of_related S (Q ∪ R)
        (by rcases hQ with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left R hx⟩)
        (by intro x _ y _; exact hAll x y)
    have h31 : ((R ∪ P).image (Quotient.mk S)).card = 1 :=
      quotient_image_card_eq_one_of_related S (R ∪ P)
        (by rcases hR with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left P hx⟩)
        (by intro x _ y _; exact hAll x y)
    simp [S, h12, h23, h31, hqcard]

private theorem exists_pairwise_threshold_count_eq_partition {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : 3 ≤ A.card) (hDpos : 0 < Metric.diam (A : Set X))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    (hquot : 2 ≤ Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))) :
    ∃ P Q R : Finset A,
      P ∪ Q ∪ R = Finset.univ ∧ Disjoint P Q ∧ Disjoint Q R ∧ Disjoint R P ∧
      P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty ∧
      ∀ t (ht : 0 ≤ t),
        ∀ [Fintype (Quotient (ultrametricThresholdSetoid A hUltra t ht))],
        ∀ [DecidableEq (Quotient (ultrametricThresholdSetoid A hUltra t ht))],
        (if ((P ∪ Q).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((P ∪ Q).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) +
        (if ((Q ∪ R).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((Q ∪ R).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) +
        (if ((R ∪ P).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card = 1
          then 0 else
          ((R ∪ P).image (Quotient.mk (ultrametricThresholdSetoid A hUltra t ht))).card) =
        2 * (if Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra t ht)) = 1
          then 0 else Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra t ht))) := by
  by_cases hlarge : 2 < Fintype.card (Quotient
      (ultrametricStrictThresholdSetoid A hUltra (Metric.diam (A : Set X)) hDpos))
  · exact three_class_partition_threshold_count_eq A hUltra hDpos hlarge
  · have htwo : Fintype.card (Quotient
        (ultrametricStrictThresholdSetoid A hUltra (Metric.diam (A : Set X)) hDpos)) = 2 := by
      omega
    exact nested_partition_threshold_count_eq A hUltra hA hDpos htwo

private theorem sum_three_weighted_coefficients_le {K : ℕ} (c₁ c₂ c₃ c g : ℕ → ℝ)
    (hcoeff : ∀ i ∈ Finset.Ico 0 K, c₁ i + c₂ i + c₃ i ≤ 2 * c i)
    (hzero : c₁ 0 + c₂ 0 + c₃ 0 = 2 * c 0)
    (hgap : ∀ i ∈ Finset.Ico 0 K, 0 < i → 0 ≤ g i) :
    Finset.sum (Finset.Ico 0 K) (fun i => (c₁ i + c₂ i + c₃ i) * g i) ≤
      2 * Finset.sum (Finset.Ico 0 K) (fun i => c i * g i) := by
  have hterm : ∀ i ∈ Finset.Ico 0 K,
      (c₁ i + c₂ i + c₃ i) * g i ≤ 2 * c i * g i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      rw [hzero]
    · exact mul_le_mul_of_nonneg_right (hcoeff i hi) (hgap i hi (Nat.pos_of_ne_zero hi0))
  calc
    Finset.sum (Finset.Ico 0 K) (fun i => (c₁ i + c₂ i + c₃ i) * g i) ≤
        Finset.sum (Finset.Ico 0 K) (fun i => 2 * c i * g i) := Finset.sum_le_sum hterm
    _ = 2 * Finset.sum (Finset.Ico 0 K) (fun i => c i * g i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

private theorem sum_three_weighted_coefficients_eq {K : ℕ} (c₁ c₂ c₃ c g : ℕ → ℝ)
    (hcoeff : ∀ i ∈ Finset.Ico 0 K, c₁ i + c₂ i + c₃ i = 2 * c i) :
    Finset.sum (Finset.Ico 0 K) (fun i => (c₁ i + c₂ i + c₃ i) * g i) =
      2 * Finset.sum (Finset.Ico 0 K) (fun i => c i * g i) := by
  calc
    _ = Finset.sum (Finset.Ico 0 K) (fun i => (2 * c i) * g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcoeff i hi]
    _ = 2 * Finset.sum (Finset.Ico 0 K) (fun i => c i * g i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

private theorem pairwise_union_adjusted_class_deficit_eq_at {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (P Q R : Finset X) (hPA : P ⊆ A) (hQA : Q ⊆ A) (hRA : R ⊆ A)
    (hcover : (P ∪ Q) ∪ R = A)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hRP : Disjoint R P)
    (i : ℕ)
    (hclassEq :
      ultrametricAdjustedClassCardAt A (P ∪ Q)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hPA hQA hx)
          y (Finset.union_subset hPA hQA hy) z (Finset.union_subset hPA hQA hz)) i +
      ultrametricAdjustedClassCardAt A (Q ∪ R)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hQA hRA hx)
          y (Finset.union_subset hQA hRA hy) z (Finset.union_subset hQA hRA hz)) i +
      ultrametricAdjustedClassCardAt A (R ∪ P)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hRA hPA hx)
          y (Finset.union_subset hRA hPA hy) z (Finset.union_subset hRA hPA hz)) i =
      2 * ultrametricAdjustedClassCardAt A A hUltra i) :
    (((P ∪ Q).card : ℝ) - (ultrametricAdjustedClassCardAt A (P ∪ Q)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hPA hQA hx)
          y (Finset.union_subset hPA hQA hy) z (Finset.union_subset hPA hQA hz)) i : ℝ)) +
      (((Q ∪ R).card : ℝ) - (ultrametricAdjustedClassCardAt A (Q ∪ R)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hQA hRA hx)
          y (Finset.union_subset hQA hRA hy) z (Finset.union_subset hQA hRA hz)) i : ℝ)) +
      (((R ∪ P).card : ℝ) - (ultrametricAdjustedClassCardAt A (R ∪ P)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hRA hPA hx)
          y (Finset.union_subset hRA hPA hy) z (Finset.union_subset hRA hPA hz)) i : ℝ)) =
      2 * ((Fintype.card A : ℝ) - (ultrametricAdjustedClassCardAt A A hUltra i : ℝ)) := by
  have hcardsNat := pairwise_union_card_sum_eq_of_partition A P Q R hcover hPQ hQR hRP
  have hcardsCast : ((P ∪ Q).card : ℝ) + (Q ∪ R).card + (R ∪ P).card =
      2 * (A.card : ℝ) := by exact_mod_cast hcardsNat
  have hcards : ((P ∪ Q).card : ℝ) + (Q ∪ R).card + (R ∪ P).card =
      2 * (Fintype.card A : ℝ) := by simpa only [Fintype.card_coe] using hcardsCast
  have hclassCast :
      (ultrametricAdjustedClassCardAt A (P ∪ Q)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hPA hQA hx)
          y (Finset.union_subset hPA hQA hy) z (Finset.union_subset hPA hQA hz)) i : ℝ) +
      ultrametricAdjustedClassCardAt A (Q ∪ R)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hQA hRA hx)
          y (Finset.union_subset hQA hRA hy) z (Finset.union_subset hQA hRA hz)) i +
      ultrametricAdjustedClassCardAt A (R ∪ P)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hRA hPA hx)
          y (Finset.union_subset hRA hPA hy) z (Finset.union_subset hRA hPA hz)) i =
      2 * (ultrametricAdjustedClassCardAt A A hUltra i : ℝ) := by exact_mod_cast hclassEq
  linarith

private theorem pairwise_union_adjusted_class_count_eq_at_of_image_count_eq
    {X : Type*} [MetricSpace X] [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (P' Q' R' : Finset A) (i : ℕ)
    [Fintype (Quotient (ultrametricThresholdSetoid A hUltra
      ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
      (ultrametricThresholdList_getD_nonneg A i)))]
    [DecidableEq (Quotient (ultrametricThresholdSetoid A hUltra
      ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
      (ultrametricThresholdList_getD_nonneg A i)))]
    (hcount :
      (if ((P' ∪ Q').image (Quotient.mk (ultrametricThresholdSetoid A hUltra
        ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
        (ultrametricThresholdList_getD_nonneg A i)))).card = 1 then 0 else
        ((P' ∪ Q').image (Quotient.mk (ultrametricThresholdSetoid A hUltra
          ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
          (ultrametricThresholdList_getD_nonneg A i)))).card) +
      (if ((Q' ∪ R').image (Quotient.mk (ultrametricThresholdSetoid A hUltra
        ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
        (ultrametricThresholdList_getD_nonneg A i)))).card = 1 then 0 else
        ((Q' ∪ R').image (Quotient.mk (ultrametricThresholdSetoid A hUltra
          ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
          (ultrametricThresholdList_getD_nonneg A i)))).card) +
      (if ((R' ∪ P').image (Quotient.mk (ultrametricThresholdSetoid A hUltra
        ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
        (ultrametricThresholdList_getD_nonneg A i)))).card = 1 then 0 else
        ((R' ∪ P').image (Quotient.mk (ultrametricThresholdSetoid A hUltra
          ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
          (ultrametricThresholdList_getD_nonneg A i)))).card) =
      2 * (if Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra
        ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
        (ultrametricThresholdList_getD_nonneg A i))) = 1 then 0 else
        Fintype.card (Quotient (ultrametricThresholdSetoid A hUltra
          ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
          (ultrametricThresholdList_getD_nonneg A i))))) :
    ultrametricAdjustedClassCardAt A (P'.image Subtype.val ∪ Q'.image Subtype.val)
        (fun x hx y hy z hz => hUltra x (by
          rcases Finset.mem_union.mp hx with hp | hq
          · rcases Finset.mem_image.mp hp with ⟨p, _hp, rfl⟩; exact p.property
          · rcases Finset.mem_image.mp hq with ⟨q, _hq, rfl⟩; exact q.property)
          y (by
          rcases Finset.mem_union.mp hy with hp | hq
          · rcases Finset.mem_image.mp hp with ⟨p, _hp, rfl⟩; exact p.property
          · rcases Finset.mem_image.mp hq with ⟨q, _hq, rfl⟩; exact q.property)
          z (by
          rcases Finset.mem_union.mp hz with hp | hq
          · rcases Finset.mem_image.mp hp with ⟨p, _hp, rfl⟩; exact p.property
          · rcases Finset.mem_image.mp hq with ⟨q, _hq, rfl⟩; exact q.property)) i +
      ultrametricAdjustedClassCardAt A (Q'.image Subtype.val ∪ R'.image Subtype.val)
        (fun x hx y hy z hz => hUltra x (by
          rcases Finset.mem_union.mp hx with hq | hr
          · rcases Finset.mem_image.mp hq with ⟨q, _hq, rfl⟩; exact q.property
          · rcases Finset.mem_image.mp hr with ⟨r, _hr, rfl⟩; exact r.property)
          y (by
          rcases Finset.mem_union.mp hy with hq | hr
          · rcases Finset.mem_image.mp hq with ⟨q, _hq, rfl⟩; exact q.property
          · rcases Finset.mem_image.mp hr with ⟨r, _hr, rfl⟩; exact r.property)
          z (by
          rcases Finset.mem_union.mp hz with hq | hr
          · rcases Finset.mem_image.mp hq with ⟨q, _hq, rfl⟩; exact q.property
          · rcases Finset.mem_image.mp hr with ⟨r, _hr, rfl⟩; exact r.property)) i +
      ultrametricAdjustedClassCardAt A (R'.image Subtype.val ∪ P'.image Subtype.val)
        (fun x hx y hy z hz => hUltra x (by
          rcases Finset.mem_union.mp hx with hr | hp
          · rcases Finset.mem_image.mp hr with ⟨r, _hr, rfl⟩; exact r.property
          · rcases Finset.mem_image.mp hp with ⟨p, _hp, rfl⟩; exact p.property)
          y (by
          rcases Finset.mem_union.mp hy with hr | hp
          · rcases Finset.mem_image.mp hr with ⟨r, _hr, rfl⟩; exact r.property
          · rcases Finset.mem_image.mp hp with ⟨p, _hp, rfl⟩; exact p.property)
          z (by
          rcases Finset.mem_union.mp hz with hr | hp
          · rcases Finset.mem_image.mp hr with ⟨r, _hr, rfl⟩; exact r.property
          · rcases Finset.mem_image.mp hp with ⟨p, _hp, rfl⟩; exact p.property)) i =
      2 * ultrametricAdjustedClassCardAt A A hUltra i := by
  classical
  let t := (ultrametricThresholdList A).getD i (Metric.diam (A : Set X))
  let S := ultrametricThresholdSetoid A hUltra t (ultrametricThresholdList_getD_nonneg A i)
  let P : Finset X := P'.image Subtype.val
  let Q : Finset X := Q'.image Subtype.val
  let R : Finset X := R'.image Subtype.val
  let U12 : Finset X := P ∪ Q
  let U23 : Finset X := Q ∪ R
  let U31 : Finset X := R ∪ P
  have hU12A : U12 ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with hp | hq
    · rcases Finset.mem_image.mp hp with ⟨p, -, rfl⟩; exact p.property
    · rcases Finset.mem_image.mp hq with ⟨q, -, rfl⟩; exact q.property
  have hU23A : U23 ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with hq | hr
    · rcases Finset.mem_image.mp hq with ⟨q, -, rfl⟩; exact q.property
    · rcases Finset.mem_image.mp hr with ⟨r, -, rfl⟩; exact r.property
  have hU31A : U31 ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with hr | hp
    · rcases Finset.mem_image.mp hr with ⟨r, -, rfl⟩; exact r.property
    · rcases Finset.mem_image.mp hp with ⟨p, -, rfl⟩; exact p.property
  let hUltra12 : ∀ x ∈ U12, ∀ y ∈ U12, ∀ z ∈ U12,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU12A hx) y (hU12A hy) z (hU12A hz)
  let hUltra23 : ∀ x ∈ U23, ∀ y ∈ U23, ∀ z ∈ U23,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU23A hx) y (hU23A hy) z (hU23A hz)
  let hUltra31 : ∀ x ∈ U31, ∀ y ∈ U31, ∀ z ∈ U31,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU31A hx) y (hU31A hy) z (hU31A hz)
  have hLift12 : ultrametricLiftFinset hU12A = P' ∪ Q' := by
    ext x
    simp [P, Q, U12, ultrametricLiftFinset, Finset.mem_union]
  have hLift23 : ultrametricLiftFinset hU23A = Q' ∪ R' := by
    ext x
    simp [Q, R, U23, ultrametricLiftFinset, Finset.mem_union]
  have hLift31 : ultrametricLiftFinset hU31A = R' ∪ P' := by
    ext x
    simp [R, P, U31, ultrametricLiftFinset, Finset.mem_union]
  have hImage12 : (U12.attach.image (fun x : U12 =>
      Quotient.mk S (⟨x, hU12A x.property⟩ : A))).card =
      ((P' ∪ Q').image (Quotient.mk S)).card := by
    calc
      _ = ((ultrametricLiftFinset hU12A).image (Quotient.mk S)).card :=
        ultrametricLift_image_card hU12A S
      _ = _ := congrArg (fun B : Finset A => (B.image (Quotient.mk S)).card) hLift12
  have hImage23 : (U23.attach.image (fun x : U23 =>
      Quotient.mk S (⟨x, hU23A x.property⟩ : A))).card =
      ((Q' ∪ R').image (Quotient.mk S)).card := by
    calc
      _ = ((ultrametricLiftFinset hU23A).image (Quotient.mk S)).card :=
        ultrametricLift_image_card hU23A S
      _ = _ := congrArg (fun B : Finset A => (B.image (Quotient.mk S)).card) hLift23
  have hImage31 : (U31.attach.image (fun x : U31 =>
      Quotient.mk S (⟨x, hU31A x.property⟩ : A))).card =
      ((R' ∪ P').image (Quotient.mk S)).card := by
    calc
      _ = ((ultrametricLiftFinset hU31A).image (Quotient.mk S)).card :=
        ultrametricLift_image_card hU31A S
      _ = _ := congrArg (fun B : Finset A => (B.image (Quotient.mk S)).card) hLift31
  have hAt12 : ultrametricAdjustedClassCardAt A U12 hUltra12 i =
      (if ((P' ∪ Q').image (Quotient.mk S)).card = 1 then 0
        else ((P' ∪ Q').image (Quotient.mk S)).card) := by
    have h := ultrametricAdjustedClassCard_eq_image_card hU12A hUltra hUltra12 t
      (ultrametricThresholdList_getD_nonneg A i)
    simpa [ultrametricAdjustedClassCardAt, t, S, hImage12] using h
  have hAt23 : ultrametricAdjustedClassCardAt A U23 hUltra23 i =
      (if ((Q' ∪ R').image (Quotient.mk S)).card = 1 then 0
        else ((Q' ∪ R').image (Quotient.mk S)).card) := by
    have h := ultrametricAdjustedClassCard_eq_image_card hU23A hUltra hUltra23 t
      (ultrametricThresholdList_getD_nonneg A i)
    simpa [ultrametricAdjustedClassCardAt, t, S, hImage23] using h
  have hAt31 : ultrametricAdjustedClassCardAt A U31 hUltra31 i =
      (if ((R' ∪ P').image (Quotient.mk S)).card = 1 then 0
        else ((R' ∪ P').image (Quotient.mk S)).card) := by
    have h := ultrametricAdjustedClassCard_eq_image_card hU31A hUltra hUltra31 t
      (ultrametricThresholdList_getD_nonneg A i)
    simpa [ultrametricAdjustedClassCardAt, t, S, hImage31] using h
  have hAtA : ultrametricAdjustedClassCardAt A A hUltra i =
      (if Fintype.card (Quotient S) = 1 then 0 else Fintype.card (Quotient S)) := by
    simp [ultrametricAdjustedClassCardAt, t, S, ultrametricAdjustedClassCard,
      Nat.card_eq_fintype_card]
  rw [hAt12, hAt23, hAt31, hAtA]
  simpa [S, t] using hcount

private theorem exists_pairwise_adjusted_class_count_eq_at_all_indices {X : Type*}
    [MetricSpace X] [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : 3 ≤ A.card) (hDpos : 0 < Metric.diam (A : Set X))
    [Fintype (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))]
    (hquot : 2 ≤ Fintype.card (Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))) :
    ∃ P Q R : Finset X,
      ∃ hPA : P ⊆ A, ∃ hQA : Q ⊆ A, ∃ hRA : R ⊆ A,
      (P ∪ Q) ∪ R = A ∧
      Disjoint P Q ∧ Disjoint Q R ∧ Disjoint R P ∧ P.Nonempty ∧ Q.Nonempty ∧ R.Nonempty ∧
      ∀ i ∈ Finset.Ico 0 (ultrametricThresholdList A).length,
        ultrametricAdjustedClassCardAt A (P ∪ Q)
            (fun x hx y hy z hz => hUltra x (Finset.union_subset hPA hQA hx)
              y (Finset.union_subset hPA hQA hy) z
                (Finset.union_subset hPA hQA hz)) i +
          ultrametricAdjustedClassCardAt A (Q ∪ R)
            (fun x hx y hy z hz => hUltra x (Finset.union_subset hQA hRA hx)
              y (Finset.union_subset hQA hRA hy) z
                (Finset.union_subset hQA hRA hz)) i +
          ultrametricAdjustedClassCardAt A (R ∪ P)
            (fun x hx y hy z hz => hUltra x (Finset.union_subset hRA hPA hx)
              y (Finset.union_subset hRA hPA hy) z
                (Finset.union_subset hRA hPA hz)) i =
          2 * ultrametricAdjustedClassCardAt A A hUltra i := by
  classical
  obtain ⟨P', Q', R', hcover', hPQ', hQR', hRP', hP', hQ', hR', hCounts⟩ :=
    exists_pairwise_threshold_count_eq_partition A hUltra hA hDpos hquot
  let P : Finset X := P'.image Subtype.val
  let Q : Finset X := Q'.image Subtype.val
  let R : Finset X := R'.image Subtype.val
  have hPA : P ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨x', -, rfl⟩
    exact x'.property
  have hQA : Q ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨x', -, rfl⟩
    exact x'.property
  have hRA : R ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨x', -, rfl⟩
    exact x'.property
  have hcover : (P ∪ Q) ∪ R = A := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hpq | hr
      · rcases Finset.mem_union.mp hpq with hp | hq
        · rcases Finset.mem_image.mp hp with ⟨p, -, rfl⟩; exact p.property
        · rcases Finset.mem_image.mp hq with ⟨q, -, rfl⟩; exact q.property
      · rcases Finset.mem_image.mp hr with ⟨r, -, rfl⟩; exact r.property
    · intro hx
      have hx' : (⟨x, hx⟩ : A) ∈ P' ∪ Q' ∪ R' := by rw [hcover']; simp
      rcases Finset.mem_union.mp hx' with hpq | hr
      · rcases Finset.mem_union.mp hpq with hp | hq
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨x, hx⟩, hp, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨x, hx⟩, hq, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨x, hx⟩, hr, rfl⟩)
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hp hq
    rcases Finset.mem_image.mp hp with ⟨p, hp, hpx⟩
    rcases Finset.mem_image.mp hq with ⟨q, hq, hqx⟩
    have hpq : p = q := Subtype.ext (hpx.trans hqx.symm)
    exact (Finset.disjoint_left.mp hPQ') hp (hpq ▸ hq)
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro x hq hr
    rcases Finset.mem_image.mp hq with ⟨q, hq, hqx⟩
    rcases Finset.mem_image.mp hr with ⟨r, hr, hrx⟩
    have hqr : q = r := Subtype.ext (hqx.trans hrx.symm)
    exact (Finset.disjoint_left.mp hQR') hq (hqr ▸ hr)
  have hRP : Disjoint R P := by
    apply Finset.disjoint_left.mpr
    intro x hr hp
    rcases Finset.mem_image.mp hr with ⟨r, hr, hrx⟩
    rcases Finset.mem_image.mp hp with ⟨p, hp, hpx⟩
    have hrp : r = p := Subtype.ext (hrx.trans hpx.symm)
    exact (Finset.disjoint_left.mp hRP') hr (hrp ▸ hp)
  have hP : P.Nonempty := hP'.image Subtype.val
  have hQ : Q.Nonempty := hQ'.image Subtype.val
  have hR : R.Nonempty := hR'.image Subtype.val
  refine ⟨P, Q, R, hPA, hQA, hRA, hcover, hPQ, hQR, hRP, hP, hQ, hR, ?_⟩
  intro i hi
  let t := (ultrametricThresholdList A).getD i (Metric.diam (A : Set X))
  have hCount := @hCounts t (ultrametricThresholdList_getD_nonneg A i)
      (Fintype.ofFinite _) (Classical.decEq _)
  have hAt := @pairwise_union_adjusted_class_count_eq_at_of_image_count_eq X _ _
      A hUltra P' Q' R' i (Fintype.ofFinite _) (Classical.decEq _) hCount
  simpa [P, Q, R] using hAt

private theorem pairwise_union_adjusted_class_deficit_bound_at {X : Type*} [MetricSpace X]
    [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (P Q R : Finset X) (hPA : P ⊆ A) (hQA : Q ⊆ A) (hRA : R ⊆ A)
    (hcover : (P ∪ Q) ∪ R = A)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hRP : Disjoint R P)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hR : R.Nonempty) (i : ℕ) :
    (((P ∪ Q).card : ℝ) -
      (ultrametricAdjustedClassCardAt A (P ∪ Q)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hPA hQA hx)
          y (Finset.union_subset hPA hQA hy) z (Finset.union_subset hPA hQA hz)) i : ℝ)) +
    (((Q ∪ R).card : ℝ) -
      (ultrametricAdjustedClassCardAt A (Q ∪ R)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hQA hRA hx)
          y (Finset.union_subset hQA hRA hy) z (Finset.union_subset hQA hRA hz)) i : ℝ)) +
    (((R ∪ P).card : ℝ) -
      (ultrametricAdjustedClassCardAt A (R ∪ P)
        (fun x hx y hy z hz => hUltra x (Finset.union_subset hRA hPA hx)
          y (Finset.union_subset hRA hPA hy) z (Finset.union_subset hRA hPA hz)) i : ℝ)) ≤
    2 * ((Fintype.card A : ℝ) - (ultrametricAdjustedClassCardAt A A hUltra i : ℝ)) := by
  classical
  let U12 := P ∪ Q
  let U23 := Q ∪ R
  let U31 := R ∪ P
  have hU12A : U12 ⊆ A := Finset.union_subset hPA hQA
  have hU23A : U23 ⊆ A := Finset.union_subset hQA hRA
  have hU31A : U31 ⊆ A := Finset.union_subset hRA hPA
  let hUltra12 : ∀ x ∈ U12, ∀ y ∈ U12, ∀ z ∈ U12,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU12A hx) y (hU12A hy) z (hU12A hz)
  let hUltra23 : ∀ x ∈ U23, ∀ y ∈ U23, ∀ z ∈ U23,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU23A hx) y (hU23A hy) z (hU23A hz)
  let hUltra31 : ∀ x ∈ U31, ∀ y ∈ U31, ∀ z ∈ U31,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU31A hx) y (hU31A hy) z (hU31A hz)
  have hclass := pairwise_union_adjusted_class_card_bound_at A hUltra P Q R
    hPA hQA hRA hcover hPQ hQR hRP hP hQ hR i
  have hclassNat : ultrametricAdjustedClassCardAt A U12 hUltra12 i +
      ultrametricAdjustedClassCardAt A U23 hUltra23 i +
      ultrametricAdjustedClassCardAt A U31 hUltra31 i ≥
      2 * ultrametricAdjustedClassCardAt A A hUltra i := by
    simpa only [U12, U23, U31, hUltra12, hUltra23, hUltra31] using hclass
  have hclassReal : (ultrametricAdjustedClassCardAt A U12 hUltra12 i : ℝ) +
      ultrametricAdjustedClassCardAt A U23 hUltra23 i +
      ultrametricAdjustedClassCardAt A U31 hUltra31 i ≥
      2 * (ultrametricAdjustedClassCardAt A A hUltra i : ℝ) := by
    exact_mod_cast hclassNat
  have hcardsNat := pairwise_union_card_sum_eq_of_partition A P Q R hcover hPQ hQR hRP
  have hcardsReal : (U12.card : ℝ) + U23.card + U31.card =
      2 * (Fintype.card A : ℝ) := by
    have hcardsCast : (U12.card : ℝ) + U23.card + U31.card = 2 * (A.card : ℝ) := by
      exact_mod_cast hcardsNat
    simpa only [Fintype.card_coe] using hcardsCast
  change ((U12.card : ℝ) -
        (ultrametricAdjustedClassCardAt A U12 hUltra12 i : ℝ)) +
      ((U23.card : ℝ) -
        (ultrametricAdjustedClassCardAt A U23 hUltra23 i : ℝ)) +
      ((U31.card : ℝ) -
        (ultrametricAdjustedClassCardAt A U31 hUltra31 i : ℝ)) ≤
      2 * ((Fintype.card A : ℝ) - (ultrametricAdjustedClassCardAt A A hUltra i : ℝ))
  linarith

/-- The logarithmic tree product is the finite layer-cake sum of the adjusted threshold class
counts, using an ambient threshold list for every subset. -/
private theorem tree_factor_log_gap_eq_adjusted_class_sum_on_subset {X : Type*} [MetricSpace X]
    [DecidableEq X] {A B : Finset X} {T : SimpleGraph B} [Fintype T.edgeSet]
    (hBA : B ⊆ A) (hBcard : 2 ≤ B.card)
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph B) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun x y : B => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e ≤
      ∏ e ∈ T'.edgeFinset,
        Sym2.lift ⟨fun x y : B => dist (x : X) y, fun _ _ => dist_comm _ _⟩ e)
    (hUltra : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      dist x z ≤ max (dist x y) (dist y z)) :
    Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i =>
        ((Fintype.card B : ℝ) -
          (ultrametricAdjustedClassCardAt A B hUltra i : ℝ)) *
          (Real.log ((ultrametricThresholdList A).getD (i + 1)
            (Metric.diam (A : Set X))) -
            Real.log ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X))))) := by
  classical
  let L := ultrametricThresholdList A
  let R := Metric.diam (A : Set X)
  let w : Option T.edgeSet → ℝ := ultrametricTreeFactorWeight
  have hw : ∀ f, w f ∈ L := by
    intro f
    exact ultrametricTreeFactorWeight_mem_thresholdList_of_subset hBA hBcard f
  rw [log_factor_sum_eq_list_value_threshold_sum_nat L
    (ultrametricThresholdList_sorted A) R w hw]
  apply Finset.sum_congr rfl
  intro i hi
  let t := L.getD i R
  let S := ultrametricThresholdSetoid B hUltra t
    (ultrametricThresholdList_getD_nonneg A i)
  let : Fintype (Quotient S) := Fintype.ofFinite _
  let : Fintype (thresholdSubtree B T t).edgeSet :=
    Fintype.ofFinite (α := (thresholdSubtree B T t).edgeSet)
  let : Fintype ((thresholdSubtree B T t).ConnectedComponent) := Fintype.ofFinite _
  have hcount := tree_factor_card_add_adjusted_class_card
    hT hmin hUltra (Finset.card_pos.mp (by omega : 0 < B.card)) t
      (ultrametricThresholdList_getD_nonneg A i) S (fun _ _ => Iff.rfl)
  have hcountNat : Nat.card {f : Option T.edgeSet // w f ≤ t} +
      (if Nat.card (Quotient S) = 1 then 0 else Nat.card (Quotient S)) = Nat.card B := by
    simpa only [Nat.card_eq_fintype_card] using hcount
  have hrealNat : (Nat.card {f : Option T.edgeSet // w f ≤ t} : ℝ) +
      (ultrametricAdjustedClassCard S : ℝ) = (Nat.card B : ℝ) := by
    simpa only [ultrametricAdjustedClassCard] using (by exact_mod_cast hcountNat)
  have hreal : (Nat.card {f : Option T.edgeSet // w f ≤ t} : ℝ) +
      (ultrametricAdjustedClassCard S : ℝ) = (Fintype.card B : ℝ) := by
    simpa only [Nat.card_eq_fintype_card] using hrealNat
  have hcoeff : (Nat.card {f : Option T.edgeSet // w f ≤ t} : ℝ) =
      (Fintype.card B : ℝ) - (ultrametricAdjustedClassCard S : ℝ) := by
    linarith
  have hcoeff' : (Nat.card {f : Option T.edgeSet // w f ≤ L.getD i R} : ℝ) =
      (Fintype.card B : ℝ) - (ultrametricAdjustedClassCardAt A B hUltra i : ℝ) := by
    simpa only [t, S, ultrametricAdjustedClassCardAt] using hcoeff
  simpa [L, R] using congrArg (fun x : ℝ => x *
    (Real.log (L.getD (i + 1) R) - Real.log (L.getD i R))) hcoeff'

private theorem ultrametricTreeEdgeLength_pos_of_mem {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} (e : T.edgeSet) :
    0 < ultrametricTreeEdgeLength (e : Sym2 A) := by
  have hnotdiag := T.not_isDiag_of_mem_edgeSet e.property
  have hxy : e.val.out.1 ≠ e.val.out.2 := by
    intro h
    apply hnotdiag
    rw [← Sym2.mk_fst_out_snd_out e.val, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have heq : ultrametricTreeEdgeLength e.val = dist e.val.out.1 e.val.out.2 := by
    change Sym2.lift _ e.val = _
    calc
      Sym2.lift _ e.val = Sym2.lift _ (Sym2.mk e.val.out.1 e.val.out.2) :=
        congrArg (Sym2.lift _) (Sym2.mk_fst_out_snd_out e.val).symm
      _ = dist e.val.out.1 e.val.out.2 := by
        simp only [Sym2.lift_mk]
        congr 2
  rw [heq]
  exact dist_pos.mpr hxy

private theorem log_option_tree_factor_gap_eq {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} {T : SimpleGraph A} [Fintype T.edgeSet]
    (hT : T.IsTree) (hAcard : 2 ≤ A.card) :
    Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      (Fintype.card A : ℝ) * Real.log (Metric.diam (A : Set X)) -
        Real.log (Metric.diam (A : Set X) *
          ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) := by
  classical
  have hDiam : 0 < Metric.diam (A : Set X) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) hx hy)
  have hEdge : ∀ e ∈ T.edgeFinset, 0 < ultrametricTreeEdgeLength e := by
    intro e he
    exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
  have hlogprod := log_diam_mul_tree_edge_product hDiam hEdge
  have hnum : Fintype.card (Option T.edgeSet) = Fintype.card A := by
    rw [Fintype.card_option, SimpleGraph.card_edgeSet, hT.card_edgeFinset]
  have hsumW : Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (ultrametricTreeFactorWeight f)) =
      Real.log (Metric.diam (A : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) := by
    rw [Fintype.sum_option]
    have hsum : Finset.sum Finset.univ (fun e : T.edgeSet =>
        Real.log (ultrametricTreeEdgeLength (e : Sym2 A))) =
        Finset.sum T.edgeFinset (fun e => Real.log (ultrametricTreeEdgeLength e)) := by
      symm
      exact Finset.sum_subtype T.edgeFinset (fun e => SimpleGraph.mem_edgeFinset)
        (fun e => Real.log (ultrametricTreeEdgeLength e))
    change Real.log (Metric.diam (A : Set X)) +
      Finset.sum Finset.univ (fun e : T.edgeSet =>
        Real.log (ultrametricTreeEdgeLength (e : Sym2 A))) = _
    rw [hsum]
    have hlogprod' := hlogprod.symm
    change Real.log (Metric.diam (A : Set X)) +
      Finset.sum T.edgeFinset (fun e => Real.log (ultrametricTreeEdgeLength e)) = _
      at hlogprod'
    change Real.log (Metric.diam (A : Set X)) +
      Finset.sum T.edgeFinset (fun e => Real.log (ultrametricTreeEdgeLength e)) =
      Real.log (Metric.diam (A : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength e)
    simpa only [ultrametricTreeEdgeLength] using hlogprod'
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, hsumW]
  rw [Finset.card_univ, hnum]

private theorem tree_product_eq_of_threshold_edge_counts_eq {X : Type*}
    [MetricSpace X] [DecidableEq X] {B : Finset X}
    (hBne : B.Nonempty) {T S : SimpleGraph B} [Fintype T.edgeSet] [Fintype S.edgeSet]
    (hT : T.IsTree) (hS : S.IsTree)
    [∀ t : ℝ, Fintype (thresholdSubtree B T t).edgeSet]
    [∀ t : ℝ, Fintype (thresholdSubtree B S t).edgeSet]
    (hcounts : ∀ i ∈ Finset.Ico 0 (ultrametricThresholdList B).length,
      let t := (ultrametricThresholdList B).getD i (Metric.diam (B : Set X))
      Nat.card (thresholdSubtree B T t).edgeSet =
      Nat.card (thresholdSubtree B S t).edgeSet) :
    ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) =
      ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := by
  classical
  by_cases hBcard : 2 ≤ B.card
  · let L := ultrametricThresholdList B
    let D := Metric.diam (B : Set X)
    let tFintype (t : ℝ) : Fintype (thresholdSubtree B T t).edgeSet := Fintype.ofFinite _
    let sFintype (t : ℝ) : Fintype (thresholdSubtree B S t).edgeSet := Fintype.ofFinite _
    have hfactor (i : ℕ) (hi : i ∈ Finset.Ico 0 L.length) :
        Fintype.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤ L.getD i D} =
          Fintype.card {f : Option S.edgeSet // ultrametricTreeFactorWeight f ≤ L.getD i D} := by
      let t := L.getD i D
      let : Fintype (thresholdSubtree B T t).edgeSet := Fintype.ofFinite _
      let : Fintype (thresholdSubtree B S t).edgeSet := Fintype.ofFinite _
      have hcardT : (thresholdSubtree B T t).edgeFinset.card =
          Fintype.card {e : T.edgeSet // ultrametricTreeEdgeLength (e : Sym2 B) ≤ t} := by
        rw [thresholdSubtree_edgeFinset_eq_filter]
        rw [Fintype.card_subtype]
        change (T.edgeFinset.filter fun e => ultrametricTreeEdgeLength e ≤ t).card =
          (Finset.univ.filter fun e : T.edgeSet =>
            ultrametricTreeEdgeLength (e : Sym2 B) ≤ t).card
        apply Finset.card_bij (fun e he =>
          ⟨e, SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1⟩)
        · intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
        · intro e₁ he₁ e₂ he₂ h
          exact congrArg Subtype.val h
        · intro e he
          refine ⟨(e : Sym2 B), Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr e.property, (Finset.mem_filter.mp he).2⟩, rfl⟩
      have hcardS : (thresholdSubtree B S t).edgeFinset.card =
          Fintype.card {e : S.edgeSet // ultrametricTreeEdgeLength (e : Sym2 B) ≤ t} := by
        rw [thresholdSubtree_edgeFinset_eq_filter]
        rw [Fintype.card_subtype]
        change (S.edgeFinset.filter fun e => ultrametricTreeEdgeLength e ≤ t).card =
          (Finset.univ.filter fun e : S.edgeSet =>
            ultrametricTreeEdgeLength (e : Sym2 B) ≤ t).card
        apply Finset.card_bij (fun e he =>
          ⟨e, SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1⟩)
        · intro e he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
        · intro e₁ he₁ e₂ he₂ h
          exact congrArg Subtype.val h
        · intro e he
          refine ⟨(e : Sym2 B), Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr e.property, (Finset.mem_filter.mp he).2⟩, rfl⟩
      have hcount := hcounts i (by simpa [L] using hi)
      dsimp only [t] at hcount
      have hnatT := option_tree_factor_card_le (A := B) (T := T) t
      have hnatS := option_tree_factor_card_le (A := B) (T := S) t
      have hEdgeNatT : Nat.card {e : T.edgeSet // ultrametricTreeEdgeLength (e : Sym2 B) ≤ t} =
          (thresholdSubtree B T t).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, hcardT]
      have hEdgeNatS : Nat.card {e : S.edgeSet // ultrametricTreeEdgeLength (e : Sym2 B) ≤ t} =
          (thresholdSubtree B S t).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, hcardS]
      have hcounts' : (thresholdSubtree B T t).edgeFinset.card =
          (thresholdSubtree B S t).edgeFinset.card := by
        have hcount' : Nat.card (thresholdSubtree B T t).edgeSet =
            Nat.card (thresholdSubtree B S t).edgeSet := by
          simpa [t] using hcount
        rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
          Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hcount'
        exact hcount'
      have hcardFactorsNat :
          Nat.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤ t} =
            Nat.card {f : Option S.edgeSet // ultrametricTreeFactorWeight f ≤ t} := by
        calc
          Nat.card {f : Option T.edgeSet // ultrametricTreeFactorWeight f ≤ t} =
              Nat.card {e : T.edgeSet // ultrametricTreeEdgeLength (e : Sym2 B) ≤ t} +
                (if Metric.diam (B : Set X) ≤ t then 1 else 0) := hnatT
          _ = Nat.card {e : S.edgeSet // ultrametricTreeEdgeLength (e : Sym2 B) ≤ t} +
                (if Metric.diam (B : Set X) ≤ t then 1 else 0) := by
              rw [hEdgeNatT, hEdgeNatS, hcounts']
          _ = Nat.card {f : Option S.edgeSet // ultrametricTreeFactorWeight f ≤ t} := hnatS.symm
      simpa only [← Nat.card_eq_fintype_card, t, L, D] using hcardFactorsNat
    have hgap :
        Finset.sum Finset.univ (fun f : Option T.edgeSet =>
          Real.log D - Real.log (ultrametricTreeFactorWeight f)) =
        Finset.sum Finset.univ (fun f : Option S.edgeSet =>
          Real.log D - Real.log (ultrametricTreeFactorWeight f)) := by
      rw [tree_factor_log_gap_eq_threshold_sum, tree_factor_log_gap_eq_threshold_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hfactor i (by simpa [L] using hi)]
    have hgapT := log_option_tree_factor_gap_eq hT hBcard
    have hgapS := log_option_tree_factor_gap_eq hS hBcard
    have hlog : Real.log (D * ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B)) =
        Real.log (D * ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B)) := by
      dsimp [D] at *
      nlinarith [hgap, hgapT, hgapS]
    have hDpos : 0 < Metric.diam (B : Set X) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      exact lt_of_lt_of_le (dist_pos.mpr hxy)
        (Metric.dist_le_diam_of_mem (B.finite_toSet.isBounded) hx hy)
    have hprodT : 0 < ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) :=
      Finset.prod_pos fun e he => ultrametricTreeEdgeLength_pos_of_mem
        ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    have hprodS : 0 < ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) :=
      Finset.prod_pos fun e he => ultrametricTreeEdgeLength_pos_of_mem
        ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    have hmul : Metric.diam (B : Set X) *
          ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) =
        Metric.diam (B : Set X) *
          ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos hDpos hprodT))
        (Set.mem_Ioi.mpr (mul_pos hDpos hprodS)) hlog
    exact mul_left_cancel₀ hDpos.ne' hmul
  · have hBcard' : B.card = 1 := by
      have hpos := Finset.card_pos.mpr hBne
      omega
    have hedgeT := hT.card_edgeFinset
    have hedgeS := hS.card_edgeFinset
    have hemptyT : T.edgeFinset = ∅ := Finset.card_eq_zero.mp (by simpa [hBcard'] using hedgeT)
    have hemptyS : S.edgeFinset = ∅ := Finset.card_eq_zero.mp (by simpa [hBcard'] using hedgeS)
    simp [hemptyT, hemptyS]

private theorem minimum_tree_induce_strict_diameter_block_isMinimum {X : Type*}
    [MetricSpace X] [DecidableEq X] {A : Finset X}
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hA : 2 ≤ A.card) (hDpos : 0 < Metric.diam (A : Set X))
    {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    (q : Quotient (ultrametricStrictThresholdSetoid A hUltra
      (Metric.diam (A : Set X)) hDpos))
    [Fintype (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeSet] :
    ∀ (U : SimpleGraph (strictDiameterBlock A hUltra hDpos q))
      [Fintype U.edgeSet], U.IsTree →
      ∏ e ∈ (T.induce (strictDiameterBlock A hUltra hDpos q : Set A)).edgeFinset,
        ultrametricTreeEdgeLength (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) ≤
      ∏ e ∈ U.edgeFinset,
        ultrametricTreeEdgeLength (e : Sym2 (strictDiameterBlock A hUltra hDpos q)) := by
  classical
  let B := strictDiameterBlock A hUltra hDpos q
  let T' := T.induce (B : Set A)
  let : Fintype T'.edgeSet := inferInstance
  obtain ⟨S, hS, hSminRaw⟩ :=
    PercLib.Percolation.Bond.exists_isTree_forall_prod_le (A := B)
      (strictDiameterBlock_nonempty A hUltra hDpos q)
  have hSmin : ∀ (S' : SimpleGraph B) [Fintype S'.edgeSet], S'.IsTree →
      ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) ≤
      ∏ e ∈ S'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := by
    intro S' inst hS'
    have hraw := hSminRaw S' hS'
    convert hraw using 1
    · rfl
    · congr 1
      ext e
      simp [SimpleGraph.edgeFinset, Set.toFinset]
  let : ∀ t : ℝ, Fintype (thresholdSubtree B T' t).edgeSet :=
    fun _ => Fintype.ofFinite _
  let : ∀ t : ℝ, Fintype (thresholdSubtree B S t).edgeSet :=
    fun _ => Fintype.ofFinite _
  have hcounts : ∀ i ∈ Finset.Ico 0 (ultrametricThresholdList B).length,
      let t := (ultrametricThresholdList B).getD i (Metric.diam (B : Set A))
      Nat.card (thresholdSubtree B T' t).edgeSet =
      Nat.card (thresholdSubtree B S t).edgeSet := by
    intro i hi
    dsimp only
    exact induced_block_threshold_edge_card_eq_minimum hUltra hDpos hA hT hmin q S hS hSmin
      ((ultrametricThresholdList B).getD i (Metric.diam (B : Set A)))
      (ultrametricThresholdList_getD_nonneg (X := A) B i)
  have hT' : T'.IsTree := minimum_tree_induce_strict_diameter_block_isTree
    A hUltra hA hDpos hT hmin q
  have hprod := tree_product_eq_of_threshold_edge_counts_eq
    (strictDiameterBlock_nonempty A hUltra hDpos q) (T := T') (S := S) hT' hS hcounts
  intro U inst hU
  calc
    _ = ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := hprod
    _ ≤ ∏ e ∈ U.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := hSmin U hU


private theorem sum_log_option_tree_factor_weight_eq {X : Type*} [MetricSpace X]
    [DecidableEq X] {B : Finset X} {T : SimpleGraph B} [Fintype T.edgeSet]
    (hT : T.IsTree) (hBcard : 2 ≤ B.card) :
    Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (ultrametricTreeFactorWeight f)) =
      Real.log (Metric.diam (B : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B)) := by
  have hgap := log_option_tree_factor_gap_eq hT hBcard
  have hconst : Finset.sum Finset.univ
      (fun _ : Option T.edgeSet => Real.log (Metric.diam (B : Set X))) =
      (Fintype.card B : ℝ) * Real.log (Metric.diam (B : Set X)) := by
    have hcard : Fintype.card (Option T.edgeSet) = Fintype.card B := by
      rw [Fintype.card_option, SimpleGraph.card_edgeSet]
      exact_mod_cast hT.card_edgeFinset
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [Finset.sum_sub_distrib, hconst] at hgap
  linarith

private theorem factor_product_eq_of_log_deficit_eq {m₁ m₂ m₃ m : ℕ}
    (D r₁ r₂ r₃ r : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr : 0 < r)
    (hcount : m₁ + m₂ + m₃ = 2 * m)
    (hgap : ((m₁ : ℝ) * Real.log D - Real.log r₁) +
        ((m₂ : ℝ) * Real.log D - Real.log r₂) +
        ((m₃ : ℝ) * Real.log D - Real.log r₃) =
      2 * ((m : ℝ) * Real.log D - Real.log r)) :
    r₁ * r₂ * r₃ = r ^ 2 := by
  have hlogs : Real.log r₁ + Real.log r₂ + Real.log r₃ = 2 * Real.log r := by
    have hcountCast : (m₁ : ℝ) + m₂ + m₃ = 2 * m := by exact_mod_cast hcount
    have hcountLog := congrArg (fun n : ℝ => n * Real.log D) hcountCast
    nlinarith [hgap, hcountLog]
  have hprodpos : 0 < r₁ * r₂ * r₃ := by positivity
  have htargetpos : 0 < r ^ 2 := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hprodpos)
    (Set.mem_Ioi.mpr htargetpos)
  calc
    Real.log (r₁ * r₂ * r₃) = Real.log r₁ + Real.log r₂ + Real.log r₃ := by
      rw [Real.log_mul (mul_pos hr₁ hr₂).ne' hr₃.ne', Real.log_mul hr₁.ne' hr₂.ne']
    _ = 2 * Real.log r := hlogs
    _ = Real.log (r ^ 2) := by rw [Real.log_pow]; ring

private theorem pairwise_union_tree_factor_log_deficit_eq {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (P Q R : Finset X)
    {T : SimpleGraph A} {T12 : SimpleGraph (P ∪ Q : Finset X)}
    {T23 : SimpleGraph (Q ∪ R : Finset X)} {T31 : SimpleGraph (R ∪ P : Finset X)}
    [Fintype T.edgeSet] [Fintype T12.edgeSet] [Fintype T23.edgeSet] [Fintype T31.edgeSet]
    (hPA : P ⊆ A) (hQA : Q ⊆ A) (hRA : R ⊆ A)
    (hcover : (P ∪ Q) ∪ R = A)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hRP : Disjoint R P)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hR : R.Nonempty)
    (hAcard : 2 ≤ A.card)
    (hT : T.IsTree) (hT12 : T12.IsTree) (hT23 : T23.IsTree) (hT31 : T31.IsTree)
    (hminA : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    (hmin12 : ∀ (T' : SimpleGraph (P ∪ Q : Finset X)) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T12.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X)) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X)))
    (hmin23 : ∀ (T' : SimpleGraph (Q ∪ R : Finset X)) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T23.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X)) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X)))
    (hmin31 : ∀ (T' : SimpleGraph (R ∪ P : Finset X)) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T31.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X)) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X)))
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hclassEq : ∀ i ∈ Finset.Ico 0 (ultrametricThresholdList A).length,
      ultrametricAdjustedClassCardAt A (P ∪ Q)
          (fun x hx y hy z hz => hUltra x (Finset.union_subset hPA hQA hx)
            y (Finset.union_subset hPA hQA hy) z (Finset.union_subset hPA hQA hz)) i +
        ultrametricAdjustedClassCardAt A (Q ∪ R)
          (fun x hx y hy z hz => hUltra x (Finset.union_subset hQA hRA hx)
            y (Finset.union_subset hQA hRA hy) z (Finset.union_subset hQA hRA hz)) i +
        ultrametricAdjustedClassCardAt A (R ∪ P)
          (fun x hx y hy z hz => hUltra x (Finset.union_subset hRA hPA hx)
            y (Finset.union_subset hRA hPA hy) z (Finset.union_subset hRA hPA hz)) i =
        2 * ultrametricAdjustedClassCardAt A A hUltra i) :
    Finset.sum Finset.univ (fun f : Option T12.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) +
      Finset.sum Finset.univ (fun f : Option T23.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) +
      Finset.sum Finset.univ (fun f : Option T31.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      2 * Finset.sum Finset.univ (fun f : Option T.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) ∧
    (Metric.diam ((P ∪ Q : Finset X) : Set X) *
        ∏ e ∈ T12.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X))) *
      (Metric.diam ((Q ∪ R : Finset X) : Set X) *
        ∏ e ∈ T23.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X))) *
      (Metric.diam ((R ∪ P : Finset X) : Set X) *
        ∏ e ∈ T31.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X))) =
    (Metric.diam (A : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) ^ 2 := by
  classical
  let U12 : Finset X := P ∪ Q
  let U23 : Finset X := Q ∪ R
  let U31 : Finset X := R ∪ P
  have hU12A : U12 ⊆ A := Finset.union_subset hPA hQA
  have hU23A : U23 ⊆ A := Finset.union_subset hQA hRA
  have hU31A : U31 ⊆ A := Finset.union_subset hRA hPA
  let hUltra12 : ∀ x ∈ U12, ∀ y ∈ U12, ∀ z ∈ U12,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU12A hx) y (hU12A hy) z (hU12A hz)
  let hUltra23 : ∀ x ∈ U23, ∀ y ∈ U23, ∀ z ∈ U23,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU23A hx) y (hU23A hy) z (hU23A hz)
  let hUltra31 : ∀ x ∈ U31, ∀ y ∈ U31, ∀ z ∈ U31,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU31A hx) y (hU31A hy) z (hU31A hz)
  have hU12card : 2 ≤ U12.card := by
    rw [Finset.card_union_of_disjoint hPQ]
    exact Nat.add_le_add (Finset.card_pos.mpr hP) (Finset.card_pos.mpr hQ) |>.trans (by omega)
  have hU23card : 2 ≤ U23.card := by
    rw [Finset.card_union_of_disjoint hQR]
    exact Nat.add_le_add (Finset.card_pos.mpr hQ) (Finset.card_pos.mpr hR) |>.trans (by omega)
  have hU31card : 2 ≤ U31.card := by
    rw [Finset.card_union_of_disjoint hRP]
    exact Nat.add_le_add (Finset.card_pos.mpr hR) (Finset.card_pos.mpr hP) |>.trans (by omega)
  let c12 : ℕ → ℝ := fun i => (Fintype.card U12 : ℝ) -
    (ultrametricAdjustedClassCardAt A U12 hUltra12 i : ℝ)
  let c23 : ℕ → ℝ := fun i => (Fintype.card U23 : ℝ) -
    (ultrametricAdjustedClassCardAt A U23 hUltra23 i : ℝ)
  let c31 : ℕ → ℝ := fun i => (Fintype.card U31 : ℝ) -
    (ultrametricAdjustedClassCardAt A U31 hUltra31 i : ℝ)
  let cA : ℕ → ℝ := fun i => (Fintype.card A : ℝ) -
    (ultrametricAdjustedClassCardAt A A hUltra i : ℝ)
  let g : ℕ → ℝ := fun i =>
    Real.log ((ultrametricThresholdList A).getD (i + 1) (Metric.diam (A : Set X))) -
      Real.log ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
  have hcoeffEq : ∀ i ∈ Finset.Ico 0 (ultrametricThresholdList A).length,
      c12 i + c23 i + c31 i = 2 * cA i := by
    intro i hi
    have hAt := hclassEq i hi
    simpa [c12, c23, c31, cA, U12, U23, U31, hUltra12, hUltra23, hUltra31] using
      pairwise_union_adjusted_class_deficit_eq_at A hUltra P Q R hPA hQA hRA
        hcover hPQ hQR hRP i hAt
  have hweighted := sum_three_weighted_coefficients_eq c12 c23 c31 cA g hcoeffEq
  have hFactorA := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := A) (T := T) (Finset.Subset.rfl) hAcard hT hminA hUltra
  have hFactor12 := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := U12) (T := T12) hU12A hU12card hT12 hmin12 hUltra12
  have hFactor23 := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := U23) (T := T23) hU23A hU23card hT23 hmin23 hUltra23
  have hFactor31 := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := U31) (T := T31) hU31A hU31card hT31 hmin31 hUltra31
  have hF12 : Finset.sum Finset.univ (fun f : Option T12.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c12 i * g i) := by
    simpa [c12, g, U12] using hFactor12
  have hF23 : Finset.sum Finset.univ (fun f : Option T23.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c23 i * g i) := by
    simpa [c23, g, U23] using hFactor23
  have hF31 : Finset.sum Finset.univ (fun f : Option T31.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c31 i * g i) := by
    simpa [c31, g, U31] using hFactor31
  have hFA : Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => cA i * g i) := by
    simpa [cA, g] using hFactorA
  have hsplit : Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
      (fun i => (c12 i + c23 i + c31 i) * g i) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c12 i * g i) +
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c23 i * g i) +
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c31 i * g i) := by
    calc
      _ = Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
          (fun i => (c12 i * g i + c23 i * g i) + c31 i * g i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsumEq : Finset.sum Finset.univ (fun f : Option T12.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) +
      Finset.sum Finset.univ (fun f : Option T23.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) +
      Finset.sum Finset.univ (fun f : Option T31.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      2 * Finset.sum Finset.univ (fun f : Option T.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) := by
    rw [hF12, hF23, hF31, hFA, ← hsplit]
    exact hweighted
  constructor
  · exact hsumEq
  · have hDpos : 0 < Metric.diam (A : Set X) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      exact lt_of_lt_of_le (dist_pos.mpr hxy)
        (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) hx hy)
    let p12 := ∏ e ∈ T12.edgeFinset,
      ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X))
    let p23 := ∏ e ∈ T23.edgeFinset,
      ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X))
    let p31 := ∏ e ∈ T31.edgeFinset,
      ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X))
    let pA := ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)
    have hp12 : 0 < p12 := by
      apply Finset.prod_pos
      intro e he
      exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    have hp23 : 0 < p23 := by
      apply Finset.prod_pos
      intro e he
      exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    have hp31 : 0 < p31 := by
      apply Finset.prod_pos
      intro e he
      exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    have hpA : 0 < pA := by
      apply Finset.prod_pos
      intro e he
      exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    let r12 := Metric.diam (U12 : Set X) * p12
    let r23 := Metric.diam (U23 : Set X) * p23
    let r31 := Metric.diam (U31 : Set X) * p31
    let rA := Metric.diam (A : Set X) * pA
    have hweight12 := sum_log_option_tree_factor_weight_eq hT12 hU12card
    have hweight23 := sum_log_option_tree_factor_weight_eq hT23 hU23card
    have hweight31 := sum_log_option_tree_factor_weight_eq hT31 hU31card
    have hweightA := sum_log_option_tree_factor_weight_eq hT hAcard
    have hconst12 : Finset.sum Finset.univ
        (fun _ : Option T12.edgeSet => Real.log (Metric.diam (A : Set X))) =
        (U12.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
      have hcard : Fintype.card (Option T12.edgeSet) = Fintype.card U12 := by
        rw [Fintype.card_option, SimpleGraph.card_edgeSet]
        exact_mod_cast hT12.card_edgeFinset
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      simp only [Fintype.card_coe]
    have hconst23 : Finset.sum Finset.univ
        (fun _ : Option T23.edgeSet => Real.log (Metric.diam (A : Set X))) =
        (U23.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
      have hcard : Fintype.card (Option T23.edgeSet) = Fintype.card U23 := by
        rw [Fintype.card_option, SimpleGraph.card_edgeSet]
        exact_mod_cast hT23.card_edgeFinset
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      simp only [Fintype.card_coe]
    have hconst31 : Finset.sum Finset.univ
        (fun _ : Option T31.edgeSet => Real.log (Metric.diam (A : Set X))) =
        (U31.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
      have hcard : Fintype.card (Option T31.edgeSet) = Fintype.card U31 := by
        rw [Fintype.card_option, SimpleGraph.card_edgeSet]
        exact_mod_cast hT31.card_edgeFinset
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      simp only [Fintype.card_coe]
    have hconstA : Finset.sum Finset.univ
        (fun _ : Option T.edgeSet => Real.log (Metric.diam (A : Set X))) =
        (A.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
      have hcard : Fintype.card (Option T.edgeSet) = Fintype.card A := by
        rw [Fintype.card_option, SimpleGraph.card_edgeSet]
        exact_mod_cast hT.card_edgeFinset
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      simp only [Fintype.card_coe]
    have hgap12 : Finset.sum Finset.univ (fun f : Option T12.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
        (U12.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r12 := by
      rw [Finset.sum_sub_distrib, hconst12, hweight12]
    have hgap23 : Finset.sum Finset.univ (fun f : Option T23.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
        (U23.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r23 := by
      rw [Finset.sum_sub_distrib, hconst23, hweight23]
    have hgap31 : Finset.sum Finset.univ (fun f : Option T31.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
        (U31.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r31 := by
      rw [Finset.sum_sub_distrib, hconst31, hweight31]
    have hgapA : Finset.sum Finset.univ (fun f : Option T.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
        (A.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log rA := by
      rw [Finset.sum_sub_distrib, hconstA, hweightA]
    have hgap : ((U12.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r12) +
        ((U23.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r23) +
        ((U31.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r31) =
        2 * ((A.card : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log rA) := by
      rw [← hgap12, ← hgap23, ← hgap31, ← hgapA]
      exact hsumEq
    have hcount := pairwise_union_card_sum_eq_of_partition A P Q R
      hcover hPQ hQR hRP
    have hdiam12 : 0 < Metric.diam (U12 : Set X) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < U12.card)
      exact lt_of_lt_of_le (dist_pos.mpr hxy)
        (Metric.dist_le_diam_of_mem (U12.finite_toSet.isBounded) hx hy)
    have hdiam23 : 0 < Metric.diam (U23 : Set X) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < U23.card)
      exact lt_of_lt_of_le (dist_pos.mpr hxy)
        (Metric.dist_le_diam_of_mem (U23.finite_toSet.isBounded) hx hy)
    have hdiam31 : 0 < Metric.diam (U31 : Set X) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < U31.card)
      exact lt_of_lt_of_le (dist_pos.mpr hxy)
        (Metric.dist_le_diam_of_mem (U31.finite_toSet.isBounded) hx hy)
    have hfactor := factor_product_eq_of_log_deficit_eq
      (Metric.diam (A : Set X)) r12 r23 r31 rA
      (mul_pos hdiam12 hp12) (mul_pos hdiam23 hp23) (mul_pos hdiam31 hp31)
      (mul_pos hDpos hpA)
      hcount hgap
    simpa only [U12, U23, U31, r12, r23, r31, rA, p12, p23, p31, pA] using hfactor


private theorem product_lower_bound_of_three_factor_gap_bound
    {F12 F23 F31 F : Type*} [Fintype F12] [Fintype F23] [Fintype F31] [Fintype F]
    (D p12 p23 p31 p : ℝ)
    (hcount : Fintype.card F12 + Fintype.card F23 + Fintype.card F31 =
      2 * Fintype.card F)
    (hdeficit :
      ((Fintype.card F12 : ℝ) * Real.log D - Real.log p12) +
        ((Fintype.card F23 : ℝ) * Real.log D - Real.log p23) +
        ((Fintype.card F31 : ℝ) * Real.log D - Real.log p31) ≤
      2 * ((Fintype.card F : ℝ) * Real.log D - Real.log p))
    (hp12 : 0 < p12) (hp23 : 0 < p23) (hp31 : 0 < p31) (hp : 0 < p) :
    p12 * p23 * p31 ≥ p ^ 2 := by
  have hcountReal : (Fintype.card F12 : ℝ) + Fintype.card F23 + Fintype.card F31 =
      2 * Fintype.card F := by exact_mod_cast hcount
  have hcountLog := congrArg (fun n : ℝ => n * Real.log D) hcountReal
  have hcountLog' : (Fintype.card F12 : ℝ) * Real.log D +
      (Fintype.card F23 : ℝ) * Real.log D +
      (Fintype.card F31 : ℝ) * Real.log D =
      2 * ((Fintype.card F : ℝ) * Real.log D) := by nlinarith [hcountLog]
  have hlogs : Real.log p12 + Real.log p23 + Real.log p31 ≥ 2 * Real.log p := by
    linarith [hcountLog']
  have hlogProd : Real.log (p12 * p23 * p31) =
      Real.log p12 + Real.log p23 + Real.log p31 := by
    rw [Real.log_mul (ne_of_gt (mul_pos hp12 hp23)) (ne_of_gt hp31),
      Real.log_mul (ne_of_gt hp12) (ne_of_gt hp23)]
  have hlogPow : Real.log (p ^ 2) = 2 * Real.log p := by rw [Real.log_pow]; norm_num
  apply (Real.log_le_log_iff (pow_pos hp 2) (mul_pos (mul_pos hp12 hp23) hp31)).mp
  rw [hlogPow, hlogProd]
  linarith

private theorem product_lower_bound_of_factor_log_identities
    {F12 F23 F31 F : Type*} [Fintype F12] [Fintype F23] [Fintype F31] [Fintype F]
    (D p12 p23 p31 p : ℝ) (w12 : F12 → ℝ) (w23 : F23 → ℝ)
    (w31 : F31 → ℝ) (w : F → ℝ)
    (hcount : Fintype.card F12 + Fintype.card F23 + Fintype.card F31 =
      2 * Fintype.card F)
    (hgap :
      (Finset.sum Finset.univ (fun f : F12 => Real.log D - Real.log (w12 f)) +
        Finset.sum Finset.univ (fun f : F23 => Real.log D - Real.log (w23 f)) +
        Finset.sum Finset.univ (fun f : F31 => Real.log D - Real.log (w31 f))) ≤
      2 * Finset.sum Finset.univ (fun f : F => Real.log D - Real.log (w f)))
    (h12 : Finset.sum Finset.univ (fun f : F12 => Real.log D - Real.log (w12 f)) =
      (Fintype.card F12 : ℝ) * Real.log D - Real.log p12)
    (h23 : Finset.sum Finset.univ (fun f : F23 => Real.log D - Real.log (w23 f)) =
      (Fintype.card F23 : ℝ) * Real.log D - Real.log p23)
    (h31 : Finset.sum Finset.univ (fun f : F31 => Real.log D - Real.log (w31 f)) =
      (Fintype.card F31 : ℝ) * Real.log D - Real.log p31)
    (hA : Finset.sum Finset.univ (fun f : F => Real.log D - Real.log (w f)) =
      (Fintype.card F : ℝ) * Real.log D - Real.log p)
    (hp12 : 0 < p12) (hp23 : 0 < p23) (hp31 : 0 < p31) (hp : 0 < p) :
    p12 * p23 * p31 ≥ p ^ 2 := by
  have hdeficit := hgap
  rw [h12, h23, h31, hA] at hdeficit
  exact product_lower_bound_of_three_factor_gap_bound D p12 p23 p31 p hcount
    hdeficit hp12 hp23 hp31 hp

private theorem threePartDistance_le_of_pairwise_product_identity
    {X : Type*} [MetricSpace X] [DecidableEq X] {A P Q R : Finset X}
    (hA : 3 ≤ A.card) (hPA : P ⊆ A) (hQA : Q ⊆ A) (hRA : R ⊆ A)
    (hcover : (P ∪ Q) ∪ R = A) (hPQ : Disjoint P Q) (hQR : Disjoint Q R)
    (hRP : Disjoint R P) (hP : P.Nonempty) (hQ : Q.Nonempty) (hR : R.Nonempty)
    (r12 r23 r31 rA : ℝ)
    (h12 : threePartDistance (P ∪ Q) = r12)
    (h23 : threePartDistance (Q ∪ R) = r23)
    (h31 : threePartDistance (R ∪ P) = r31)
    (hprod : r12 * r23 * r31 = rA ^ 2) (hrA : 0 ≤ rA) :
    threePartDistance A ≤ rA := by
  have hRdiff : A \ (P ∪ Q) = R := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnot⟩
      have hxcover : x ∈ (P ∪ Q) ∪ R := by simpa [hcover] using hxA
      rcases Finset.mem_union.mp hxcover with hpq | hr
      · exact (hxnot hpq).elim
      · exact hr
    · intro hx
      apply Finset.mem_sdiff.mpr
      refine ⟨hRA hx, ?_⟩
      intro hpq
      rcases Finset.mem_union.mp hpq with hp | hq
      · exact Finset.disjoint_left.mp hRP hx hp
      · exact Finset.disjoint_left.mp hQR hq hx
  have hrec := threePartDistance_le_of_partition (A := A) hA hPA hQA hPQ hP hQ
    (by rw [hRdiff]; exact hR)
  rw [hRdiff] at hrec
  rw [h12, h23, h31, hprod, Real.sqrt_sq hrA] at hrec
  exact hrec

private theorem tree_edge_product_eq_diam_of_card_eq_two {X : Type*} [MetricSpace X]
    [DecidableEq X] {A : Finset X} (hA : A.card = 2) {T : SimpleGraph A}
    [Fintype T.edgeSet] (hT : T.IsTree) :
    ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) = Metric.diam (A : Set X) := by
  classical
  have hEcard : T.edgeFinset.card = 1 := by
    have h : T.edgeFinset.card + 1 = A.card := by
      simpa only [Fintype.card_coe] using hT.card_edgeFinset
    rw [hA] at h
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hEcard
  have hprod : ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) =
      ultrametricTreeEdgeLength e := by
    simp [he]
  have heMem : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp (by simp [he])
  have hlen : ultrametricTreeEdgeLength e = Metric.diam (A : Set X) := by
    obtain ⟨a, b, hab, hAeq⟩ := Finset.card_eq_two.mp hA
    have hdiam : Metric.diam (A : Set X) = dist a b := by
      simp [hAeq, Metric.diam_pair]
    refine Sym2.inductionOn (f := fun e => e ∈ T.edgeSet →
      ultrametricTreeEdgeLength e = Metric.diam (A : Set X)) e ?_ heMem
    intro x y he
    have hnotdiag := T.not_isDiag_of_mem_edgeSet he
    have hxy : x ≠ y := by
      intro h
      exact hnotdiag (Sym2.mk_isDiag_iff.mpr h)
    have hxa : (x : X) = a ∨ (x : X) = b := by simpa [hAeq] using x.property
    have hyb : (y : X) = a ∨ (y : X) = b := by simpa [hAeq] using y.property
    have hdist : dist (x : X) y = dist a b := by
      rcases hxa with hxa | hxb <;> rcases hyb with hya | hyb
      · exfalso
        apply hxy
        exact Subtype.ext (hxa.trans hya.symm)
      · rw [hxa, hyb]
      · rw [hxb, hya, dist_comm]
      · exfalso
        apply hxy
        exact Subtype.ext (hxb.trans hyb.symm)
    calc
      ultrametricTreeEdgeLength (Sym2.mk x y) = dist (x : X) y := by
        simp [ultrametricTreeEdgeLength]
      _ = dist a b := hdist
      _ = Metric.diam (A : Set X) := hdiam.symm
  rw [hprod, hlen]

private theorem pairwise_union_tree_factor_product_lower_bound_of_partition
    {X : Type*} [MetricSpace X] [DecidableEq X] {A : Finset X}
    (P Q R : Finset X)
    {T : SimpleGraph A} {T12 : SimpleGraph (P ∪ Q : Finset X)}
    {T23 : SimpleGraph (Q ∪ R : Finset X)} {T31 : SimpleGraph (R ∪ P : Finset X)}
    [Fintype T.edgeSet] [Fintype T12.edgeSet] [Fintype T23.edgeSet] [Fintype T31.edgeSet]
    (hPA : P ⊆ A) (hQA : Q ⊆ A) (hRA : R ⊆ A)
    (hcover : (P ∪ Q) ∪ R = A)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) (hRP : Disjoint R P)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hR : R.Nonempty)
    (hAcard : 2 ≤ A.card)
    (hT : T.IsTree) (hT12 : T12.IsTree) (hT23 : T23.IsTree) (hT31 : T31.IsTree)
    (hminA : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A))
    (hmin12 : ∀ (T' : SimpleGraph (P ∪ Q : Finset X)) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T12.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X)) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X)))
    (hmin23 : ∀ (T' : SimpleGraph (Q ∪ R : Finset X)) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T23.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X)) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X)))
    (hmin31 : ∀ (T' : SimpleGraph (R ∪ P : Finset X)) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T31.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X)) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X)))
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) :
    (Metric.diam ((P ∪ Q : Finset X) : Set X) *
        ∏ e ∈ T12.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X))) *
      (Metric.diam ((Q ∪ R : Finset X) : Set X) *
        ∏ e ∈ T23.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X))) *
      (Metric.diam ((R ∪ P : Finset X) : Set X) *
        ∏ e ∈ T31.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X))) ≥
    (Metric.diam (A : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) ^ 2 := by
  classical
  let U12 : Finset X := P ∪ Q
  let U23 : Finset X := Q ∪ R
  let U31 : Finset X := R ∪ P
  have hU12A : U12 ⊆ A := Finset.union_subset hPA hQA
  have hU23A : U23 ⊆ A := Finset.union_subset hQA hRA
  have hU31A : U31 ⊆ A := Finset.union_subset hRA hPA
  let hUltra12 : ∀ x ∈ U12, ∀ y ∈ U12, ∀ z ∈ U12,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU12A hx) y (hU12A hy) z (hU12A hz)
  let hUltra23 : ∀ x ∈ U23, ∀ y ∈ U23, ∀ z ∈ U23,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU23A hx) y (hU23A hy) z (hU23A hz)
  let hUltra31 : ∀ x ∈ U31, ∀ y ∈ U31, ∀ z ∈ U31,
      dist x z ≤ max (dist x y) (dist y z) :=
    fun x hx y hy z hz => hUltra x (hU31A hx) y (hU31A hy) z (hU31A hz)
  have hU12card : 2 ≤ U12.card := by
    rw [Finset.card_union_of_disjoint hPQ]
    exact Nat.add_le_add (Finset.card_pos.mpr hP) (Finset.card_pos.mpr hQ) |>.trans (by omega)
  have hU23card : 2 ≤ U23.card := by
    rw [Finset.card_union_of_disjoint hQR]
    exact Nat.add_le_add (Finset.card_pos.mpr hQ) (Finset.card_pos.mpr hR) |>.trans (by omega)
  have hU31card : 2 ≤ U31.card := by
    rw [Finset.card_union_of_disjoint hRP]
    exact Nat.add_le_add (Finset.card_pos.mpr hR) (Finset.card_pos.mpr hP) |>.trans (by omega)
  let c12 : ℕ → ℝ := fun i => (U12.card : ℝ) -
    (ultrametricAdjustedClassCardAt A U12 hUltra12 i : ℝ)
  let c23 : ℕ → ℝ := fun i => (U23.card : ℝ) -
    (ultrametricAdjustedClassCardAt A U23 hUltra23 i : ℝ)
  let c31 : ℕ → ℝ := fun i => (U31.card : ℝ) -
    (ultrametricAdjustedClassCardAt A U31 hUltra31 i : ℝ)
  let cA : ℕ → ℝ := fun i => (A.card : ℝ) -
    (ultrametricAdjustedClassCardAt A A hUltra i : ℝ)
  let g : ℕ → ℝ := fun i =>
    Real.log ((ultrametricThresholdList A).getD (i + 1) (Metric.diam (A : Set X))) -
      Real.log ((ultrametricThresholdList A).getD i (Metric.diam (A : Set X)))
  have hcoeff : ∀ i ∈ Finset.Ico 0 (ultrametricThresholdList A).length,
      c12 i + c23 i + c31 i ≤ 2 * cA i := by
    intro i hi
    have h := pairwise_union_adjusted_class_deficit_bound_at A hUltra P Q R
      hPA hQA hRA hcover hPQ hQR hRP hP hQ hR i
    simpa [c12, c23, c31, cA, U12, U23, U31, hUltra12, hUltra23, hUltra31] using h
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega : 0 < A.card)
  have hzero12 := ultrametricAdjustedClassCardAt_zero_eq_card (A := A) (B := U12)
    hAne hUltra12 hU12card
  have hzero23 := ultrametricAdjustedClassCardAt_zero_eq_card (A := A) (B := U23)
    hAne hUltra23 hU23card
  have hzero31 := ultrametricAdjustedClassCardAt_zero_eq_card (A := A) (B := U31)
    hAne hUltra31 hU31card
  have hzeroA := ultrametricAdjustedClassCardAt_zero_eq_card (A := A) (B := A)
    hAne hUltra hAcard
  have hzero : c12 0 + c23 0 + c31 0 = 2 * cA 0 := by
    simp [c12, c23, c31, cA, hzero12, hzero23, hzero31, hzeroA]
  have hloggap : ∀ i ∈ Finset.Ico 0 (ultrametricThresholdList A).length,
      0 < i → 0 ≤ g i := by
    intro i _ hi
    exact ultrametricThresholdList_log_gap_nonneg hAcard hi
  have hweighted := sum_three_weighted_coefficients_le c12 c23 c31 cA g
    (K := (ultrametricThresholdList A).length) hcoeff hzero hloggap
  have hFactorA := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := A) (T := T) (Finset.Subset.rfl) hAcard hT hminA hUltra
  have hFactor12 := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := U12) (T := T12) hU12A hU12card hT12 hmin12 hUltra12
  have hFactor23 := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := U23) (T := T23) hU23A hU23card hT23 hmin23 hUltra23
  have hFactor31 := tree_factor_log_gap_eq_adjusted_class_sum_on_subset
    (A := A) (B := U31) (T := T31) hU31A hU31card hT31 hmin31 hUltra31
  have hF12 : Finset.sum Finset.univ (fun f : Option T12.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c12 i * g i) := by
    simpa [c12, g, U12] using hFactor12
  have hF23 : Finset.sum Finset.univ (fun f : Option T23.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c23 i * g i) := by
    simpa [c23, g, U23] using hFactor23
  have hF31 : Finset.sum Finset.univ (fun f : Option T31.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c31 i * g i) := by
    simpa [c31, g, U31] using hFactor31
  have hFA : Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => cA i * g i) := by
    simpa [cA, g] using hFactorA
  have hsplit : Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
      (fun i => (c12 i + c23 i + c31 i) * g i) =
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c12 i * g i) +
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c23 i * g i) +
      Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length) (fun i => c31 i * g i) := by
    calc
      _ = Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
          (fun i => (c12 i * g i + c23 i * g i) + c31 i * g i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hgap : (Finset.sum Finset.univ (fun f : Option T12.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) +
      Finset.sum Finset.univ (fun f : Option T23.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) +
      Finset.sum Finset.univ (fun f : Option T31.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f))) ≤
      2 * Finset.sum Finset.univ (fun f : Option T.edgeSet =>
        Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) := by
    calc
      _ = Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
            (fun i => c12 i * g i) +
          Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
            (fun i => c23 i * g i) +
          Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
            (fun i => c31 i * g i) := by rw [hF12, hF23, hF31]
      _ = Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
            (fun i => (c12 i + c23 i + c31 i) * g i) := hsplit.symm
      _ ≤ 2 * Finset.sum (Finset.Ico 0 (ultrametricThresholdList A).length)
            (fun i => cA i * g i) := hweighted
      _ = 2 * Finset.sum Finset.univ (fun f : Option T.edgeSet =>
            Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) := by
        rw [← hFA]
  have hcount := pairwise_union_card_sum_eq_of_partition A P Q R hcover hPQ hQR hRP
  have hDpos : 0 < Metric.diam (A : Set X) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (A.finite_toSet.isBounded) hx hy)
  let p12 := ∏ e ∈ T12.edgeFinset,
    ultrametricTreeEdgeLength (e : Sym2 (P ∪ Q : Finset X))
  let p23 := ∏ e ∈ T23.edgeFinset,
    ultrametricTreeEdgeLength (e : Sym2 (Q ∪ R : Finset X))
  let p31 := ∏ e ∈ T31.edgeFinset,
    ultrametricTreeEdgeLength (e : Sym2 (R ∪ P : Finset X))
  let pA := ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)
  have hp12 : 0 < p12 := by
    apply Finset.prod_pos
    intro e he
    exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
  have hp23 : 0 < p23 := by
    apply Finset.prod_pos
    intro e he
    exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
  have hp31 : 0 < p31 := by
    apply Finset.prod_pos
    intro e he
    exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
  have hpA : 0 < pA := by
    apply Finset.prod_pos
    intro e he
    exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
  let r12 := Metric.diam (U12 : Set X) * p12
  let r23 := Metric.diam (U23 : Set X) * p23
  let r31 := Metric.diam (U31 : Set X) * p31
  let rA := Metric.diam (A : Set X) * pA
  have hweight12 := sum_log_option_tree_factor_weight_eq hT12 hU12card
  have hweight23 := sum_log_option_tree_factor_weight_eq hT23 hU23card
  have hweight31 := sum_log_option_tree_factor_weight_eq hT31 hU31card
  have hweightA := sum_log_option_tree_factor_weight_eq hT hAcard
  have hconst12 : Finset.sum Finset.univ
      (fun _ : Option T12.edgeSet => Real.log (Metric.diam (A : Set X))) =
      (U12.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
    have hcard : Fintype.card (Option T12.edgeSet) = Fintype.card U12 := by
      rw [Fintype.card_option, SimpleGraph.card_edgeSet]
      exact_mod_cast hT12.card_edgeFinset
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp only [Fintype.card_coe]
  have hconst23 : Finset.sum Finset.univ
      (fun _ : Option T23.edgeSet => Real.log (Metric.diam (A : Set X))) =
      (U23.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
    have hcard : Fintype.card (Option T23.edgeSet) = Fintype.card U23 := by
      rw [Fintype.card_option, SimpleGraph.card_edgeSet]
      exact_mod_cast hT23.card_edgeFinset
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp only [Fintype.card_coe]
  have hconst31 : Finset.sum Finset.univ
      (fun _ : Option T31.edgeSet => Real.log (Metric.diam (A : Set X))) =
      (U31.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
    have hcard : Fintype.card (Option T31.edgeSet) = Fintype.card U31 := by
      rw [Fintype.card_option, SimpleGraph.card_edgeSet]
      exact_mod_cast hT31.card_edgeFinset
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp only [Fintype.card_coe]
  have hconstA : Finset.sum Finset.univ
      (fun _ : Option T.edgeSet => Real.log (Metric.diam (A : Set X))) =
      (A.card : ℝ) * Real.log (Metric.diam (A : Set X)) := by
    have hcard : Fintype.card (Option T.edgeSet) = Fintype.card A := by
      rw [Fintype.card_option, SimpleGraph.card_edgeSet]
      exact_mod_cast hT.card_edgeFinset
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp only [Fintype.card_coe]
  have h12 : Finset.sum Finset.univ (fun f : Option T12.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      (Fintype.card U12 : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r12 := by
    rw [Finset.sum_sub_distrib, hconst12, hweight12]
    simp only [Fintype.card_coe, r12, p12, U12]
  have h23 : Finset.sum Finset.univ (fun f : Option T23.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      (Fintype.card U23 : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r23 := by
    rw [Finset.sum_sub_distrib, hconst23, hweight23]
    simp only [Fintype.card_coe, r23, p23, U23]
  have h31 : Finset.sum Finset.univ (fun f : Option T31.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      (Fintype.card U31 : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log r31 := by
    rw [Finset.sum_sub_distrib, hconst31, hweight31]
    simp only [Fintype.card_coe, r31, p31, U31]
  have hA : Finset.sum Finset.univ (fun f : Option T.edgeSet =>
      Real.log (Metric.diam (A : Set X)) - Real.log (ultrametricTreeFactorWeight f)) =
      (Fintype.card A : ℝ) * Real.log (Metric.diam (A : Set X)) - Real.log rA := by
    rw [Finset.sum_sub_distrib, hconstA, hweightA]
    simp only [Fintype.card_coe, rA, pA]
  have hdiam12 : 0 < Metric.diam (U12 : Set X) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < U12.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (U12.finite_toSet.isBounded) hx hy)
  have hdiam23 : 0 < Metric.diam (U23 : Set X) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < U23.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (U23.finite_toSet.isBounded) hx hy)
  have hdiam31 : 0 < Metric.diam (U31 : Set X) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < U31.card)
    exact lt_of_lt_of_le (dist_pos.mpr hxy)
      (Metric.dist_le_diam_of_mem (U31.finite_toSet.isBounded) hx hy)
  have hnum12 : Fintype.card (Option T12.edgeSet) = Fintype.card U12 := by
    rw [Fintype.card_option, SimpleGraph.card_edgeSet]
    exact_mod_cast hT12.card_edgeFinset
  have hnum23 : Fintype.card (Option T23.edgeSet) = Fintype.card U23 := by
    rw [Fintype.card_option, SimpleGraph.card_edgeSet]
    exact_mod_cast hT23.card_edgeFinset
  have hnum31 : Fintype.card (Option T31.edgeSet) = Fintype.card U31 := by
    rw [Fintype.card_option, SimpleGraph.card_edgeSet]
    exact_mod_cast hT31.card_edgeFinset
  have hnumA : Fintype.card (Option T.edgeSet) = Fintype.card A := by
    rw [Fintype.card_option, SimpleGraph.card_edgeSet]
    exact_mod_cast hT.card_edgeFinset
  have hcountOpt : Fintype.card (Option T12.edgeSet) +
      Fintype.card (Option T23.edgeSet) + Fintype.card (Option T31.edgeSet) =
      2 * Fintype.card (Option T.edgeSet) := by
    rw [hnum12, hnum23, hnum31, hnumA]
    simpa only [Fintype.card_coe] using hcount
  have h12' := h12
  have h23' := h23
  have h31' := h31
  have hA' := hA
  rw [← hnum12] at h12'
  rw [← hnum23] at h23'
  rw [← hnum31] at h31'
  rw [← hnumA] at hA'
  have hbound := product_lower_bound_of_factor_log_identities (Metric.diam (A : Set X))
    r12 r23 r31 rA (ultrametricTreeFactorWeight) (ultrametricTreeFactorWeight)
    (ultrametricTreeFactorWeight) (ultrametricTreeFactorWeight) hcountOpt hgap h12' h23' h31' hA'
    (mul_pos hdiam12 hp12) (mul_pos hdiam23 hp23) (mul_pos hdiam31 hp31)
    (mul_pos hDpos hpA)
  simpa only [U12, U23, U31, r12, r23, r31, rA, p12, p23, p31, pA] using hbound

universe u

private structure RootedParentMap {X : Type u} [MetricSpace X] (A : Finset X) where
  root : A
  parent : A → A
  parent_root : parent root = root
  reaches_root : ∀ x, ∃ n, parent^[n] x = root

set_option linter.style.haveILetI false in
set_option linter.unnecessarySimpa false in
private theorem exists_rooted_parent_nonroot_product {X : Type u}
    [MetricSpace X] [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (hAne : A.Nonempty)
    {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) :
    ∃ d : RootedParentMap A,
      ∏ x ∈ Finset.univ.erase d.root,
        Metric.diam (insert (d.parent x : X)
          ((↑) '' {y : A | ∃ n, d.parent^[n] y = x})) =
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) := by
  classical
  suffices hrec : ∀ n {Y : Type u} [MetricSpace Y] [DecidableEq Y]
      (B : Finset Y), B.card = n → B.Nonempty →
      (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
        dist x z ≤ max (dist x y) (dist y z)) →
      ∀ {G : SimpleGraph B} [Fintype G.edgeSet], G.IsTree →
        (∀ (G' : SimpleGraph B) [Fintype G'.edgeSet], G'.IsTree →
          ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) ≤
          ∏ e ∈ G'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B)) →
        ∃ d : RootedParentMap B,
          ∏ x ∈ Finset.univ.erase d.root,
            Metric.diam (insert (d.parent x : Y)
              ((↑) '' {y : B | ∃ n, d.parent^[n] y = x})) =
          ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) by
    exact hrec A.card (Y := X) A rfl hAne hUltra (G := T) hT hmin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y instY instDecEq B hBn hBne hB G hGfin hG hminG
    by_cases hBcard : B.card = 1
    · obtain ⟨r, p, hpr, hreach, -, hnonroot⟩ :=
        exists_rooted_parent_factor_eq_diam_of_card_eq_one B hBcard
      have htreeEdges : G.edgeFinset.card = 0 := by
        have hcard := hG.card_edgeFinset
        have hvertices : Fintype.card B = 1 := by simp [Fintype.card_coe, hBcard]
        have hcard' : G.edgeFinset.card + 1 = 1 := by simpa [hvertices] using hcard
        omega
      have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp htreeEdges
      refine ⟨⟨r, p, hpr, hreach⟩, ?_⟩
      simpa [hempty] using hnonroot
    · have hBcard' : 2 ≤ B.card := by
        have hpos := hBne.card_pos
        omega
      have hDpos : 0 < Metric.diam (B : Set Y) := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
        exact lt_of_lt_of_le (dist_pos.mpr hxy)
          (Metric.dist_le_diam_of_mem (B.finite_toSet.isBounded) hx hy)
      let S := ultrametricStrictThresholdSetoid B hB (Metric.diam (B : Set Y)) hDpos
      let β := Quotient S
      letI : Fintype β := Fintype.ofFinite β
      letI : DecidableEq β := Classical.decEq β
      let cls : B → β := Quotient.mk S
      let block (q : β) := strictDiameterBlock B hB hDpos q
      let blockTree (q : β) := G.induce (block q : Set B)
      have hBlockNonempty (q : β) : (block q).Nonempty := by
        simpa [block] using strictDiameterBlock_nonempty B hB hDpos q
      have hBlockProper (q : β) : (block q).card < B.card := by
        simpa [block] using strictDiameterBlock_card_lt B hB hBcard' hDpos q
      have hBlockUltra (q : β) : ∀ x ∈ block q, ∀ y ∈ block q, ∀ z ∈ block q,
          dist x z ≤ max (dist x y) (dist y z) := by
        intro x hx y hy z hz
        exact hB x x.property y y.property z z.property
      have hBlockData (q : β) : ∃ d : RootedParentMap (block q),
          ∏ x ∈ Finset.univ.erase d.root,
            Metric.diam (insert (d.parent x : B)
              ((↑) '' {y : block q | ∃ n, d.parent^[n] y = x})) =
          ∏ e ∈ (blockTree q).edgeFinset,
            ultrametricTreeEdgeLength (e : Sym2 (block q)) := by
        have hBlockTree : (blockTree q).IsTree := by
          simpa [blockTree, block] using
            (minimum_tree_induce_strict_diameter_block_isTree B hB hBcard' hDpos hG hminG q)
        have hBlockMin : ∀ (G' : SimpleGraph (block q)) [Fintype G'.edgeSet],
            G'.IsTree →
            ∏ e ∈ (blockTree q).edgeFinset,
                ultrametricTreeEdgeLength (e : Sym2 (block q)) ≤
              ∏ e ∈ G'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 (block q)) := by
          intro G' inst hG'
          simpa [blockTree, block] using
            (minimum_tree_induce_strict_diameter_block_isMinimum hB hBcard' hDpos
              hG hminG q G' hG')
        obtain ⟨d, hd⟩ := ih (block q).card (by simpa [hBn] using hBlockProper q)
          (Y := B) (block q) rfl (hBlockNonempty q)
          (hBlockUltra q) (G := blockTree q) hBlockTree hBlockMin
        refine ⟨d, ?_⟩
        convert hd using 1
      choose localData localProduct using hBlockData
      let root : β → B := fun q => localData q |>.root
      let localParent : (q : β) → block q → block q := fun q => (localData q).parent
      let parent : β → B → B := fun q x =>
        if hx : x ∈ block q then localParent q ⟨x, hx⟩ else root q
      have hrootClass : ∀ q, cls (root q) = q := by
        intro q
        have hx : root q ∈ block q := by
          simpa [root] using (localData q).root.property
        have hx' : root q ∈ strictDiameterBlock B hB hDpos q := by simpa [block] using hx
        exact (mem_strictDiameterBlock B hB hDpos q (root q)).1 hx'
      have hparentClass : ∀ q x, cls x = q → cls (parent q x) = q := by
        intro q x hx
        have hxBlock : x ∈ block q := by
          exact (mem_strictDiameterBlock B hB hDpos q x).2 (by simpa [cls] using hx)
        have hparentValue : parent q x = localParent q ⟨x, hxBlock⟩ := by
          simp [parent, hxBlock]
        rw [hparentValue]
        exact (mem_strictDiameterBlock B hB hDpos q
          (localParent q ⟨x, hxBlock⟩ : B)).1
          (by simpa [block] using (localParent q ⟨x, hxBlock⟩).property)
      have hparentRoot : ∀ q, parent q (root q) = root q := by
        intro q
        have hxBlock : root q ∈ block q := by
          simpa [root, block] using (localData q).root.property
        simpa [parent, localParent, root, hxBlock] using (localData q).parent_root
      have hlocalReach : ∀ q x, cls x = q → ∃ n, (parent q)^[n] x = root q := by
        intro q x hx
        have hxBlock : x ∈ block q := by
          exact (mem_strictDiameterBlock B hB hDpos q x).2 (by simpa [cls] using hx)
        let xB : block q := ⟨x, hxBlock⟩
        have hp : ∀ y : block q, parent q (y : B) = ((localParent q y : block q) : B) := by
          intro y
          simp [parent, y.property]
        obtain ⟨n, hn⟩ := (localData q).reaches_root xB
        refine ⟨n, ?_⟩
        have hiter := iterate_coe_parent_eq (fun y : B => y ∈ block q)
          (localParent q) (parent q) hp n xB
        exact hiter.trans (congrArg Subtype.val hn)
      let q₀ : β := cls (Classical.choice hBne.to_subtype)
      let pGlobal := gluedBlockParent cls q₀ root parent
      have hrootFixed : pGlobal (root q₀) = root q₀ := by
        simp [pGlobal, gluedBlockParent, hrootClass q₀, hparentRoot q₀]
      have hglobalReach : ∀ x, ∃ n, pGlobal^[n] x = root q₀ :=
        gluedBlockParent_reaches_root cls q₀ root hrootClass parent hparentClass hlocalReach
      have hSrel : ∀ x y : B, S.r x y ↔ dist (x : Y) y < Metric.diam (B : Set Y) := by
        intro x y
        rfl
      have hcross : ∀ q, q ≠ q₀ →
          dist (root q₀ : Y) (root q : Y) = Metric.diam (B : Set Y) := by
        intro q hq
        apply dist_eq_diam_of_strict_classes_ne hSrel
        intro h
        exact hq.symm (hrootClass q₀ |>.symm.trans (h.trans (hrootClass q)))
      have hglue := gluedBlockParent_sweep_factor_product_eq
        (val := fun x : B => (x : Y)) (hval := fun x => x.property) cls q₀ root
        hrootClass parent hparentClass hparentRoot hlocalReach hcross
      have hlocalAmbient (q : β) :
          ∏ x ∈ Finset.univ.filter (fun x : B => cls x = q ∧ x ≠ root q),
            Metric.diam (insert (parent q x : Y)
              ((↑) '' {y : B | cls y = q ∧ ∃ n, (parent q)^[n] y = x})) =
          ∏ e ∈ (blockTree q).edgeFinset,
            ultrametricTreeEdgeLength (e : Sym2 (block q)) := by
        have hp : ∀ x : block q, parent q (x : B) = ((localParent q x : block q) : B) := by
          intro x
          simp [parent, x.property]
        letI : Fintype {x : B // x ∈ block q} := Finset.Subtype.fintype (block q)
        have htransport := prod_subtype_parent_factor_eq_ambient
          (val := fun x : B => (x : Y)) cls q root
          (fun x : B => x ∈ block q)
          (by intro x; exact mem_strictDiameterBlock B hB hDpos q x)
          (localData q).root (rfl) (localParent q) (parent q) hp
        have hfactorIso (x : block q) :
            Metric.diam (insert (localParent q x : B)
              ((↑) '' {y : block q | ∃ n, (localParent q)^[n] y = x})) =
            Metric.diam (insert ((localParent q x : B) : Y)
              ((Subtype.val : B → Y) ''
                ((Subtype.val : block q → B) ''
                  {y : block q | ∃ n, (localParent q)^[n] y = x}))) := by
          let s : Set B := insert (localParent q x : B)
            ((Subtype.val : block q → B) ''
              {y : block q | ∃ n, (localParent q)^[n] y = x})
          have h := isometry_subtype_coe.diam_image s
          have himage : (Subtype.val : B → Y) '' s =
              insert ((localParent q x : B) : Y)
                ((Subtype.val : B → Y) ''
                  ((Subtype.val : block q → B) ''
                    {y : block q | ∃ n, (localParent q)^[n] y = x})) := by
            ext z
            simp [s, Set.image_insert_eq, Set.image_image]
          rw [← himage]
          exact h.symm
        have hprodIso :
            ∏ x ∈ Finset.univ.erase (localData q).root,
              Metric.diam (insert ((localParent q x : B) : Y)
                ((Subtype.val : B → Y) ''
                  ((Subtype.val : block q → B) ''
                    {y : block q | ∃ n, (localParent q)^[n] y = x}))) =
              ∏ e ∈ (blockTree q).edgeFinset,
                ultrametricTreeEdgeLength (e : Sym2 (block q)) := by
          calc
            _ = ∏ x ∈ Finset.univ.erase (localData q).root,
                Metric.diam (insert (localParent q x : B)
                  ((↑) '' {y : block q | ∃ n, (localParent q)^[n] y = x})) := by
              apply Finset.prod_congr rfl
              intro x hx
              exact (hfactorIso x).symm
            _ = _ := by simpa [localParent] using localProduct q
        have hprodIso' :
            ∏ x ∈ Finset.univ.erase (localData q).root,
              Metric.diam (insert ((localParent q x : B) : Y)
                ((fun y : block q => ((y : B) : Y)) ''
                  {y : block q | ∃ n, (localParent q)^[n] y = x})) =
            ∏ e ∈ (blockTree q).edgeFinset,
              ultrametricTreeEdgeLength (e : Sym2 (block q)) := by
          simpa only [Set.image_image] using hprodIso
        exact htransport.symm.trans hprodIso'
      have hglue' :
          ∏ x : B, (if x = root q₀ then Metric.diam (B : Set Y) else
            Metric.diam (insert (pGlobal x : Y)
              ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x}))) =
          Metric.diam (B : Set Y) ^ Fintype.card β *
            ∏ q : β, ∏ e ∈ (blockTree q).edgeFinset,
              ultrametricTreeEdgeLength (e : Sym2 (block q)) := by
        rw [hglue]
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        rw [hlocalAmbient q]
      have hblockprod := strict_diameter_tree_product_eq_diameter_pow_mul_block_products
        hB hBcard' hDpos hG hminG
      have hdecomp : ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) =
          Metric.diam (B : Set Y) ^ (Fintype.card β - 1) *
            ∏ q : β, ∏ e ∈ (blockTree q).edgeFinset,
              ultrametricTreeEdgeLength (e : Sym2 (block q)) := by
        simpa [blockTree, block, S] using hblockprod
      have hfull :
          ∏ x : B, (if x = root q₀ then Metric.diam (B : Set Y) else
            Metric.diam (insert (pGlobal x : Y)
              ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x}))) =
          Metric.diam (B : Set Y) *
            ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := by
        rw [hglue', hdecomp]
        have hc : 2 ≤ Fintype.card β := by
          simpa [β, S] using strict_diameter_quotient_card_ge_two B hB hBcard' hDpos
        have hc' : Fintype.card β - 1 + 1 = Fintype.card β := by omega
        have hpow : (Metric.diam (B : Set Y)) ^ Fintype.card β =
            Metric.diam (B : Set Y) *
              (Metric.diam (B : Set Y)) ^ (Fintype.card β - 1) := by
          calc
            _ = (Metric.diam (B : Set Y)) ^ (Fintype.card β - 1 + 1) := by rw [hc']
            _ = (Metric.diam (B : Set Y)) ^ (Fintype.card β - 1) *
                Metric.diam (B : Set Y) := by rw [pow_succ]
            _ = _ := by ring
        rw [hpow]
        ring
      have hnonroot :
          ∏ x ∈ Finset.univ.erase (root q₀),
            Metric.diam (insert (pGlobal x : Y)
              ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x})) =
          ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := by
        have hfactor := Finset.prod_erase_mul (Finset.univ : Finset B)
          (fun x => if x = root q₀ then Metric.diam (B : Set Y) else
            Metric.diam (insert (pGlobal x : Y)
              ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x})))
          (Finset.mem_univ (root q₀))
        rw [← hfactor] at hfull
        have hprodErase :
            ∏ x ∈ Finset.univ.erase (root q₀),
              (if x = root q₀ then Metric.diam (B : Set Y) else
                Metric.diam (insert (pGlobal x : Y)
                  ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x}))) =
            ∏ x ∈ Finset.univ.erase (root q₀),
              Metric.diam (insert (pGlobal x : Y)
                ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x})) := by
          apply Finset.prod_congr rfl
          intro x hx
          simp [Finset.mem_erase.mp hx]
        have hwhole :
            (∏ x ∈ Finset.univ.erase (root q₀),
              (if x = root q₀ then Metric.diam (B : Set Y) else
                Metric.diam (insert (pGlobal x : Y)
                  ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x})))) *
              Metric.diam (B : Set Y) =
            ∏ x,
              if x = root q₀ then Metric.diam (B : Set Y) else
                Metric.diam (insert (pGlobal x : Y)
                  ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x})) := by
          calc
            _ = (∏ x ∈ Finset.univ.erase (root q₀),
                  (if x = root q₀ then Metric.diam (B : Set Y) else
                    Metric.diam (insert (pGlobal x : Y)
                      ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x})))) *
                Metric.diam (B : Set Y) := by
                  rw [hprodErase]
            _ = _ := by
              simpa [Finset.prod_erase_mul, Finset.mem_univ] using hfactor
        have hfull' :
            (∏ x,
              if x = root q₀ then Metric.diam (B : Set Y) else
                Metric.diam (insert (pGlobal x : Y)
                  ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x}))) =
              Metric.diam (B : Set Y) *
                ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := by
          calc
            _ = _ := hfactor.symm
            _ = _ := hfull
        have hcancel : Metric.diam (B : Set Y) *
            (∏ x ∈ Finset.univ.erase (root q₀),
              Metric.diam (insert (pGlobal x : Y)
                ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x}))) =
            Metric.diam (B : Set Y) *
              ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := by
          calc
            _ = (∏ x ∈ Finset.univ.erase (root q₀),
                  (if x = root q₀ then Metric.diam (B : Set Y) else
                    Metric.diam (insert (pGlobal x : Y)
                      ((↑) '' {y : B | ∃ n, pGlobal^[n] y = x})))) *
                Metric.diam (B : Set Y) := by
                  rw [mul_comm]
                  rw [← hprodErase]
            _ = _ := hwhole
            _ = _ := hfull'
        exact mul_left_cancel₀ hDpos.ne' hcancel
      refine ⟨⟨root q₀, pGlobal, hrootFixed, hglobalReach⟩, ?_⟩
      exact hnonroot

private theorem threePartDistance_eq_diam_mul_minTreeProduct
    {X : Type*} [MetricSpace X] [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hAcard : 2 ≤ A.card) {T : SimpleGraph A} [instT : Fintype T.edgeSet]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) :
    threePartDistance A = Metric.diam (A : Set X) *
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) := by
  classical
  suffices hrec : ∀ n (B : Finset X), B.card = n → 2 ≤ B.card →
      (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
        dist x z ≤ max (dist x y) (dist y z)) →
      ∀ {G : SimpleGraph B} [Fintype G.edgeSet], G.IsTree →
        (∀ (G' : SimpleGraph B) [Fintype G'.edgeSet], G'.IsTree →
          ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) ≤
          ∏ e ∈ G'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B)) →
        threePartDistance B = Metric.diam (B : Set X) *
          ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) by
    exact hrec A.card A rfl hAcard hUltra hT hmin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hBn hBcard hB G hGfin hG hminG
    by_cases hB3 : 3 ≤ B.card
    · have hDpos : 0 < Metric.diam (B : Set X) := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
        exact lt_of_lt_of_le (dist_pos.mpr hxy)
          (Metric.dist_le_diam_of_mem (B.finite_toSet.isBounded) hx hy)
      let : Fintype (Quotient (ultrametricStrictThresholdSetoid B hB
          (Metric.diam (B : Set X)) hDpos)) := Fintype.ofFinite _
      have hquot := strict_diameter_quotient_card_ge_two B hB hBcard hDpos
      obtain ⟨P, Q, R, hPA, hQA, hRA, hcover, hPQ, hQR, hRP, hP, hQ, hR,
          hclassEq⟩ := exists_pairwise_adjusted_class_count_eq_at_all_indices
            B hB hB3 hDpos hquot
      let U12 : Finset X := P ∪ Q
      let U23 : Finset X := Q ∪ R
      let U31 : Finset X := R ∪ P
      have hU12A : U12 ⊆ B := Finset.union_subset hPA hQA
      have hU23A : U23 ⊆ B := Finset.union_subset hQA hRA
      have hU31A : U31 ⊆ B := Finset.union_subset hRA hPA
      let hUltra12 : ∀ x ∈ U12, ∀ y ∈ U12, ∀ z ∈ U12,
          dist x z ≤ max (dist x y) (dist y z) :=
        fun x hx y hy z hz => hB x (hU12A hx) y (hU12A hy) z (hU12A hz)
      let hUltra23 : ∀ x ∈ U23, ∀ y ∈ U23, ∀ z ∈ U23,
          dist x z ≤ max (dist x y) (dist y z) :=
        fun x hx y hy z hz => hB x (hU23A hx) y (hU23A hy) z (hU23A hz)
      let hUltra31 : ∀ x ∈ U31, ∀ y ∈ U31, ∀ z ∈ U31,
          dist x z ≤ max (dist x y) (dist y z) :=
        fun x hx y hy z hz => hB x (hU31A hx) y (hU31A hy) z (hU31A hz)
      have hU12card : 2 ≤ U12.card := by
        rw [Finset.card_union_of_disjoint hPQ]
        exact Nat.add_le_add (Finset.card_pos.mpr hP) (Finset.card_pos.mpr hQ) |>.trans (by omega)
      have hU23card : 2 ≤ U23.card := by
        rw [Finset.card_union_of_disjoint hQR]
        exact Nat.add_le_add (Finset.card_pos.mpr hQ) (Finset.card_pos.mpr hR) |>.trans (by omega)
      have hU31card : 2 ≤ U31.card := by
        rw [Finset.card_union_of_disjoint hRP]
        exact Nat.add_le_add (Finset.card_pos.mpr hR) (Finset.card_pos.mpr hP) |>.trans (by omega)
      have hRcomp12 : (B \ U12).Nonempty := by
        rcases hR with ⟨r, hr⟩
        refine ⟨r, Finset.mem_sdiff.mpr ⟨hRA hr, ?_⟩⟩
        intro hpq
        rcases Finset.mem_union.mp hpq with hp | hq
        · exact Finset.disjoint_left.mp hRP hr hp
        · exact Finset.disjoint_left.mp hQR hq hr
      have hRcomp23 : (B \ U23).Nonempty := by
        rcases hP with ⟨p, hp⟩
        refine ⟨p, Finset.mem_sdiff.mpr ⟨hPA hp, ?_⟩⟩
        intro hqr
        rcases Finset.mem_union.mp hqr with hq | hr
        · exact Finset.disjoint_left.mp hPQ hp hq
        · exact Finset.disjoint_left.mp hRP.symm hp hr
      have hRcomp31 : (B \ U31).Nonempty := by
        rcases hQ with ⟨q, hq⟩
        refine ⟨q, Finset.mem_sdiff.mpr ⟨hQA hq, ?_⟩⟩
        intro hrp
        rcases Finset.mem_union.mp hrp with hr | hp
        · exact Finset.disjoint_left.mp hQR hq hr
        · exact Finset.disjoint_left.mp hPQ.symm hq hp
      have hU12lt : U12.card < n := by
        rw [← hBn]
        exact card_union_lt hPA hQA hRcomp12
      have hU23lt : U23.card < n := by
        rw [← hBn]
        exact card_union_lt hQA hRA hRcomp23
      have hU31lt : U31.card < n := by
        rw [← hBn]
        exact card_union_lt hRA hPA hRcomp31
      have getChildIdentity (C : Finset X) (hCn : C.card < n)
          (hCUltra : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C,
            dist x z ≤ max (dist x y) (dist y z)) (hCcard : 2 ≤ C.card) :
          ∃ S : SimpleGraph C, S.IsTree ∧
            (∀ (S' : SimpleGraph C) [Fintype S'.edgeSet], S'.IsTree →
              ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 C) ≤
              ∏ e ∈ S'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 C)) ∧
            threePartDistance C = Metric.diam (C : Set X) *
              ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 C) := by
        have hCne : C.Nonempty := Finset.card_pos.mp (by omega : 0 < C.card)
        obtain ⟨S, hS, hSmin⟩ := exists_isTree_forall_prod_le hCne
        have hSmin' : ∀ (S' : SimpleGraph C) [Fintype S'.edgeSet], S'.IsTree →
            ∏ e ∈ S.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 C) ≤
            ∏ e ∈ S'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 C) := by
          intro S' inst htree
          have hraw := hSmin S' htree
          convert hraw using 1
          · rfl
          · congr 1
            ext e
            simp [SimpleGraph.edgeFinset, Set.toFinset]
        have hSeq := ih C.card hCn C rfl hCcard hCUltra hS hSmin'
        exact ⟨S, hS, hSmin', hSeq⟩
      obtain ⟨T12, hT12, hmin12, hRec12⟩ :=
        getChildIdentity U12 hU12lt hUltra12 hU12card
      obtain ⟨T23, hT23, hmin23, hRec23⟩ :=
        getChildIdentity U23 hU23lt hUltra23 hU23card
      obtain ⟨T31, hT31, hmin31, hRec31⟩ :=
        getChildIdentity U31 hU31lt hUltra31 hU31card
      have hfactor := pairwise_union_tree_factor_log_deficit_eq P Q R
        (T := G) (T12 := T12) (T23 := T23) (T31 := T31)
        hPA hQA hRA hcover hPQ hQR hRP hP hQ hR hBcard hG hT12 hT23 hT31
        hminG hmin12 hmin23 hmin31 hB hclassEq
      have hprodEq := hfactor.2
      have hrootPos : 0 < Metric.diam (B : Set X) *
          ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B) := by
        apply mul_pos hDpos
        apply Finset.prod_pos
        intro e he
        exact ultrametricTreeEdgeLength_pos_of_mem ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
      have hUpper := threePartDistance_le_of_pairwise_product_identity
        hB3 hPA hQA hRA hcover hPQ hQR hRP hP hQ hR
        (Metric.diam (U12 : Set X) *
          ∏ e ∈ T12.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 U12))
        (Metric.diam (U23 : Set X) *
          ∏ e ∈ T23.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 U23))
        (Metric.diam (U31 : Set X) *
          ∏ e ∈ T31.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 U31))
        (Metric.diam (B : Set X) *
          ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B))
        hRec12 hRec23 hRec31 hprodEq hrootPos.le
      obtain ⟨p₁, p₂, hp₁, hp₂, hdisj, hne₁, hne₂, hne₃, hminEq⟩ :=
        exists_threePartDistance_eq (A := B) hB3
      let p₃ : Finset X := B \ (p₁ ∪ p₂)
      have hp₃ : p₃ ⊆ B := Finset.sdiff_subset
      have hp12 : Disjoint p₁ p₂ := hdisj
      have hp23 : Disjoint p₂ p₃ := by
        rw [Finset.disjoint_left]
        intro x hx₂ hx₃
        exact (Finset.mem_sdiff.mp hx₃).2 (Finset.mem_union_right _ hx₂)
      have hp31 : Disjoint p₃ p₁ := by
        rw [Finset.disjoint_left]
        intro x hx₃ hx₁
        exact (Finset.mem_sdiff.mp hx₃).2 (Finset.mem_union_left _ hx₁)
      have hpcover : (p₁ ∪ p₂) ∪ p₃ = B := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hleft | hright
          · rcases Finset.mem_union.mp hleft with h₁ | h₂
            · exact hp₁ h₁
            · exact hp₂ h₂
          · exact (Finset.mem_sdiff.mp hright).1
        · intro hx
          by_cases hleft : x ∈ p₁ ∪ p₂
          · exact Finset.mem_union.mpr (Or.inl hleft)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hleft⟩))
      have hp₁₂card : 2 ≤ (p₁ ∪ p₂).card := by
        rw [Finset.card_union_of_disjoint hp12]
        have h1 : 1 ≤ p₁.card := Finset.card_pos.mpr hne₁
        have h2 : 1 ≤ p₂.card := Finset.card_pos.mpr hne₂
        omega
      have hp₂₃card : 2 ≤ (p₂ ∪ p₃).card := by
        rw [Finset.card_union_of_disjoint hp23]
        have h2 : 1 ≤ p₂.card := Finset.card_pos.mpr hne₂
        have h3 : 1 ≤ p₃.card := Finset.card_pos.mpr hne₃
        omega
      have hp₃₁card : 2 ≤ (p₃ ∪ p₁).card := by
        rw [Finset.card_union_of_disjoint hp31]
        have h3 : 1 ≤ p₃.card := Finset.card_pos.mpr hne₃
        have h1 : 1 ≤ p₁.card := Finset.card_pos.mpr hne₁
        omega
      let hUltra₁₂ : ∀ x ∈ p₁ ∪ p₂, ∀ y ∈ p₁ ∪ p₂, ∀ z ∈ p₁ ∪ p₂,
          dist x z ≤ max (dist x y) (dist y z) :=
        fun x hx y hy z hz => hB x (Finset.union_subset hp₁ hp₂ hx)
          y (Finset.union_subset hp₁ hp₂ hy) z (Finset.union_subset hp₁ hp₂ hz)
      let hUltra₂₃ : ∀ x ∈ p₂ ∪ p₃, ∀ y ∈ p₂ ∪ p₃, ∀ z ∈ p₂ ∪ p₃,
          dist x z ≤ max (dist x y) (dist y z) :=
        fun x hx y hy z hz => hB x (Finset.union_subset hp₂ hp₃ hx)
          y (Finset.union_subset hp₂ hp₃ hy) z (Finset.union_subset hp₂ hp₃ hz)
      let hUltra₃₁ : ∀ x ∈ p₃ ∪ p₁, ∀ y ∈ p₃ ∪ p₁, ∀ z ∈ p₃ ∪ p₁,
          dist x z ≤ max (dist x y) (dist y z) :=
        fun x hx y hy z hz => hB x (Finset.union_subset hp₃ hp₁ hx)
          y (Finset.union_subset hp₃ hp₁ hy) z (Finset.union_subset hp₃ hp₁ hz)
      have hp₁₂lt : (p₁ ∪ p₂).card < n := by
        have hlt := card_union_lt hp₁ hp₂ hne₃
        simpa [hBn] using hlt
      have hp₂₃lt : (p₂ ∪ p₃).card < n := by
        have hmiss : (B \ (p₂ ∪ p₃)).Nonempty := by
          rcases hne₁ with ⟨x, hx⟩
          refine ⟨x, Finset.mem_sdiff.mpr ⟨hp₁ hx, ?_⟩⟩
          intro h
          rcases Finset.mem_union.mp h with hp₂' | hp₃'
          · exact Finset.disjoint_left.mp hp12 hx hp₂'
          · exact (Finset.mem_sdiff.mp hp₃').2 (Finset.mem_union_left _ hx)
        have hlt := card_union_lt hp₂ hp₃ hmiss
        simpa [hBn] using hlt
      have hp₃₁lt : (p₃ ∪ p₁).card < n := by
        have hmiss : (B \ (p₃ ∪ p₁)).Nonempty := by
          rcases hne₂ with ⟨x, hx⟩
          refine ⟨x, Finset.mem_sdiff.mpr ⟨hp₂ hx, ?_⟩⟩
          intro h
          rcases Finset.mem_union.mp h with hp₃' | hp₁'
          · exact (Finset.mem_sdiff.mp hp₃').2 (Finset.mem_union_right _ hx)
          · exact Finset.disjoint_left.mp hp12 hp₁' hx
        have hlt := card_union_lt hp₃ hp₁ hmiss
        simpa [hBn] using hlt
      obtain ⟨S12, hS12, hSmin12, hS12eq⟩ :=
        getChildIdentity (p₁ ∪ p₂) hp₁₂lt hUltra₁₂ hp₁₂card
      obtain ⟨S23, hS23, hSmin23, hS23eq⟩ :=
        getChildIdentity (p₂ ∪ p₃) hp₂₃lt hUltra₂₃ hp₂₃card
      obtain ⟨S31, hS31, hSmin31, hS31eq⟩ :=
        getChildIdentity (p₃ ∪ p₁) hp₃₁lt hUltra₃₁ hp₃₁card
      have hproductLower := pairwise_union_tree_factor_product_lower_bound_of_partition
        p₁ p₂ p₃ (T := G) (T12 := S12) (T23 := S23) (T31 := S31)
        hp₁ hp₂ hp₃ hpcover hp12 hp23 hp31 hne₁ hne₂ hne₃ hBcard
        hG hS12 hS23 hS31 hminG hSmin12 hSmin23 hSmin31 hB
      let hrootFactor := Metric.diam (B : Set X) *
        ∏ e ∈ G.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 B)
      have hlower : hrootFactor ≤ threePartDistance B := by
        rw [hminEq]
        apply Real.le_sqrt_of_sq_le
        have hrootSq : hrootFactor ^ 2 ≤
            threePartDistance (p₁ ∪ p₂) * threePartDistance (p₂ ∪ p₃) *
              threePartDistance (p₃ ∪ p₁) := by
          simpa only [hS12eq, hS23eq, hS31eq] using hproductLower
        nlinarith [hrootPos]
      exact le_antisymm hUpper (by simpa [hrootFactor] using hlower)
    · have hAeq : B.card = 2 := by omega
      have hTreeProd := tree_edge_product_eq_diam_of_card_eq_two hAeq hG
      have hS : threePartDistance B = Metric.diam (B : Set X) ^ 2 := by
        rw [threePartDistance]
        simp [hAeq]
      rw [hS, hTreeProd]
      ring

/-- In a finite ultrametric space, the three-part distance and the sweep product both equal
the diameter times the edge-length product of any minimum-product spanning tree. -/
theorem threePartDistance_eq_sweepProduct_eq_diam_mul_minTreeProduct
    {X : Type*} [MetricSpace X] [DecidableEq X] (A : Finset X)
    (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z))
    (hAcard : 2 ≤ A.card) {T : SimpleGraph A} [instT : Fintype T.edgeSet]
    (hT : T.IsTree)
    (hmin : ∀ (T' : SimpleGraph A) [Fintype T'.edgeSet], T'.IsTree →
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤
      ∏ e ∈ T'.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A)) :
    threePartDistance A = sweepProduct A ∧
      sweepProduct A = Metric.diam (A : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) := by
  classical
  obtain ⟨d, hd⟩ := exists_rooted_parent_nonroot_product A hUltra
    (Finset.card_pos.mp (by omega : 0 < A.card)) hT hmin
  let t : A × (A → A) := (d.root, d.parent)
  have htreeUpper :
      ∏ x : A, Metric.diam (if x = t.1 then (A : Set X)
        else insert (t.2 x : X) ((↑) '' {y : A | ∃ n, t.2^[n] y = x})) =
        Metric.diam (A : Set X) *
          ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) := by
    have hfactor := Finset.prod_erase_mul (Finset.univ : Finset A)
      (fun x => Metric.diam (if x = t.1 then (A : Set X)
        else insert (t.2 x : X) ((↑) '' {y : A | ∃ n, t.2^[n] y = x})))
      (Finset.mem_univ t.1)
    have hnonroot :
        ∏ x ∈ Finset.univ.erase t.1,
          Metric.diam (insert (t.2 x : X) ((↑) '' {y : A | ∃ n, t.2^[n] y = x})) =
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) := by
      simpa [t] using hd
    calc
      _ = (∏ x ∈ Finset.univ.erase t.1,
          Metric.diam (if x = t.1 then (A : Set X)
            else insert (t.2 x : X) ((↑) '' {y : A | ∃ n, t.2^[n] y = x}))) *
          Metric.diam (A : Set X) := by
            rw [← hfactor]
            simp
      _ = Metric.diam (A : Set X) *
          ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) := by
            rw [Finset.prod_congr rfl]
            · rw [hnonroot]
              ring
            · intro x hx
              simp [Finset.mem_erase.mp hx]
  have hupper : sweepProduct A ≤
      Metric.diam (A : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) := by
    apply (sweepProduct_le (t := t) d.parent_root d.reaches_root).trans
    exact htreeUpper.le
  have hTfinset :
      @SimpleGraph.edgeFinset _ T instT =
        @SimpleGraph.edgeFinset _ T T.fintypeEdgeSet := by
    ext e
    simp
  have hlowerCanonical : Metric.diam (A : Set X) *
      ∏ e ∈ @SimpleGraph.edgeFinset _ T T.fintypeEdgeSet,
        ultrametricTreeEdgeLength (e : Sym2 A) ≤ sweepProduct A := by
    simpa [ultrametricTreeEdgeLength] using
      (diam_mul_prod_le_sweepProduct hT (by
        intro T' hT'
        have hminRaw := hmin T' hT'
        rw [hTfinset] at hminRaw
        simpa only [ultrametricTreeEdgeLength] using hminRaw))
  have hlower : Metric.diam (A : Set X) *
      ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) ≤ sweepProduct A := by
    rw [hTfinset]
    exact hlowerCanonical
  have hsweep : sweepProduct A =
      Metric.diam (A : Set X) *
        ∏ e ∈ T.edgeFinset, ultrametricTreeEdgeLength (e : Sym2 A) :=
    le_antisymm hupper hlower
  exact ⟨(threePartDistance_eq_diam_mul_minTreeProduct A hUltra hAcard hT hmin).trans hsweep.symm,
    hsweep⟩

end PercLib.Percolation.Bond
