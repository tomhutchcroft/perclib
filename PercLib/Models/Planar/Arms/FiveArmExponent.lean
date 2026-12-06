/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-05. No upstream proof is copied.
Mathematical reference: H. Kesten, V. Sidoravicius, Y. Zhang, Almost all words are seen in
critical site percolation on the triangular lattice, Electron. J. Probab. 3 (1998), for the
five-arm exponent; P. Nolin, Near-critical percolation in two dimensions, Electron. J. Probab. 13
(2008), paper no. 55, Theorem 24 (the five-arm exponent, lower bound).
-/
module

public import PercLib.Models.Planar.Arms.CorridorGluing
public import PercLib.Models.Planar.Arms.FiveArmLowest
public import PercLib.Models.Planar.Arms.FiveArmSubfamilies
public import PercLib.Models.Planar.Arms.FiveArmUpperBound

/-!
# The five-arm exponent at one half

At `1/2`, the probability `π₅(R)` that a point has five disjoint arms to distance `R`, with
colours `(open, dual, open, open, dual)` (`![true, false, true, true, false]`) in
counterclockwise order, is of order `1 / R²`: `c / R² ≤ π₅(R) ≤ C / R²` for `R ≥ 1`. The upper
bound is Werner's count (`FiveArmUpperBound.lean`). This file proves the lower bound: it conditions
on an explored dual cluster and applies the deterministic construction of `FiveArmLowest.lean`
(`exists_mem_multiArmEvent_five_of_explored`), in which the point is the last vertex of the
frontier of the explored cluster from which a walk of faces outside the cluster, across closed
edges, reaches the right side, and its five arms are the two halves of the frontier, that walk, a
walk of faces through the cluster to the wired column, and an open path beyond the frontier given
by quad duality. Five arms contain four alternating arms, so the probability of four alternating
arms is also at least `c / R²`.

Fix `m ≥ 6`, the box `Λ = [-8m, 8m]²` and its dual box `T = [-8m - 1, 8m] × [-8m, 8m - 1]` with
the left column wired, and let `D` be the explored cluster, the dual cluster of the wired left
column (`PercLib/Models/Planar/Arms/Separation.lean`, section `Explored`).

* **The explored side.** On the event that `ω` crosses `[0, m] × [-8m, 8m]` from bottom to top and
  the dual configuration crosses the box of faces `[-3m, -2m - 1] × [-8m, 8m - 1]` from bottom to
  top and the box of faces `[-8m - 1, -2m - 1] × [-m, m - 1]` from left to right, the explored
  cluster is *admissible*: it lies left of the column `m` (box duality,
  `forall_mem_exploredCluster_lt_of_mem_crossing_one`) and contains the vertical dual crossing,
  which the horizontal one joins to the wired column
  (`exists_walk_mem_exploredCluster_of_dualConfig_mem_crossing`). Two decreasing events and an
  independent increasing one: this event has probability at least `c 20 ^ 3`.
* **The unexplored side.** For a finite set `D₀` of faces, let `E` be the edges whose duals meet
  `D₀`. The event `D = D₀` is determined by `E`. The events that the dual configuration of `ω \ E`
  crosses two horizontal strips of faces below the row `-m` and that `ω ∪ E` crosses the strip
  `[-8m, 8m] × [m, 2m]` are determined by the edges outside `E`, and contain the same crossings
  of `ω`; Harris and independence bound them below by `c 20 ^ 3`.
* **Summing over the explored cluster.** By independence, `P(D = D₀, unexplored crossings) ≥
  c 20 ^ 3 P(D = D₀)`; summing over the admissible `D₀`
  (`MeasureTheory.mul_measure_iUnion_le_measure_iUnion_inter`) and applying
  `exists_mem_multiArmEvent_five_of_explored`, some point of
  `X_m = [-3m, m] × [-4m, 2m + 1]` has five arms to distance `4m` with probability at least
  `c 20 ^ 6`.
* **From the box to `π₅`.** A union bound over `X_m`, translation invariance and monotonicity in
  the radius give `c ≤ R² π₅(R)` for every `R ≥ 1`, with `m = ⌊R / 4⌋ + 6`.

## Main results

* `MeasureTheory.mul_measure_iUnion_le_measure_iUnion_inter`: summing lower bounds over a
  countable partition, the lower-bound twin of `MeasureTheory.measure_iUnion_inter_le`.
* `PercLib.Percolation.Bond.law_mul_law_mul_law_le_law_inter_inter`: two decreasing events and an
  event determined by other pairs.
* `dualConfig_mem_crossing_iff_of_inter_eq`, `law_mul_law_mul_law_le_law_dualConfig_crossing_inter`:
  dual crossings are determined by any region containing the pairs they read; two dual crossings
  and an open crossing in disjoint regions.
* In the namespace `CrossingBounds`,
  `pow_le_law_dualConfig_crossing_zero_inter_dualConfig_crossing_zero_inter_crossing_zero` and
  `pow_le_law_dualConfig_crossing_one_inter_dualConfig_crossing_zero_inter_crossing_one`: the
  crossings of the unexplored region and the good event of the explored side have probability at
  least `c 20 ^ 3`.
* `measurableSet_setOf_exploredCluster_eq`, `exploredCluster_eq_iff_of_inter_eq`: the event that
  the explored cluster equals a finite set is measurable and determined by the edges meeting it.
* `forall_mem_exploredCluster_lt_of_mem_crossing_one`,
  `exists_walk_mem_exploredCluster_of_dualConfig_mem_crossing`: admissibility of the explored
  cluster on the good event.
* `measurableSet_setOf_dualConfig_sdiff_mem_crossing`, `measurableSet_setOf_union_mem_crossing`,
  `dualConfig_sdiff_mem_crossing_iff_of_inter_compl_eq`,
  `union_mem_crossing_iff_of_inter_compl_eq`: crossing events of `ω \ E` and `ω ∪ E`.
* `CrossingBounds.pow_mul_pow_le_law_iUnion_multiArmEvent_five`: the bound at one scale.
* `exists_pos_le_law_iUnion_multiArmEvent_five`: `c₀ ≤ P(some x ∈ X_m has five arms to
  distance 4m)`.
* `exists_pos_le_mul_sq_law_multiArmEvent_five`: `c ≤ R² π₅(R)`.
* `exists_pos_div_sq_le_law_multiArmEvent_five`: `c / R² ≤ π₅(R)` at every point, in real form.
* `exists_multiArmEvent_five_bounds`: **the five-arm exponent**, `c / R² ≤ π₅(R) ≤ C / R²`.
* `exists_pos_div_sq_le_law_multiArmEvent_four`: four alternating arms, `c / R² ≤ π₄(R)`.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site PercLib.Probability
open scoped ENNReal

namespace MeasureTheory

/-- **Summing lower bounds over a countable partition.** Let `A i` be pairwise disjoint measurable
events and `B i` measurable events with `β μ (A i) ≤ μ (A i ∩ B i)`. Then the union of the
`A i ∩ B i` has measure at least `β` times the measure of the union of the `A i`. -/
theorem mul_measure_iUnion_le_measure_iUnion_inter {α ι : Type*} [MeasurableSpace α]
    [Countable ι] (μ : Measure α) {A B : ι → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint A)) {β : ℝ≥0∞}
    (h : ∀ i, β * μ (A i) ≤ μ (A i ∩ B i)) : β * μ (⋃ i, A i) ≤ μ (⋃ i, A i ∩ B i) := by
  rw [measure_iUnion hdisj hA, measure_iUnion
    (hdisj.mono fun _ _ hij => hij.mono inter_subset_left inter_subset_left)
    fun i => (hA i).inter (hB i), ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum h

end MeasureTheory

namespace PercLib.Percolation.Bond

/-- **Two decreasing events and an independent one.** Let `A` and `B` be measurable decreasing
events determined by the pairs in `P`, and `C` a measurable event determined by the pairs in a set
`Q` disjoint from `P`. Then `P(A) P(B) P(C) ≤ P(A ∩ B ∩ C)`: Harris for `A` and `B`, independence
for `C`. -/
theorem law_mul_law_mul_law_le_law_inter_inter {V : Type*} (q : Sym2 V → unitInterval)
    {A B C : Set (Config V)} {P Q : Set (Sym2 V)} (hPQ : Disjoint P Q) (hA : IsLowerSet A)
    (hB : IsLowerSet B) (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hCm : MeasurableSet C)
    (hAP : ∀ ω ω' : Config V, ω ∩ P = ω' ∩ P → (ω ∈ A ↔ ω' ∈ A))
    (hBP : ∀ ω ω' : Config V, ω ∩ P = ω' ∩ P → (ω ∈ B ↔ ω' ∈ B))
    (hCQ : ∀ ω ω' : Config V, ω ∩ Q = ω' ∩ Q → (ω ∈ C ↔ ω' ∈ C)) :
    law q A * law q B * law q C ≤ law q (A ∩ B ∩ C) := by
  have hind := prodBernoulli_inter_of_determined q hPQ (hAm.inter hBm) hCm
    (fun ω ω' h => and_congr (hAP ω ω' h) (hBP ω ω' h)) hCQ
  have hharris := prodBernoulli_harris_of_isLowerSet q hA hB hAm hBm
  unfold law
  rw [hind]
  exact mul_le_mul' hharris le_rfl

end PercLib.Percolation.Bond

namespace PercLib.Models.Planar

/-! ### Crossings of the dual configuration in disjoint regions -/

/-- A dual crossing of a box of faces is a decreasing event. -/
theorem isLowerSet_preimage_dualConfig_crossing (i : Fin 2) (lo hi : LatticeSite 2) :
    IsLowerSet (dualConfig ⁻¹' crossing i lo hi) :=
  fun _ _ h hω => crossing_mono (dualConfig_anti h) hω

/-- **Dual crossings determined by a region.** Whether the dual configuration crosses the box of
faces `Icc lo hi` depends only on the pairs inside any region containing `Icc lo (hi + 1)`. -/
theorem dualConfig_mem_crossing_iff_of_inter_eq {i : Fin 2} {lo hi : LatticeSite 2}
    {T : Set (LatticeSite 2)} (hT : Icc lo (hi + 1) ⊆ T) {ω ω' : Config (LatticeSite 2)}
    (h : ω ∩ {e | ∀ v ∈ e, v ∈ T} = ω' ∩ {e | ∀ v ∈ e, v ∈ T}) :
    dualConfig ω ∈ crossing i lo hi ↔ dualConfig ω' ∈ crossing i lo hi := by
  refine preimage_cond_crossing_iff_of_inter_eq false i lo hi ?_
  ext e
  have he := Set.ext_iff.1 h e
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨(he.1 ⟨h₁, fun v hv => hT (h₂ v hv)⟩).1, h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨(he.2 ⟨h₁, fun v hv => hT (h₂ v hv)⟩).1, h₂⟩⟩

/-- **Two dual crossings and an open crossing in disjoint regions.** If the boxes of faces
`Icc lo₁ hi₁` and `Icc lo₂ hi₂`, enlarged by one at their upper corners, lie in a region `S`, and
the box `Icc lo₃ hi₃` lies in a region `T` disjoint from `S`, then the probability that the dual
configuration crosses the two boxes of faces and the configuration crosses the third box is at
least the product of the three probabilities. -/
theorem law_mul_law_mul_law_le_law_dualConfig_crossing_inter
    (q : Sym2 (LatticeSite 2) → unitInterval) {i₁ i₂ i₃ : Fin 2}
    {lo₁ hi₁ lo₂ hi₂ lo₃ hi₃ : LatticeSite 2} {S T : Set (LatticeSite 2)} (hST : Disjoint S T)
    (h₁ : Icc lo₁ (hi₁ + 1) ⊆ S) (h₂ : Icc lo₂ (hi₂ + 1) ⊆ S) (h₃ : Icc lo₃ hi₃ ⊆ T) :
    law q (dualConfig ⁻¹' crossing i₁ lo₁ hi₁) * law q (dualConfig ⁻¹' crossing i₂ lo₂ hi₂) *
        law q (crossing i₃ lo₃ hi₃) ≤
      law q (dualConfig ⁻¹' crossing i₁ lo₁ hi₁ ∩ dualConfig ⁻¹' crossing i₂ lo₂ hi₂ ∩
        crossing i₃ lo₃ hi₃) := by
  refine law_mul_law_mul_law_le_law_inter_inter q (P := {e | ∀ v ∈ e, v ∈ S})
    (Q := {e | ∀ v ∈ e, v ∈ T}) ?_ (isLowerSet_preimage_dualConfig_crossing _ _ _)
    (isLowerSet_preimage_dualConfig_crossing _ _ _)
    (measurable_dualConfig (measurableSet_crossing _ _ _))
    (measurable_dualConfig (measurableSet_crossing _ _ _)) (measurableSet_crossing _ _ _)
    (fun ω ω' h => dualConfig_mem_crossing_iff_of_inter_eq h₁ h)
    (fun ω ω' h => dualConfig_mem_crossing_iff_of_inter_eq h₂ h)
    (fun ω ω' h => mem_crossing_iff_of_inter_eq h₃ h)
  refine Set.disjoint_left.2 fun e he he' => ?_
  obtain ⟨v, hv⟩ : ∃ v, v ∈ e := ⟨e.out.1, Sym2.out_fst_mem e⟩
  exact Set.disjoint_left.1 hST (he v hv) (he' v hv)

/-! ### The explored cluster

As in `PercLib/Models/Planar/Arms/Separation.lean`, `ζ'` (or `W ζ`) is the dual configuration of
`ζ` restricted to the dual box `T = [lo₀ - 1, hi₀] × [lo₁, hi₁ - 1]`, with its left column wired,
and the explored cluster is `cluster ζ' ![lo 0 - 1, lo 1]`. -/

section Explored

variable {lo hi : LatticeSite 2} {ζ ζ' : Config (LatticeSite 2)}

/-- The event that the explored cluster equals a given finite set of faces is measurable. -/
theorem measurableSet_setOf_exploredCluster_eq
    {W : Config (LatticeSite 2) → Config (LatticeSite 2)}
    (hW : ∀ ζ, W ζ = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    (D₀ : Finset (LatticeSite 2)) :
    MeasurableSet {ζ | cluster (W ζ) ![lo 0 - 1, lo 1] = ↑D₀} := by
  obtain rfl : W = _ := funext hW
  by_cases ha : (![lo 0 - 1, lo 1] : LatticeSite 2) ∈ D₀
  · exact measurable_wired (measurableSet_cluster_eq_finset _ _ ha)
  · convert MeasurableSet.empty using 1
    ext ζ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    apply ha
    rw [← Finset.mem_coe, ← h]
    exact mem_cluster_self _ _

/-- **Determination of the explored cluster**, in the form of a restriction: whether the explored
cluster equals a finite set `D₀` of faces depends only on the configuration restricted to the
edges of `ℤ²` whose duals meet `D₀`. -/
theorem exploredCluster_eq_iff_of_inter_eq {W : Config (LatticeSite 2) → Config (LatticeSite 2)}
    (hW : ∀ ζ, W ζ = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    {D₀ : Finset (LatticeSite 2)} {ζ₁ ζ₂ : Config (LatticeSite 2)}
    (h : ζ₁ ∩ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} =
      ζ₂ ∩ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}) :
    cluster (W ζ₁) ![lo 0 - 1, lo 1] = ↑D₀ ↔ cluster (W ζ₂) ![lo 0 - 1, lo 1] = ↑D₀ := by
  by_cases hD₀ : (![lo 0 - 1, lo 1] : LatticeSite 2) ∈ D₀
  · refine exploredCluster_eq_iff_of_agree hD₀ (hW ζ₁) (hW ζ₂) fun e he hf => ?_
    have he' := Set.ext_iff.1 h e
    exact ⟨fun h₁ => (he'.1 ⟨h₁, he, hf⟩).1, fun h₂ => (he'.2 ⟨h₂, he, hf⟩).1⟩
  · have key : ∀ ζ, cluster (W ζ) ![lo 0 - 1, lo 1] ≠ ↑D₀ := fun ζ hζ =>
      hD₀ (by rw [← Finset.mem_coe, ← hζ]; exact mem_cluster_self _ _)
    exact iff_of_false (key ζ₁) (key ζ₂)

/-- **The explored cluster stays left of an open vertical crossing.** If `ζ` crosses the box
`[a, b] × [lo₁, hi₁]` from bottom to top, with `lo₀ < a`, every face of the explored cluster lies
left of the column `b`: a face of the cluster in a column `≥ b` would be joined to the wired
column by dual edges of the cluster, and the part of that walk between the columns `a - 1` and `b`
would be a dual left-right crossing of the dual box of `[a, b] × [lo₁, hi₁]`. -/
theorem forall_mem_exploredCluster_lt_of_mem_crossing_one (h1 : lo 1 < hi 1) (hle : lo 0 ≤ hi 0)
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    {a b : ℤ} (ha : lo 0 < a) (hab : a ≤ b) (hζ : ζ ∈ crossing 1 ![a, lo 1] ![b, hi 1]) :
    ∀ f ∈ cluster ζ' ![lo 0 - 1, lo 1], f 0 < b := by
  intro f hf
  by_contra hfb
  rw [not_lt] at hfb
  have hζ'L : ζ' ⊆ (zdGraph 2).edgeSet := fun s hs =>
    (forall_mem_Icc_of_mem_wired h1 hle hζ' hs).1
  have hDT := exploredCluster_subset h1 hle hζ'
  obtain ⟨p⟩ := hf
  have hadj : ∀ u v, (openGraph ζ').Adj u v → v 0 ≤ u 0 + 1 := fun u v huv =>
    apply_le_apply_add_one_of_adj (hζ'L ((openGraph_adj_iff ζ' u v).1 huv).1) 0
  -- the part of the walk between the columns `a - 1` and `b`
  obtain ⟨u, w, hu, hw, q, hq⟩ := SimpleGraph.Walk.exists_walk_mem_Icc
    (fun v : LatticeSite 2 => v 0) hadj p
    (show (![lo 0 - 1, lo 1] : LatticeSite 2) 0 ≤ a - 1 by
      simp only [Matrix.cons_val_zero]; omega) (by omega : a - 1 ≤ b) hfb
  have hqD : ∀ v ∈ q.support, v ∈ cluster ζ' ![lo 0 - 1, lo 1] := fun v hv =>
    ⟨p.takeUntil v (hq v hv).1⟩
  have hqe : ∀ e ∈ q.edges, e ∈ ζ' := fun e he => by
    have := q.edges_subset_edgeSet he
    rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  set qz : (zdGraph 2).Walk u w := q.transfer (zdGraph 2) fun e he => hζ'L (hqe e he) with hqz
  have hbox : ∀ v ∈ qz.support, v ∈ Icc (![a - 1, lo 1] : LatticeSite 2) ![b, hi 1 - 1] := by
    intro v hv
    rw [hqz, SimpleGraph.Walk.support_transfer] at hv
    have h₁ := (hq v hv).2
    have h₂ := mem_Icc_two_iff.1 (hDT (hqD v hv))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂
    rw [mem_Icc_two_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  -- it avoids the wired column, so its edges are dual-open
  have hdual : ∀ e ∈ qz.edges, e ∈ dualConfig ζ := by
    intro e he
    rw [hqz, SimpleGraph.Walk.edges_transfer] at he
    have heζ := hqe e he
    rw [hζ'] at heζ
    rcases heζ with ⟨he', -⟩ | ⟨y, -, -, rfl⟩
    · exact he'
    · have := (hq _ (q.fst_mem_support_of_mem_edges he)).2.1
      simp only [Matrix.cons_val_zero] at this
      omega
  have hcross : dualConfig ζ ∈ crossing 0 ![a - 1, lo 1] ![b, hi 1 - 1] :=
    ⟨u, hbox u (SimpleGraph.Walk.start_mem_support _), by simpa using hu, w,
      hbox w (SimpleGraph.Walk.end_mem_support _), by simpa using hw,
      mem_localConn_of_walk qz hbox hdual⟩
  have hle' : (![a, lo 1] : LatticeSite 2) ≤ ![b, hi 1] := by
    rw [Pi.le_def, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hno := (mem_crossing_one_iff_dualConfig_notMem_crossing_zero hle' ζ).1 hζ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hno
  exact hno hcross

/-- **A vertical dual crossing joined to the wired column.** Suppose the dual configuration of `ζ`
crosses the box of faces `[lo₀ - 1, X] × [y₀, y₁]` from left to right and the box of faces
`[x₀, x₁] × [lo₁, hi₁ - 1]` from bottom to top, both inside the dual box, with
`lo₀ - 1 ≤ x₀ ≤ x₁ ≤ X` and `y₀ < y₁`. Then the explored cluster contains a walk of faces from the
bottom row to the top row of the dual box in the columns `[x₀, x₁]`: the horizontal crossing
starts in the wired column and meets the vertical one. -/
theorem exists_walk_mem_exploredCluster_of_dualConfig_mem_crossing
    (hζ' : ζ' = dualConfig ζ ∩
        {s | ∀ v ∈ s, v ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]} ∪
      {s | ∃ y : ℤ, lo 1 ≤ y ∧ y + 1 ≤ hi 1 - 1 ∧
        s = s(![lo 0 - 1, y], (![lo 0 - 1, y + 1] : LatticeSite 2))})
    {x₀ x₁ y₀ y₁ X : ℤ} (hx : x₀ ≤ x₁) (hy : y₀ < y₁) (hx₀ : lo 0 - 1 ≤ x₀) (hx₁ : x₁ ≤ X)
    (hX : X ≤ hi 0) (hy₀ : lo 1 ≤ y₀) (hy₁ : y₁ ≤ hi 1 - 1)
    (hV : dualConfig ζ ∈ crossing 0 ![lo 0 - 1, y₀] ![X, y₁])
    (hΔ : dualConfig ζ ∈ crossing 1 ![x₀, lo 1] ![x₁, hi 1 - 1]) :
    ∃ (a b : LatticeSite 2) (F : (zdGraph 2).Walk a b), a 1 = lo 1 ∧ b 1 = hi 1 - 1 ∧
      ∀ f ∈ F.support, f ∈ cluster ζ' ![lo 0 - 1, lo 1] ∧ x₀ ≤ f 0 ∧ f 0 ≤ x₁ := by
  obtain ⟨a, ha, ha0, b, hb, hb0, hab⟩ := hV
  obtain ⟨p, hp, hpω⟩ := exists_walk_of_mem_localConn hab
  obtain ⟨c, hc, hc1, d, hd, hd1, hcd⟩ := hΔ
  obtain ⟨F, hF, hFω⟩ := exists_walk_of_mem_localConn hcd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 hb0 hc1 hd1
  -- both walks are walks of the wired configuration
  have hopen : ∀ {u v : LatticeSite 2} (P : (zdGraph 2).Walk u v),
      (∀ x ∈ P.support, x ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1]) →
      (∀ e ∈ P.edges, e ∈ dualConfig ζ) → ∀ e ∈ P.edges, e ∈ ζ' := by
    intro u v P hP hPω e he
    rw [hζ']
    exact Or.inl ⟨hPω e he, fun x hx => hP x (mem_support_of_mem_edge P he hx)⟩
  have hpT : ∀ x ∈ p.support,
      x ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1] := by
    intro x hx
    have := mem_Icc_two_iff.1 (hp x hx)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [mem_Icc_two_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hFT : ∀ x ∈ F.support,
      x ∈ Icc (![lo 0 - 1, lo 1] : LatticeSite 2) ![hi 0, hi 1 - 1] := by
    intro x hx
    have := mem_Icc_two_iff.1 (hF x hx)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [mem_Icc_two_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hpζ := hopen p hpT hpω
  have hFζ := hopen F hFT hFω
  -- the start of the horizontal walk is in the explored cluster
  have haD : a ∈ cluster ζ' ![lo 0 - 1, lo 1] := by
    have haR := mem_Icc_two_iff.1 (hp a (SimpleGraph.Walk.start_mem_support _))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at haR
    have := mem_exploredCluster_of_leftColumn hζ' (a 1) (by omega) (by omega)
    rwa [← eq_vec_two_iff.2 ⟨ha0, rfl⟩] at this
  -- the two walks meet
  obtain ⟨g, hgp, hgF⟩ := exists_mem_support_of_mem_Icc_of_mem_Icc p F hx hy
    (fun v hv => by
      have := mem_Icc_two_iff.1 (hp v hv)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      omega)
    (by omega) (by omega)
    (fun v hv => by
      have := mem_Icc_two_iff.1 (hF v hv)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      omega)
    (by omega) (by omega)
  have hgD : g ∈ cluster ζ' ![lo 0 - 1, lo 1] := by
    have hag : ζ' ∈ conn a g := mem_conn_of_walk_edges (p.takeUntil g hgp)
      fun e he => hpζ e (p.edges_takeUntil_subset_edges hgp he)
    exact SimpleGraph.Reachable.trans haD hag
  refine ⟨c, d, F, hc1, hd1, fun f hf => ⟨?_, ?_, ?_⟩⟩
  · have hcg : ζ' ∈ conn c g := mem_conn_of_walk_edges (F.takeUntil g hgF)
      fun e he => hFζ e (F.edges_takeUntil_subset_edges hgF he)
    have hcf : ζ' ∈ conn c f := mem_conn_of_walk_edges (F.takeUntil f hf)
      fun e he => hFζ e (F.edges_takeUntil_subset_edges hf he)
    exact SimpleGraph.Reachable.trans hgD (SimpleGraph.Reachable.trans
      (SimpleGraph.Reachable.symm hcg) hcf)
  · have := mem_Icc_two_iff.1 (hF f hf)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    omega
  · have := mem_Icc_two_iff.1 (hF f hf)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    omega

end Explored

/-! ### Crossings with a fixed set of pairs removed or added -/

section Fixed

variable {ω ω' : Config (LatticeSite 2)}

/-- For a fixed set `E` of pairs, the event that the dual configuration of `ω \ E` crosses a box
of faces is measurable. -/
theorem measurableSet_setOf_dualConfig_sdiff_mem_crossing (E : Set (Sym2 (LatticeSite 2)))
    (i : Fin 2) (lo hi : LatticeSite 2) :
    MeasurableSet {ω : Config (LatticeSite 2) | dualConfig (ω \ E) ∈ crossing i lo hi} := by
  have hm : Measurable fun ω : Config (LatticeSite 2) => ω \ E :=
    Measurable.of_mem fun s => by
      simp only [mem_sdiff]
      exact (measurable_set_mem s).and measurable_const
  exact (measurable_dualConfig.comp hm) (measurableSet_crossing i lo hi)

/-- For a fixed set `E` of pairs, the event that `ω ∪ E` crosses a box is measurable. -/
theorem measurableSet_setOf_union_mem_crossing (E : Set (Sym2 (LatticeSite 2))) (i : Fin 2)
    (lo hi : LatticeSite 2) :
    MeasurableSet {ω : Config (LatticeSite 2) | ω ∪ E ∈ crossing i lo hi} :=
  (measurable_union_const E) (measurableSet_crossing i lo hi)

/-- The dual crossings of `ω \ E` are determined by the pairs outside `E`. -/
theorem dualConfig_sdiff_mem_crossing_iff_of_inter_compl_eq {E : Set (Sym2 (LatticeSite 2))}
    {i : Fin 2} {lo hi : LatticeSite 2} (h : ω ∩ Eᶜ = ω' ∩ Eᶜ) :
    dualConfig (ω \ E) ∈ crossing i lo hi ↔ dualConfig (ω' \ E) ∈ crossing i lo hi := by
  rw [sdiff_eq, sdiff_eq, h]

/-- The crossings of `ω ∪ E` are determined by the pairs outside `E`. -/
theorem union_mem_crossing_iff_of_inter_compl_eq {E : Set (Sym2 (LatticeSite 2))} {i : Fin 2}
    {lo hi : LatticeSite 2} (h : ω ∩ Eᶜ = ω' ∩ Eᶜ) :
    ω ∪ E ∈ crossing i lo hi ↔ ω' ∪ E ∈ crossing i lo hi := by
  have := union_compl_eq_of_inter_eq h
  rw [compl_compl] at this
  rw [this]

end Fixed

/-! ### Crossing probabilities of the boxes of the construction -/

namespace CrossingBounds

variable {q : Sym2 (LatticeSite 2) → unitInterval} {c : ℕ → ℝ≥0∞}

/-- **The crossings of the unexplored region.** Under crossing bounds at every scale, for
`m ≥ 6`, the dual configuration crosses the boxes of faces `[-8m - 1, 8m] × [-2m, -m - 1]` and
`[-8m - 1, 8m] × [-4m, -3m - 1]` from left to right and the configuration crosses the box
`[-8m, 8m] × [m, 2m]` from left to right with probability at least `c 20 ^ 3`. -/
theorem pow_le_law_dualConfig_crossing_zero_inter_dualConfig_crossing_zero_inter_crossing_zero
    (h : CrossingBounds q ⊤ c) {m : ℕ} (hm : 6 ≤ m) :
    c 20 ^ 3 ≤ law q (dualConfig ⁻¹' crossing 0 ![-(8 * m : ℤ) - 1, -(2 * m)]
        ![8 * m, -(m : ℤ) - 1] ∩
      dualConfig ⁻¹' crossing 0 ![-(8 * m : ℤ) - 1, -(4 * m)] ![8 * m, -(3 * m : ℤ) - 1] ∩
      crossing 0 ![-(8 * m : ℤ), m] ![8 * m, 2 * m]) := by
  have hm1 : 1 ≤ m - 1 := by omega
  have hL : ((m - 1 : ℕ) : ℕ∞) ≤ ⊤ := le_top
  have h₁ := h.le_law_dualConfig_crossing_zero_of_le 20 hm1 hL
    (lo := ![-(8 * m : ℤ) - 1, -(2 * m)]) (hi := ![8 * m, -(m : ℤ) - 1])
    (by simp only [Matrix.cons_val_zero]; omega)
    (by simp only [Matrix.cons_val_zero, Nat.cast_ofNat]; omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
  have h₂ := h.le_law_dualConfig_crossing_zero_of_le 20 hm1 hL
    (lo := ![-(8 * m : ℤ) - 1, -(4 * m)]) (hi := ![8 * m, -(3 * m : ℤ) - 1])
    (by simp only [Matrix.cons_val_zero]; omega)
    (by simp only [Matrix.cons_val_zero, Nat.cast_ofNat]; omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
  have h₃ := h.le_law_crossing_zero_of_le 20 hm1 hL
    (lo := ![-(8 * m : ℤ), m]) (hi := ![8 * m, 2 * m])
    (by simp only [Matrix.cons_val_zero]; omega)
    (by simp only [Matrix.cons_val_zero, Nat.cast_ofNat]; omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
  refine le_trans ?_ (law_mul_law_mul_law_le_law_dualConfig_crossing_inter q
    (S := {v | v 1 ≤ -(m : ℤ)}) (T := {v | (m : ℤ) ≤ v 1}) ?_ ?_ ?_ ?_)
  · calc c 20 ^ 3 = c 20 * c 20 * c 20 := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' h₁ h₂) h₃
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp only [mem_ofPred_eq] at hv hv'
    omega
  · intro v hv
    rw [mem_Icc_two_iff] at hv
    simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    change v 1 ≤ -(m : ℤ)
    omega
  · intro v hv
    rw [mem_Icc_two_iff] at hv
    simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    change v 1 ≤ -(m : ℤ)
    omega
  · intro v hv
    rw [mem_Icc_two_iff] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    change (m : ℤ) ≤ v 1
    omega

/-- **The good event of the explored side.** Under crossing bounds at every scale, for `m ≥ 6`,
the dual configuration crosses the box of faces `[-3m, -2m - 1] × [-8m, 8m - 1]` from bottom to
top and the box of faces `[-8m - 1, -2m - 1] × [-m, m - 1]` from left to right, and the
configuration crosses the box `[0, m] × [-8m, 8m]` from bottom to top, with probability at least
`c 20 ^ 3`. -/
theorem pow_le_law_dualConfig_crossing_one_inter_dualConfig_crossing_zero_inter_crossing_one
    (h : CrossingBounds q ⊤ c) {m : ℕ} (hm : 6 ≤ m) :
    c 20 ^ 3 ≤ law q (dualConfig ⁻¹' crossing 1 ![-(3 * m : ℤ), -(8 * m)]
        ![-(2 * m : ℤ) - 1, 8 * m - 1] ∩
      dualConfig ⁻¹' crossing 0 ![-(8 * m : ℤ) - 1, -m] ![-(2 * m : ℤ) - 1, m - 1] ∩
      crossing 1 ![0, -(8 * m : ℤ)] ![m, 8 * m]) := by
  have hm1 : 1 ≤ m - 1 := by omega
  have hL : ((m - 1 : ℕ) : ℕ∞) ≤ ⊤ := le_top
  have h₁ := h.le_law_dualConfig_crossing_one_of_le 20 hm1 hL
    (lo := ![-(3 * m : ℤ), -(8 * m)]) (hi := ![-(2 * m : ℤ) - 1, 8 * m - 1])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]; omega)
    (by simp only [Matrix.cons_val_zero]; omega)
  have h₂ := h.le_law_dualConfig_crossing_zero_of_le 20 hm1 hL
    (lo := ![-(8 * m : ℤ) - 1, -m]) (hi := ![-(2 * m : ℤ) - 1, m - 1])
    (by simp only [Matrix.cons_val_zero]; omega)
    (by simp only [Matrix.cons_val_zero, Nat.cast_ofNat]; omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
  have h₃ := h.le_law_crossing_one_of_le 20 hm1 hL
    (lo := ![0, -(8 * m : ℤ)]) (hi := ![m, 8 * m])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]; omega)
    (by simp only [Matrix.cons_val_zero]; omega)
  refine le_trans ?_ (law_mul_law_mul_law_le_law_dualConfig_crossing_inter q
    (S := {v | v 0 ≤ -(2 * m : ℤ)}) (T := {v | 0 ≤ v 0}) ?_ ?_ ?_ ?_)
  · calc c 20 ^ 3 = c 20 * c 20 * c 20 := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' h₁ h₂) h₃
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp only [mem_ofPred_eq] at hv hv'
    omega
  · intro v hv
    rw [mem_Icc_two_iff] at hv
    simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    change v 0 ≤ -(2 * m : ℤ)
    omega
  · intro v hv
    rw [mem_Icc_two_iff] at hv
    simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    change v 0 ≤ -(2 * m : ℤ)
    omega
  · intro v hv
    rw [mem_Icc_two_iff] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    change 0 ≤ v 0
    omega

/-- **The five-arm lower bound at one scale.** Under crossing bounds at every scale, for `m ≥ 6`,
some point of `[-3m, m] × [-4m, 2m + 1]` has five arms of colours `(open, dual, open, open, dual)`
to distance `4m` with probability at least `c 20 ^ 3 * c 20 ^ 3`: on an admissible explored
cluster with the three unexplored crossings, `exists_mem_multiArmEvent_five_of_explored` gives
such a point. -/
theorem pow_mul_pow_le_law_iUnion_multiArmEvent_five (h : CrossingBounds q ⊤ c) {m : ℕ}
    (hm : 6 ≤ m) :
    c 20 ^ 3 * c 20 ^ 3 ≤ law q (⋃ x ∈ Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2)
      ![m, 2 * m + 1], multiArmEvent ![true, false, true, true, false] x 0 (4 * m)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Config (LatticeSite 2) → Config (LatticeSite 2), ∀ ζ, W ζ =
      dualConfig ζ ∩ {s | ∀ v ∈ s, v ∈ Icc (![-(8 * m : ℤ) - 1, -(8 * m)] : LatticeSite 2)
        ![8 * m, 8 * m - 1]} ∪
      {s | ∃ y : ℤ, -(8 * m : ℤ) ≤ y ∧ y + 1 ≤ 8 * m - 1 ∧
        s = s(![-(8 * m : ℤ) - 1, y], (![-(8 * m : ℤ) - 1, y + 1] : LatticeSite 2))} :=
    ⟨_, fun _ => rfl⟩
  -- the explored-cluster events, the unexplored events and admissibility
  obtain ⟨Av, hAv⟩ : ∃ Av : Finset (LatticeSite 2) → Set (Config (LatticeSite 2)), ∀ D₀,
      Av D₀ = {ω | cluster (W ω) ![-(8 * m : ℤ) - 1, -(8 * m)] = ↑D₀} := ⟨_, fun _ => rfl⟩
  obtain ⟨Bv, hBv⟩ : ∃ Bv : Finset (LatticeSite 2) → Set (Config (LatticeSite 2)), ∀ D₀,
      Bv D₀ = {ω | dualConfig (ω \ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}) ∈
          crossing 0 ![-(8 * m : ℤ) - 1, -(2 * m)] ![8 * m, -(m : ℤ) - 1]} ∩
        {ω | dualConfig (ω \ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}) ∈
          crossing 0 ![-(8 * m : ℤ) - 1, -(4 * m)] ![8 * m, -(3 * m : ℤ) - 1]} ∩
        {ω | ω ∪ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} ∈
          crossing 0 ![-(8 * m : ℤ), m] ![8 * m, 2 * m]} := ⟨_, fun _ => rfl⟩
  obtain ⟨Adm, hAdm⟩ : ∃ Adm : Finset (LatticeSite 2) → Prop, ∀ D₀, Adm D₀ ↔
      (∀ f ∈ D₀, f 0 ≤ (m : ℤ) - 1) ∧
      ∃ (a b : LatticeSite 2) (F : (zdGraph 2).Walk a b), a 1 = -(8 * m : ℤ) ∧
        b 1 = 8 * m - 1 ∧
        ∀ f ∈ F.support, f ∈ D₀ ∧ -(3 * m : ℤ) ≤ f 0 ∧ f 0 ≤ -(2 * m : ℤ) - 1 :=
    ⟨_, fun _ => Iff.rfl⟩
  have h1 : (![-(8 * m : ℤ), -(8 * m)] : LatticeSite 2) 1 <
      (![(8 * m : ℤ), 8 * m] : LatticeSite 2) 1 :=
    show -(8 * m : ℤ) < 8 * m by omega
  have hle : (![-(8 * m : ℤ), -(8 * m)] : LatticeSite 2) 0 ≤
      (![(8 * m : ℤ), 8 * m] : LatticeSite 2) 0 :=
    show -(8 * m : ℤ) ≤ 8 * m by omega
  have hAm : ∀ D₀, MeasurableSet (Av D₀) := fun D₀ => by
    rw [hAv]
    exact measurableSet_setOf_exploredCluster_eq (lo := ![-(8 * m : ℤ), -(8 * m)])
      (hi := ![(8 * m : ℤ), 8 * m]) hW D₀
  have hBm : ∀ D₀, MeasurableSet (Bv D₀) := fun D₀ => by
    rw [hBv]
    exact ((measurableSet_setOf_dualConfig_sdiff_mem_crossing _ _ _ _).inter
      (measurableSet_setOf_dualConfig_sdiff_mem_crossing _ _ _ _)).inter
      (measurableSet_setOf_union_mem_crossing _ _ _ _)
  have hAdet : ∀ D₀ (ω ω' : Config (LatticeSite 2)),
      ω ∩ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} =
        ω' ∩ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀} →
      (ω ∈ Av D₀ ↔ ω' ∈ Av D₀) := fun D₀ ω ω' hωω' => by
    rw [hAv]
    exact exploredCluster_eq_iff_of_inter_eq (lo := ![-(8 * m : ℤ), -(8 * m)])
      (hi := ![(8 * m : ℤ), 8 * m]) hW hωω'
  have hBdet : ∀ D₀ (ω ω' : Config (LatticeSite 2)),
      ω ∩ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}ᶜ =
        ω' ∩ {e | e ∈ (zdGraph 2).edgeSet ∧ ∃ f ∈ dualEdge e, f ∈ D₀}ᶜ →
      (ω ∈ Bv D₀ ↔ ω' ∈ Bv D₀) := fun D₀ ω ω' hωω' => by
    rw [hBv]
    exact and_congr (and_congr (dualConfig_sdiff_mem_crossing_iff_of_inter_compl_eq hωω')
      (dualConfig_sdiff_mem_crossing_iff_of_inter_compl_eq hωω'))
      (union_mem_crossing_iff_of_inter_compl_eq hωω')
  -- the unexplored events contain the crossings of the configuration itself
  have hUB : ∀ D₀, dualConfig ⁻¹' crossing 0 ![-(8 * m : ℤ) - 1, -(2 * m)]
        ![8 * m, -(m : ℤ) - 1] ∩
      dualConfig ⁻¹' crossing 0 ![-(8 * m : ℤ) - 1, -(4 * m)] ![8 * m, -(3 * m : ℤ) - 1] ∩
      crossing 0 ![-(8 * m : ℤ), m] ![8 * m, 2 * m] ⊆ Bv D₀ := by
    rintro D₀ ω ⟨⟨h₁, h₂⟩, h₃⟩
    rw [hBv]
    exact ⟨⟨crossing_mono (dualConfig_anti sdiff_subset) h₁,
      crossing_mono (dualConfig_anti sdiff_subset) h₂⟩, crossing_mono subset_union_left h₃⟩
  -- given the explored cluster, the unexplored events have probability at least `c 20 ^ 3`
  have hβ : ∀ D₀, c 20 ^ 3 * law q (Av D₀) ≤ law q (Av D₀ ∩ Bv D₀) := by
    intro D₀
    have hind : law q (Av D₀ ∩ Bv D₀) = law q (Av D₀) * law q (Bv D₀) :=
      prodBernoulli_inter_of_determined q disjoint_compl_right (hAm D₀) (hBm D₀) (hAdet D₀)
        (hBdet D₀)
    rw [hind, mul_comm]
    exact mul_le_mul' le_rfl
      ((h.pow_le_law_dualConfig_crossing_zero_inter_dualConfig_crossing_zero_inter_crossing_zero
        hm).trans (measure_mono (hUB D₀)))
  have hdisj : Pairwise (Function.onFun Disjoint fun i : {D₀ // Adm D₀} => Av i.1) := by
    intro i j hij
    simp only [Function.onFun, hAv]
    refine Set.disjoint_left.2 fun ω hωi hωj => hij (Subtype.ext ?_)
    simp only [mem_ofPred_eq] at hωi hωj
    exact Finset.coe_inj.1 (hωi.symm.trans hωj)
  -- the good event of the explored side gives an admissible explored cluster
  have hG : dualConfig ⁻¹' crossing 1 ![-(3 * m : ℤ), -(8 * m)]
        ![-(2 * m : ℤ) - 1, 8 * m - 1] ∩
      dualConfig ⁻¹' crossing 0 ![-(8 * m : ℤ) - 1, -m] ![-(2 * m : ℤ) - 1, m - 1] ∩
      crossing 1 ![0, -(8 * m : ℤ)] ![m, 8 * m] ⊆ ⋃ i : {D₀ // Adm D₀}, Av i.1 := by
    rintro ω ⟨⟨hΔ, hV⟩, hO⟩
    have hfin : (cluster (W ω) ![-(8 * m : ℤ) - 1, -(8 * m)]).Finite :=
      (Set.finite_Icc _ _).subset (exploredCluster_subset h1 hle (hW ω))
    have hlt := forall_mem_exploredCluster_lt_of_mem_crossing_one h1 hle (hW ω) (a := 0)
      (b := m) (show -(8 * m : ℤ) < 0 by omega) (by omega) hO
    obtain ⟨a, b, F, ha, hb, hF⟩ := exists_walk_mem_exploredCluster_of_dualConfig_mem_crossing
      (lo := ![-(8 * m : ℤ), -(8 * m)]) (hi := ![(8 * m : ℤ), 8 * m]) (hW ω)
      (x₀ := -(3 * m : ℤ)) (x₁ := -(2 * m : ℤ) - 1) (y₀ := -(m : ℤ)) (y₁ := m - 1)
      (X := -(2 * m : ℤ) - 1) (by omega) (by omega)
      (show -(8 * m : ℤ) - 1 ≤ -(3 * m) by omega) le_rfl
      (show -(2 * m : ℤ) - 1 ≤ 8 * m by omega) (show -(8 * m : ℤ) ≤ -m by omega)
      (show (m : ℤ) - 1 ≤ 8 * m - 1 by omega) hV hΔ
    refine mem_iUnion.2 ⟨⟨hfin.toFinset, (hAdm _).2 ⟨fun f hf => ?_, a, b, F, ha, hb,
      fun f hf => ⟨hfin.mem_toFinset.2 (hF f hf).1, (hF f hf).2⟩⟩⟩, ?_⟩
    · have := hlt f (hfin.mem_toFinset.1 hf)
      omega
    · rw [hAv]
      exact hfin.coe_toFinset.symm
  -- on an admissible explored cluster, the unexplored crossings give five arms
  have hsub : ⋃ i : {D₀ // Adm D₀}, Av i.1 ∩ Bv i.1 ⊆
      ⋃ x ∈ Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2) ![m, 2 * m + 1],
        multiArmEvent ![true, false, true, true, false] x 0 (4 * m) := by
    intro ω hω
    obtain ⟨⟨D₀, hD₀⟩, hωA, hωB⟩ := mem_iUnion.1 hω
    rw [hAv] at hωA
    rw [hBv] at hωB
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hωB
    obtain ⟨hD₁, hD₂⟩ := (hAdm D₀).1 hD₀
    obtain ⟨x, hx, hxω⟩ := exists_mem_multiArmEvent_five_of_explored hm (hW ω) hωA hD₁ hD₂
      h₁ h₂ h₃
    exact mem_iUnion₂.2 ⟨x, hx, hxω⟩
  have hmain := mul_measure_iUnion_le_measure_iUnion_inter (law q)
    (A := fun i : {D₀ // Adm D₀} => Av i.1) (B := fun i => Bv i.1) (fun i => hAm i.1)
    (fun i => hBm i.1) hdisj fun i => hβ i.1
  calc c 20 ^ 3 * c 20 ^ 3 ≤ c 20 ^ 3 * law q (⋃ i : {D₀ // Adm D₀}, Av i.1) :=
        mul_le_mul' le_rfl
          ((h.pow_le_law_dualConfig_crossing_one_inter_dualConfig_crossing_zero_inter_crossing_one
            hm).trans (measure_mono hG))
    _ ≤ law q (⋃ i : {D₀ // Adm D₀}, Av i.1 ∩ Bv i.1) := hmain
    _ ≤ _ := measure_mono hsub

end CrossingBounds

/-! ### The five-arm exponent at one half -/

/-- **Five-arm points in a box of size `m`.** At `1/2`, the probability that some point of
`[-3m, m] × [-4m, 2m + 1]` has five arms of colours `(open, dual, open, open, dual)` to distance
`4m` is bounded below uniformly in `m ≥ 6`. -/
theorem exists_pos_le_law_iUnion_multiArmEvent_five :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ m : ℕ, 6 ≤ m →
        c₀ ≤ law q (⋃ x ∈ Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2) ![m, 2 * m + 1],
          multiArmEvent ![true, false, true, true, false] x 0 (4 * m)) := by
  obtain ⟨c, hc⟩ := exists_crossingBounds_half
  have hpos : 0 < c 20 ^ 3 := ENNReal.pow_pos
    ((hc (fun _ => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) fun _ _ => rfl).pos 20) 3
  exact ⟨c 20 ^ 3 * c 20 ^ 3, ENNReal.mul_pos hpos.ne' hpos.ne', fun q hq m hm =>
    (hc q hq).pow_mul_pow_le_law_iUnion_multiArmEvent_five hm⟩

/-- **The five-arm exponent at one half, lower bound** (Kesten–Sidoravicius–Zhang; Nolin,
Theorem 24). There is `c > 0` such that, for every profile equal to `1/2` on the edges of `ℤ²` and
every `R ≥ 1`, the probability `π₅(R)` that the origin has five disjoint arms of colours
`(open, dual, open, open, dual)` in counterclockwise order to distance `R` satisfies
`c ≤ R² π₅(R)`. -/
theorem exists_pos_le_mul_sq_law_multiArmEvent_five :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ R : ℕ, 1 ≤ R →
        c ≤ (R : ℝ≥0∞) ^ 2 * law q (multiArmEvent ![true, false, true, true, false] 0 0 R) := by
  obtain ⟨c₀, hc₀, hc⟩ := exists_pos_le_law_iUnion_multiArmEvent_five
  refine ⟨c₀ / 1040, ENNReal.div_pos hc₀.ne' (by norm_num), fun q hq R hR => ?_⟩
  set m := R / 4 + 6 with hm
  have hm6 : 6 ≤ m := by omega
  have hRm : R ≤ 4 * m := by omega
  have hcard : (Finset.Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2) ![m, 2 * m + 1]).card =
      (4 * m + 1) * (6 * m + 2) := by
    rw [Pi.card_Icc, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.card_Icc]
    rw [show ((m : ℤ) + 1 - -(3 * m : ℤ)).toNat = 4 * m + 1 by omega,
      show (2 * (m : ℤ) + 1 + 1 - -(4 * m : ℤ)).toNat = 6 * m + 2 by omega]
  -- union bound, translation invariance and monotonicity in the radius
  have hU : law q (⋃ x ∈ Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2) ![m, 2 * m + 1],
      multiArmEvent ![true, false, true, true, false] x 0 (4 * m)) ≤
      (((4 * m + 1) * (6 * m + 2) : ℕ) : ℝ≥0∞) *
        law q (multiArmEvent ![true, false, true, true, false] 0 0 R) := by
    rw [← Finset.coe_Icc]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ x ∈ Finset.Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2) ![m, 2 * m + 1],
          law q (multiArmEvent ![true, false, true, true, false] x 0 (4 * m))
        ≤ ∑ _x ∈ Finset.Icc (![-(3 * m : ℤ), -(4 * m)] : LatticeSite 2) ![m, 2 * m + 1],
          law q (multiArmEvent ![true, false, true, true, false] 0 0 R) :=
          Finset.sum_le_sum fun x _ => by
            rw [law_multiArmEvent_eq_law_multiArmEvent_zero hq]
            exact measure_mono (multiArmEvent_subset_of_le le_rfl hRm (by omega))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hN : (4 * m + 1) * (6 * m + 2) ≤ 1040 * R ^ 2 := by
    calc (4 * m + 1) * (6 * m + 2) ≤ 26 * R * (40 * R) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 1040 * R ^ 2 := by ring
  have hN' : (((4 * m + 1) * (6 * m + 2) : ℕ) : ℝ≥0∞) ≤ 1040 * (R : ℝ≥0∞) ^ 2 := by
    exact_mod_cast hN
  refine ENNReal.div_le_of_le_mul ?_
  calc c₀ ≤ _ := hc q hq m hm6
    _ ≤ _ := hU
    _ ≤ 1040 * (R : ℝ≥0∞) ^ 2 *
        law q (multiArmEvent ![true, false, true, true, false] 0 0 R) := mul_le_mul' hN' le_rfl
    _ = (R : ℝ≥0∞) ^ 2 * law q (multiArmEvent ![true, false, true, true, false] 0 0 R) *
        1040 := by ring

/-- **The five-arm exponent at one half, lower bound, real form**: `c / R² ≤ π₅(R)` for `R ≥ 1`,
at every point `z`, for every profile equal to `1/2` on the edges of `ℤ²`. -/
theorem exists_pos_div_sq_le_law_multiArmEvent_five :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), 1 ≤ R →
        c / (R : ℝ) ^ 2 ≤ (law q).real (multiArmEvent ![true, false, true, true, false] z 0 R) := by
  obtain ⟨c, hc, h⟩ := exists_pos_le_mul_sq_law_multiArmEvent_five
  have hc1 : min c 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min c 1).toReal, ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1,
    fun q hq z R hR => ?_⟩
  have hR0 : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top
    (ENNReal.natCast_ne_top R)) (measure_ne_top _ _)) ((min_le_left c 1).trans (h q hq R hR))
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h₁
  rw [measureReal_def, law_multiArmEvent_eq_law_multiArmEvent_zero hq, div_le_iff₀ hR0]
  linarith

/-- **The five-arm exponent at one half** (Kesten–Sidoravicius–Zhang; Nolin, Theorem 24; Werner,
*Lectures on two-dimensional critical percolation*, first exercise sheet). At `1/2`, the
probability that a point has five disjoint arms of colours `(open, dual, open, open, dual)` in
counterclockwise order to distance `R` is of order `1 / R²`. -/
theorem exists_multiArmEvent_five_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), 1 ≤ R →
        c / (R : ℝ) ^ 2 ≤ (law q).real (multiArmEvent ![true, false, true, true, false] z 0 R) ∧
          (law q).real (multiArmEvent ![true, false, true, true, false] z 0 R) ≤
            C / (R : ℝ) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_div_sq_le_law_multiArmEvent_five
  obtain ⟨C, hC, hup⟩ := exists_law_multiArmEvent_five_le_div_sq
  exact ⟨c, C, hc, hC, fun q hq z R hR => ⟨hlow q hq z R hR, hup q hq z R hR⟩⟩

/-- **Four alternating arms at one half, lower bound**: `c / R² ≤ π₄(R)` for `R ≥ 1`, at every
point `z`, for every profile equal to `1/2` on the edges of `ℤ²`, where `π₄(R)` is the
probability of four disjoint arms of colours `(open, dual, open, dual)` in counterclockwise order
to distance `R`: five arms of colours `(open, dual, open, open, dual)` contain them. -/
theorem exists_pos_div_sq_le_law_multiArmEvent_four :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), 1 ≤ R →
        c / (R : ℝ) ^ 2 ≤ (law q).real (multiArmEvent ![true, false, true, false] z 0 R) := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_div_sq_le_law_multiArmEvent_five
  exact ⟨c, hc, fun q hq z R hR => (hlow q hq z R hR).trans
    (measureReal_mono (multiArmEvent_five_subset_multiArmEvent_four z 0 R) (measure_ne_top _ _))⟩

end PercLib.Models.Planar
