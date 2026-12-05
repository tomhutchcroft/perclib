/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ConnectionKernel
public import PercLib.Percolation.Bond.CrossEdge
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Squared masses under bipartite attachment

Adding a vertex coalesces its hit components. The squared-mass increment contains the
square of the arriving mass and the ordered contributions from distinct hit components.

## Main results

* `sum_sq_after_attachment` gives the exact finite increment.
* `integral_attachment_increment_le` bounds the mean increment from the one- and
  two-component hit probabilities.
* `setIntegral_attachment_increment_le_of_fresh` computes the corresponding bound on
  a fixed exploration history.
* `measureReal_crossing_le_sum_stopped_bounds` includes the crossing increment.
* `tsum_sq_fibre_mass_eq_tsum_connected_pairs` and `reachable_iSup_nat_iff` apply to
  infinite component sums and finite exhaustions.
* `law_bipartite_squared_mass_tail_fin` gives the tail bound for the finite bipartite law.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace PercLib.Percolation.Bond

/-- Replacing the hit components by the component containing the arriving vertex changes the
sum of squared masses by the isolated contribution, the cross term involving the new vertex,
and the ordered cross terms between distinct hit components. -/
theorem sum_sq_after_attachment {C : Type*} [DecidableEq C] (components hit : Finset C)
    (hsub : hit ⊆ components) (w : C → ℝ) (v : ℝ) :
    (v + ∑ i ∈ hit, w i) ^ 2 + (∑ i ∈ components \ hit, w i ^ 2) =
      (∑ i ∈ components, w i ^ 2) + v ^ 2 + 2 * v * (∑ i ∈ hit, w i) +
        ∑ ij ∈ hit.offDiag, w ij.1 * w ij.2 := by
  have hsplit := Finset.sum_sdiff hsub (f := fun i => w i ^ 2)
  have hsq : (∑ i ∈ hit, w i) ^ 2 =
      (∑ i ∈ hit, w i ^ 2) + ∑ ij ∈ hit.offDiag, w ij.1 * w ij.2 := by
    have hf : hit.offDiag = (hit ×ˢ hit).filter (fun ij => ij.1 ≠ ij.2) := by
      ext ⟨i, j⟩
      simp [Finset.mem_offDiag, and_assoc]
    have hdiag : (∑ ij ∈ (hit ×ˢ hit).filter (fun ij => ij.1 = ij.2), w ij.1 * w ij.2) =
        ∑ i ∈ hit, w i ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      simp [pow_two]
    rw [pow_two, Finset.sum_mul_sum, hf, ← hdiag, add_comm]
    simpa only [not_not, Finset.sum_product] using (Finset.sum_filter_add_sum_filter_not
      (hit ×ˢ hit) (fun ij : C × C => ij.1 ≠ ij.2) (fun ij => w ij.1 * w ij.2)).symm
  rw [add_sq, hsq, ← hsplit]
  ring

open Classical in
/-- The expected squared-mass increment is bounded by `v²(1+tQ)²` when the hit
probabilities are bounded by `tvwᵢ` and distinct joint hits by the product of these bounds. -/
theorem integral_attachment_increment_le {Ω C : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset C)
    (w : C → ℝ) {v t : ℝ} (hv : 0 ≤ v) (hw : ∀ i ∈ s, 0 ≤ w i)
    (E : C → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (h₁ : ∀ i ∈ s, μ.real (E i) ≤ μ.real univ * (t * v * w i))
    (h₂ : ∀ ij ∈ s.offDiag, μ.real (E ij.1 ∩ E ij.2) ≤
      μ.real univ * ((t * v * w ij.1) * (t * v * w ij.2))) :
    (∫ ω, v ^ 2 + (∑ i ∈ s, (E i).indicator (fun _ => 2 * v * w i) ω) +
      ∑ ij ∈ s.offDiag, (E ij.1 ∩ E ij.2).indicator (fun _ => w ij.1 * w ij.2) ω ∂μ) ≤
      μ.real univ * (v ^ 2 * (1 + t * ∑ i ∈ s, w i ^ 2) ^ 2) := by
  have hi (i : C) : Integrable ((E i).indicator (fun _ => 2 * v * w i)) μ :=
    (integrable_const _).indicator (hE i)
  have hj (ij : C × C) :
      Integrable ((E ij.1 ∩ E ij.2).indicator (fun _ => w ij.1 * w ij.2)) μ :=
    (integrable_const _).indicator ((hE ij.1).inter (hE ij.2))
  have hmain : (∑ i ∈ s, μ.real (E i) * (2 * v * w i)) ≤
      μ.real univ * (2 * t * v ^ 2) * ∑ i ∈ s, w i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    calc
      _ ≤ (μ.real univ * (t * v * w i)) * (2 * v * w i) :=
        mul_le_mul_of_nonneg_right (h₁ i hi') (by positivity [hw i hi'])
      _ = _ := by ring
  have hpairs : (∑ ij ∈ s.offDiag, μ.real (E ij.1 ∩ E ij.2) * (w ij.1 * w ij.2)) ≤
      μ.real univ * (t ^ 2 * v ^ 2) * (∑ i ∈ s, w i ^ 2) ^ 2 := by
    calc
      _ ≤ ∑ ij ∈ s.offDiag, μ.real univ * (t ^ 2 * v ^ 2) * (w ij.1 ^ 2 * w ij.2 ^ 2) := by
        apply Finset.sum_le_sum
        intro ij hij
        have hm := Finset.mem_offDiag.mp hij
        calc
          _ ≤ (μ.real univ * ((t * v * w ij.1) * (t * v * w ij.2))) * (w ij.1 * w ij.2) :=
            mul_le_mul_of_nonneg_right (h₂ ij hij) (mul_nonneg (hw _ hm.1) (hw _ hm.2.1))
          _ = _ := by ring
      _ ≤ ∑ ij ∈ s ×ˢ s, μ.real univ * (t ^ 2 * v ^ 2) * (w ij.1 ^ 2 * w ij.2 ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ij hij
          have hm := Finset.mem_offDiag.mp hij
          exact Finset.mem_product.mpr ⟨hm.1, hm.2.1⟩
        · intro _ _ _
          positivity
      _ = _ := by
        rw [← Finset.mul_sum, pow_two (∑ i ∈ s, w i ^ 2), Finset.sum_mul_sum, Finset.sum_product]
  have hs₁ : Integrable (fun ω => ∑ i ∈ s, (E i).indicator (fun _ => 2 * v * w i) ω) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hs₂ : Integrable
      (fun ω => ∑ ij ∈ s.offDiag, (E ij.1 ∩ E ij.2).indicator (fun _ => w ij.1 * w ij.2) ω) μ :=
    integrable_finsetSum _ (fun ij _ => hj ij)
  let c : Ω → ℝ := fun _ => v ^ 2
  let f : Ω → ℝ := fun ω => ∑ i ∈ s, (E i).indicator (fun _ => 2 * v * w i) ω
  let g : Ω → ℝ := fun ω =>
    ∑ ij ∈ s.offDiag, (E ij.1 ∩ E ij.2).indicator (fun _ => w ij.1 * w ij.2) ω
  have hc : Integrable c μ := integrable_const _
  have hf : Integrable f μ := hs₁
  have hg : Integrable g μ := hs₂
  have heq : (∫ ω, (c + f + g) ω ∂μ) =
      (∫ ω, c ω ∂μ) + (∫ ω, f ω ∂μ) + ∫ ω, g ω ∂μ :=
    (integral_add (hc.add hf) hg).trans (congrArg (· + ∫ ω, g ω ∂μ) (integral_add hc hf))
  change (∫ ω, (c + f + g) ω ∂μ) ≤ _
  rw [heq]
  dsimp only [c, f, g]
  rw [integral_const, integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun ij _ => hj ij)]
  simp only [integral_indicator_const, hE, MeasurableSet.inter, smul_eq_mul]
  calc
    _ ≤ μ.real univ * v ^ 2 + μ.real univ * (2 * t * v ^ 2) * (∑ i ∈ s, w i ^ 2) +
        μ.real univ * (t ^ 2 * v ^ 2) * (∑ i ∈ s, w i ^ 2) ^ 2 :=
      add_le_add (add_le_add_right hmain _) hpairs
    _ = _ := by ring


/-- In a nondecreasing finite process, summing exactly the increments whose starting
value is at most the threshold includes the increment that first crosses it. -/
theorem le_sum_stopped_increments_of_crossing (q : ℕ → ℝ) (hq : Monotone q)
    {a ε : ℝ} (hq₀ : q 0 ≤ a) {N : ℕ} (hN : a + ε < q N) :
    ε ≤ ∑ n ∈ Finset.range N, if q n ≤ a + ε then q (n + 1) - q n else 0 := by
  classical
  have hex : ∃ n, a + ε < q n := ⟨N, hN⟩
  let k := Nat.find hex
  have hkc : a + ε < q k := Nat.find_spec hex
  have hkle : k ≤ N := Nat.find_min' hex hN
  have hsmall (n : ℕ) (hn : n < k) : q n ≤ a + ε :=
    le_of_not_gt (Nat.find_min hex hn)
  calc
    ε ≤ q k - q 0 := by linarith
    _ = ∑ n ∈ Finset.range k, (q (n + 1) - q n) := (Finset.sum_range_sub q k).symm
    _ = ∑ n ∈ Finset.range k, if q n ≤ a + ε then q (n + 1) - q n else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [hsmall n (Finset.mem_range.mp hn)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (fun n h => Finset.mem_range.mpr ((Finset.mem_range.mp h).trans_le hkle))
      intro n _ _
      split_ifs
      · exact sub_nonneg.mpr (hq (Nat.le_succ n))
      · exact le_rfl

/-- A uniform bound on the expected increments started at or below the threshold gives
a crossing bound. The initial values may be smaller than the reference value `a`. -/
theorem measureReal_crossing_le_sum_stopped_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : ℕ → Ω → ℝ) (hQ : ∀ n, Measurable (Q n))
    (hmono : ∀ ω, Monotone (fun n => Q n ω)) {a ε : ℝ} (hε : 0 < ε)
    (hinit : ∀ ω, Q 0 ω ≤ a) (N : ℕ) (b : ℕ → ℝ)
    (hinc : ∀ n < N, Integrable (fun ω => Q (n + 1) ω - Q n ω) μ)
    (hbound : ∀ n < N, (∫ ω in {ω | Q n ω ≤ a + ε}, (Q (n + 1) ω - Q n ω) ∂μ) ≤ b n) :
    μ.real {ω | a + ε < Q N ω} ≤ (∑ n ∈ Finset.range N, b n) / ε := by
  classical
  let A : Set Ω := {ω | a + ε < Q N ω}
  let B (n : ℕ) : Set Ω := {ω | Q n ω ≤ a + ε}
  let Δ (n : ℕ) : Ω → ℝ := fun ω => Q (n + 1) ω - Q n ω
  let stopped : Ω → ℝ := fun ω => ∑ n ∈ Finset.range N, (B n).indicator (Δ n) ω
  have hA : MeasurableSet A := measurableSet_lt measurable_const (hQ N)
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_le (hQ n) measurable_const
  have hΔ (n : ℕ) (hn : n ∈ Finset.range N) : Integrable ((B n).indicator (Δ n)) μ :=
    (hinc n (Finset.mem_range.mp hn)).indicator (hB n)
  have hstop : Integrable stopped μ := integrable_finsetSum _ hΔ
  have hpt (ω : Ω) : A.indicator (fun _ => ε) ω ≤ stopped ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      simpa only [stopped, Set.indicator, B, Set.mem_ofPred_eq, Δ] using
        le_sum_stopped_increments_of_crossing (fun n => Q n ω) (hmono ω) (hinit ω) hω
    · rw [Set.indicator_of_notMem hω]
      refine Finset.sum_nonneg fun n _ => ?_
      exact Set.indicator_nonneg (fun _ _ => sub_nonneg.mpr (hmono _ (Nat.le_succ n))) _
  apply (le_div_iff₀ hε).2
  calc
    _ = ∫ ω, A.indicator (fun _ => ε) ω ∂μ := by rw [integral_indicator_const _ hA, smul_eq_mul]
    _ ≤ ∫ ω, stopped ω ∂μ :=
      integral_mono ((integrable_const _).indicator hA) hstop hpt
    _ ≤ _ := by
      rw [show (∫ ω, stopped ω ∂μ) = ∑ n ∈ Finset.range N,
        ∫ ω, (B n).indicator (Δ n) ω ∂μ from integral_finsetSum _ hΔ]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [integral_indicator (hB n)]
      exact hbound n (Finset.mem_range.mp hn)


open PercLib.Probability in
private theorem measureReal_hit_le_sum {V : Type*} (p : Sym2 V → unitInterval)
    (D : Finset (Sym2 V)) :
    (law p).real {ω | ∃ e ∈ D, e ∈ ω} ≤ ∑ e ∈ D, (p e : ℝ) := by
  let E : Sym2 V → Set (Config V) := fun e => {ω | e ∈ ω}
  have hE (e : Sym2 V) : law p (E e) = (unitInterval.toNNReal (p e) : ℝ≥0∞) :=
    prodBernoulli_setOf_mem p e
  have heq : {ω : Config V | ∃ e ∈ D, e ∈ ω} = ⋃ e ∈ D, E e := by ext ω; simp [E]
  rw [heq]
  calc
    _ ≤ ∑ e ∈ D, (law p).real (E e) := measureReal_biUnion_finset_le D E
    _ = _ := by simp [measureReal_def, hE]

open PercLib.Probability in
/-- Under the product law, a hit of a finite edge block has probability at most the sum of
the bond probabilities, and hits in disjoint edge blocks are independent. -/
theorem law_hit_blocks {V C : Type*} (p : Sym2 V → unitInterval)
    (D : C → Finset (Sym2 V)) (hdisj : Pairwise (Disjoint on fun i => (D i : Set (Sym2 V)))) :
    let E : C → Set (Config V) := fun i => {ω | ∃ e ∈ D i, e ∈ ω}
    (∀ i, MeasurableSet (E i)) ∧
      (∀ i, (law p).real (E i) ≤ ∑ e ∈ D i, (p e : ℝ)) ∧
      ∀ i j, i ≠ j → (law p).real (E i ∩ E j) = (law p).real (E i) * (law p).real (E j) := by
  intro E
  have hdet (i : C) (ω : Config V) : ω ∈ E i ↔ ω ∩ ↑(D i) ∈ E i := by
    constructor
    · rintro ⟨e, he, hω⟩
      exact ⟨e, he, hω, he⟩
    · rintro ⟨e, he, hω, _⟩
      exact ⟨e, he, hω⟩
  have hmeas (i : C) : MeasurableSet (E i) :=
    measurableSet_of_determined_finite (Finset.finite_toSet _) (hdet i)
  refine ⟨hmeas, fun i => measureReal_hit_le_sum p (D i), fun i j hij => ?_⟩
  have h := prodBernoulli_inter_of_determined_inter p _ _ (hdisj hij)
    (hmeas i) (hmeas j) (hdet i) (hdet j)
  change (law p) (E i ∩ E j) = (law p) (E i) * (law p) (E j) at h
  simp only [measureReal_def, h, ENNReal.toReal_mul]



/-- For arbitrary nonnegative weights (including infinite sums), the mass squared of the
fibres of a partition is the total weight of ordered vertex pairs in the same fibre. -/
theorem tsum_sq_fibre_mass_eq_tsum_connected_pairs {V C : Type*}
    (c : V → C) (m : V → ℝ≥0∞) :
    (∑' k : C, (∑' x : {x // c x = k}, m x.1) ^ 2) =
      ∑' x : V, m x * ∑' y : {y // c y = c x}, m y.1 := by
  rw [← tsum_fiberwise (fun x : V => m x * ∑' y : {y // c y = c x}, m y.1) c]
  apply tsum_congr
  intro k
  rw [pow_two]
  change (∑' x : {x // c x = k}, m x.1) * (∑' y : {y // c y = k}, m y.1) =
    ∑' x : {x // c x = k}, m x.1 * ∑' y : {y // c y = c x.1}, m y.1
  calc
    _ = ∑' x : {x // c x = k}, m x.1 * (∑' y : {y // c y = k}, m y.1) :=
      ENNReal.tsum_mul_right.symm
    _ = _ := tsum_congr fun x => by rw [x.2]

/-- Any connection in an increasing union of graphs already occurs at a finite stage. -/
theorem reachable_iSup_nat_iff {V : Type*} (G : ℕ → SimpleGraph V) (hG : Monotone G) (x y : V) :
    (⨆ n, G n).Reachable x y ↔ ∃ n, (G n).Reachable x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨0, SimpleGraph.Reachable.rfl⟩
    | cons hadj _ ih =>
      obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp hadj
      obtain ⟨j, hj⟩ := ih
      exact ⟨max i j, ((hG (le_max_left _ _) hi).reachable).trans
        (hj.mono (hG (le_max_right _ _)))⟩
  · rintro ⟨i, hi⟩
    exact hi.mono (le_iSup G i)


open Classical PercLib.Probability in
/-- The squared-mass increment bound on a fixed exploration history. The constant masses
are those determined by that history. Its probability multiplies the bound, so the
same statement applies on a null history. -/
theorem setIntegral_attachment_increment_le_of_fresh {V C : Type*}
    (p : Sym2 V → unitInterval) (s : Finset C) (w : C → ℝ)
    {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hw : ∀ i ∈ s, 0 ≤ w i)
    (D : C → Finset (Sym2 V)) (hdisj : Pairwise (Disjoint on fun i => (D i : Set (Sym2 V))))
    (hprob : ∀ i ∈ s, (∑ e ∈ D i, (p e : ℝ)) ≤ t * v * w i)
    (P : Set (Sym2 V)) (hP : ∀ i, Disjoint P (D i : Set (Sym2 V)))
    (H : Set (Config V)) (hH : MeasurableSet H)
    (hHd : ∀ ω, ω ∈ H ↔ ω ∩ P ∈ H) :
    let E : C → Set (Config V) := fun i => {ω | ∃ e ∈ D i, e ∈ ω}
    (∫ ω in H, v ^ 2 + (∑ i ∈ s, (E i).indicator (fun _ => 2 * v * w i) ω) +
      ∑ ij ∈ s.offDiag, (E ij.1 ∩ E ij.2).indicator (fun _ => w ij.1 * w ij.2) ω ∂law p) ≤
      (law p).real H * (v ^ 2 * (1 + t * ∑ i ∈ s, w i ^ 2) ^ 2) := by
  intro E
  obtain ⟨hE, hsingle, hjoint⟩ := law_hit_blocks p D hdisj
  dsimp only at hE hsingle hjoint
  let μ := law p
  have hmass : (μ.restrict H).real univ = μ.real H := by
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, measureReal_def]
  have hdet {U : Set (Sym2 V)} {i : C} (hU : (D i : Set (Sym2 V)) ⊆ U)
      (ω : Config V) : ω ∈ E i ↔ ω ∩ U ∈ E i := by
    constructor
    · rintro ⟨e, he, hω⟩
      exact ⟨e, he, hω, hU he⟩
    · rintro ⟨e, he, hω, _⟩
      exact ⟨e, he, hω⟩
  have hind {A : Set (Config V)} (hA : MeasurableSet A) {U : Set (Sym2 V)}
      (hUA : Disjoint U P) (hAd : ∀ ω, ω ∈ A ↔ ω ∩ U ∈ A) :
      (μ.restrict H).real A = μ.real H * μ.real A := by
    have hi := prodBernoulli_inter_of_determined_inter p U P hUA hA hH hAd hHd
    change μ (A ∩ H) = μ A * μ H at hi
    rw [measureReal_def, Measure.restrict_apply hA, hi, ENNReal.toReal_mul, mul_comm]
    rfl
  rw [← hmass]
  apply integral_attachment_increment_le _ s w hv hw E hE
  · intro i hi
    rw [hind (hE i) (hP i).symm (hdet (fun _ he => he)), hmass]
    exact mul_le_mul_of_nonneg_left ((hsingle i).trans (hprob i hi)) measureReal_nonneg
  · intro ij hij
    obtain ⟨hi, hj, hne⟩ := Finset.mem_offDiag.mp hij
    have hU : Disjoint ((D ij.1 : Set _) ∪ ↑(D ij.2)) P :=
      disjoint_union_left.mpr ⟨(hP ij.1).symm, (hP ij.2).symm⟩
    have hpq (ω : Config V) : ω ∈ E ij.1 ∩ E ij.2 ↔
        ω ∩ ((D ij.1 : Set _) ∪ ↑(D ij.2)) ∈ E ij.1 ∩ E ij.2 :=
      and_congr (hdet Set.subset_union_left ω) (hdet Set.subset_union_right ω)
    rw [hind ((hE ij.1).inter (hE ij.2)) hU hpq, hjoint _ _ hne, hmass]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hsingle _).trans (hprob _ hi)) ((hsingle _).trans (hprob _ hj))
        measureReal_nonneg (mul_nonneg (mul_nonneg ht hv) (hw _ hi))) measureReal_nonneg


/-- Adding edges all incident to one vertex joins precisely the old components hit by those
edges, together with the component of their common endpoint. -/
theorem reachable_sup_star_iff {V : Type*} (G K : SimpleGraph V) (z : V)
    (hK : ∀ {x y}, K.Adj x y → x = z ∨ y = z) (x y : V) :
    let hit := fun v => G.Reachable v z ∨ ∃ w, G.Reachable v w ∧ K.Adj z w
    (G ⊔ K).Reachable x y ↔ G.Reachable x y ∨ hit x ∧ hit y := by
  intro hit
  have hg {a b : V} (hab : G.Reachable a b) : hit b → hit a := by
    rintro (hb | ⟨w, hbw, he⟩)
    · exact Or.inl (hab.trans hb)
    · exact Or.inr ⟨w, hab.trans hbw, he⟩
  have hz {a : V} : hit a → (G ⊔ K).Reachable a z := by
    rintro (ha | ⟨w, haw, he⟩)
    · exact ha.mono le_sup_left
    · exact (haw.mono le_sup_left).trans (he.symm.reachable.mono le_sup_right)
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl SimpleGraph.Reachable.rfl
    | @cons a b c edge _ ih =>
      have hstep : G.Reachable a b ∨ hit a ∧ hit b := by
        rcases (show G.Adj a b ∨ K.Adj a b from edge) with he | he
        · exact Or.inl he.reachable
        · rcases hK he with rfl | rfl
          · exact Or.inr ⟨Or.inl SimpleGraph.Reachable.rfl,
              Or.inr ⟨b, SimpleGraph.Reachable.rfl, he⟩⟩
          · exact Or.inr ⟨Or.inr ⟨a, SimpleGraph.Reachable.rfl, he.symm⟩,
              Or.inl SimpleGraph.Reachable.rfl⟩
      rcases hstep with hab | ⟨ha, hb⟩ <;> rcases ih with hbc | ⟨hb', hc⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr ⟨hg hab hb', hc⟩
      · exact Or.inr ⟨ha, hg hbc.symm hb⟩
      · exact Or.inr ⟨ha, hc⟩
  · rintro (h | ⟨hx, hy⟩)
    · exact h.mono le_sup_left
    · exact (hz hx).trans (hz hy).symm

open Classical in
/-- Under simultaneous increasing exhaustion of the vertices and edges, the extended
total squared mass of the components is the supremum of the restricted ordered-pair sums. -/
theorem tsum_reachable_pair_weight_eq_iSup {V : Type*} (G : ℕ → SimpleGraph V) (hG : Monotone G)
    (s : ℕ → Finset V) (hs : Monotone s) (hex : ∀ x, ∃ n, x ∈ s n) (m : V → ℝ≥0∞) :
    (∑' xy : V × V, if (⨆ n, G n).Reachable xy.1 xy.2 then m xy.1 * m xy.2 else 0) =
      ⨆ n, ∑ xy ∈ (s n ×ˢ s n), if (G n).Reachable xy.1 xy.2 then m xy.1 * m xy.2 else 0 := by
  let F (n : ℕ) (xy : V × V) : ℝ≥0∞ :=
    if xy ∈ s n ×ˢ s n ∧ (G n).Reachable xy.1 xy.2 then m xy.1 * m xy.2 else 0
  have hmono : Monotone F := by
    intro i j hij xy
    by_cases h : xy ∈ s i ×ˢ s i ∧ (G i).Reachable xy.1 xy.2
    · have hm := Finset.mem_product.mp h.1
      have h' := And.intro (Finset.mem_product.mpr ⟨hs hij hm.1, hs hij hm.2⟩)
        (h.2.mono (hG hij))
      simp only [F, ite_eq_left h, ite_eq_left h', le_refl]
    · simp only [F, ite_eq_right h, zero_le]
  have hlim (xy : V × V) : (⨆ n, F n xy) =
      if (⨆ n, G n).Reachable xy.1 xy.2 then m xy.1 * m xy.2 else 0 := by
    by_cases h : (⨆ n, G n).Reachable xy.1 xy.2
    · rw [ite_eq_left h]
      apply le_antisymm (iSup_le fun n => by unfold F; split_ifs <;> simp)
      obtain ⟨j, hj⟩ := (reachable_iSup_nat_iff G hG _ _).mp h
      obtain ⟨a, ha⟩ := hex xy.1
      obtain ⟨b, hb⟩ := hex xy.2
      refine le_iSup_of_le (max (max a b) j) ?_
      have ha' : a ≤ max (max a b) j := le_trans (le_max_left _ _) (le_max_left _ _)
      have hb' : b ≤ max (max a b) j := le_trans (le_max_right _ _) (le_max_left _ _)
      have hm := Finset.mem_product.mpr ⟨hs ha' ha, hs hb' hb⟩
      have hr : (G (max (max a b) j)).Reachable xy.1 xy.2 :=
        hj.mono (hG (le_max_right _ _))
      simp only [F, ite_eq_left (And.intro hm hr), le_refl]
    · have hnot (n : ℕ) : ¬ (G n).Reachable xy.1 xy.2 := fun hn =>
        h (hn.mono (le_iSup G n))
      simp only [F, h, hnot, and_false, ite_false, ciSup_const]
  let : MeasurableSpace (V × V) := ⊤
  calc
    _ = ∫⁻ xy, ⨆ n, F n xy ∂Measure.count := by simp only [lintegral_count, hlim]
    _ = ⨆ n, ∫⁻ xy, F n xy ∂Measure.count :=
      lintegral_iSup (fun _ => Measurable.of_discrete) hmono
    _ = _ := by
      congr 1
      funext n
      rw [lintegral_count, tsum_eq_sum (s := s n ×ˢ s n)
        (fun xy hxy => by simp only [F, hxy, false_and, ite_false])]
      exact Finset.sum_congr rfl fun xy hxy => by simp only [F, hxy, true_and]


/-- Uniform tail bounds pass to increasing suprema of extended nonnegative observables. -/
theorem measureReal_lt_iSup_le_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : ℕ → Ω → ℝ≥0∞) (hQ : Monotone Q)
    (a : ℝ≥0∞) {B : ℝ} (hB : 0 ≤ B)
    (hfin : ∀ n, μ.real {ω | a < Q n ω} ≤ B) :
    μ.real {ω | a < ⨆ n, Q n ω} ≤ B := by
  let E (n : ℕ) : Set Ω := {ω | a < Q n ω}
  have hE : Monotone E := fun _ _ hij _ hx => hx.trans_le (hQ hij _)
  have heq : {ω : Ω | a < ⨆ n, Q n ω} = ⋃ n, E n := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_iSup_iff, Set.mem_iUnion, E]
  have hμ : μ (⋃ n, E n) ≤ ENNReal.ofReal B := by
    rw [hE.measure_iUnion]
    apply iSup_le
    intro n
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal (hfin n)
  rw [heq, measureReal_def, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ


open Classical in
/-- A label model of one arrival. Its old label is a singleton with mass zero. After the
arrival, the new label combines the hit fibres and the arriving vertex. -/
theorem sum_sq_fibres_merge_at_arrival {X C : Type*} [Fintype X] [Fintype C]
    (c : X → C) (z : X) (m : X → ℝ) (hmz : m z = 0)
    (hit : Finset C) (v : ℝ) :
    let w := fun i => ∑ x ∈ Finset.univ.filter (fun x => c x = i), m x
    let m' := fun x => if x = z then v else m x
    let c' := fun x => if x = z ∨ c x ∈ hit then none else some (c x)
    (∑ i : Option C, (∑ x ∈ Finset.univ.filter (fun x => c' x = i), m' x) ^ 2) =
      (v + ∑ i ∈ hit, w i) ^ 2 + ∑ i ∈ Finset.univ \ hit, w i ^ 2 := by
  intro w m' c'
  let s := Finset.univ.filter (fun x : X => c x ∈ hit)
  have hsum : (∑ x ∈ s, m x) = ∑ i ∈ hit, w i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := hit) (g := c)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hi, h⟩⟩
  have hnone : (∑ x ∈ Finset.univ.filter (fun x => c' x = none), m' x) =
      v + ∑ i ∈ hit, w i := by
    have hset : Finset.univ.filter (fun x => c' x = none) = insert z (s.erase z) := by
      ext x
      by_cases hx : x = z
      · subst x
        simp [c']
      · simp [c', s, hx]
    rw [hset, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hm' : m' z = v := ite_eq_left rfl
    rw [hm']
    have herase : (∑ x ∈ s.erase z, m' x) = ∑ x ∈ s.erase z, m x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact ite_eq_right (Finset.mem_erase.mp hx).1
    rw [herase, ← hsum]
    by_cases hzs : z ∈ s
    · simpa only [hmz, add_zero] using
        congrArg (v + ·) (Finset.sum_erase_add _ m hzs)
    · rw [Finset.erase_eq_of_notMem hzs]
  have hsome (i : C) : (∑ x ∈ Finset.univ.filter (fun x => c' x = some i), m' x) =
      if i ∈ hit then 0 else w i := by
    by_cases hi : i ∈ hit
    · have he : Finset.univ.filter (fun x => c' x = some i) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have he := (Finset.mem_filter.mp hx).2
        dsimp only [c'] at he
        split_ifs at he with h
        exact h (Or.inr (Option.some.inj he ▸ hi))
      rw [he, Finset.sum_empty, ite_eq_left hi]
    · calc
        _ = ∑ x ∈ Finset.univ.filter (fun x => c' x = some i), m x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have he := (Finset.mem_filter.mp hx).2
          have hxz : x ≠ z := by rintro rfl; simp [c'] at he
          exact ite_eq_right hxz
        _ = ∑ x ∈ (Finset.univ.filter (fun x => c x = i)).erase z, m x := by
          congr 1
          ext x
          by_cases hx : x = z
          · subst x
            simp [c']
          · by_cases hci : c x = i
            · simp [c', hx, hci, hi]
            · simp [c', hx, hci]
        _ = _ := by
          simp only [hi, ite_false, w]
          by_cases hz' : z ∈ Finset.univ.filter (fun x => c x = i)
          · simpa only [hmz, add_zero] using Finset.sum_erase_add _ m hz'
          · rw [Finset.erase_eq_of_notMem hz']
  rw [Fintype.sum_option, hnone]
  congr 1
  have he : Finset.univ \ hit = Finset.univ.filter (fun i => i ∉ hit) := by
    ext i
    simp
  rw [he, Finset.sum_filter]
  simp_rw [hsome]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ hit <;> simp [hi]


private theorem sum_pairs_eq_sum_sq_fibres {X C : Type*} [Fintype X] [Fintype C]
    [DecidableEq C] (c : X → C) (m : X → ℝ) :
    (∑ x, ∑ y, m x * m y * (if c x = c y then 1 else 0)) =
      ∑ i : C, (∑ x ∈ Finset.univ.filter (fun x => c x = i), m x) ^ 2 := by
  classical
  rw [sum_sum_mul_ite_eq_sum_sq]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have he : Finset.univ.filter (fun x => c x = i) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hi ?_
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  simp only [he, Finset.sum_empty, zero_pow (by norm_num : 2 ≠ 0)]

open Classical in
/-- The exact one-arrival increment for a finite graph. Edges of the added star hit
old connected components, and the arriving vertex starts isolated with zero active mass. -/
theorem sum_reachable_pair_weight_after_star {X : Type*} [Fintype X] (G K : SimpleGraph X)
    (z : X) (hz : ∀ x, G.Reachable x z → x = z)
    (hK : ∀ {x y}, K.Adj x y → x = z ∨ y = z) (m : X → ℝ) (hmz : m z = 0) (v : ℝ) :
    letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let c := G.connectedComponentMk
    let hit := Finset.univ.filter (fun i => ∃ x : X, c x = i ∧ K.Adj z x)
    let w := fun i => ∑ x ∈ Finset.univ.filter (fun x => c x = i), m x
    let m' := fun x => if x = z then v else m x
    (∑ x, ∑ y, m' x * m' y * (if (G ⊔ K).Reachable x y then 1 else 0)) =
      (∑ x, ∑ y, m x * m y * (if G.Reachable x y then 1 else 0)) +
        v ^ 2 + 2 * v * (∑ i ∈ hit, w i) + ∑ ij ∈ hit.offDiag, w ij.1 * w ij.2 := by
  intro c hit w m'
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let pred (x : X) : Prop := x = z ∨ c x ∈ hit
  let c' := fun x => if pred x then (none : Option G.ConnectedComponent) else some (c x)
  have hc (x y : X) : c x = c y ↔ G.Reachable x y := SimpleGraph.ConnectedComponent.eq
  have hp (x : X) : pred x ↔ G.Reachable x z ∨ ∃ w, G.Reachable x w ∧ K.Adj z w := by
    unfold pred
    constructor
    · rintro (rfl | hx)
      · exact Or.inl SimpleGraph.Reachable.rfl
      · obtain ⟨w, hw, he⟩ := (Finset.mem_filter.mp hx).2
        exact Or.inr ⟨w, (hc x w).mp hw.symm, he⟩
    · rintro (hx | ⟨w, hw, he⟩)
      · exact Or.inl (hz _ hx)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, (hc _ _).mpr hw.symm, he⟩)
  have hstable {x y : X} (hxy : c x = c y) : pred x ↔ pred y := by
    rw [hp, hp]
    have hr := (hc _ _).mp hxy
    exact or_congr ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
      (exists_congr fun z => and_congr_left fun _ =>
        ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩)
  have hnew (x y : X) : (G ⊔ K).Reachable x y ↔ c' x = c' y := by
    have hr := reachable_sup_star_iff G K z hK x y
    dsimp only at hr
    rw [hr, ← hp x, ← hp y, ← hc]
    by_cases hpx : pred x <;> by_cases hpy : pred y
    · simp only [c', hpx, hpy, ite_true, and_self, or_true, eq_self]
    · have hne : c x ≠ c y := fun he => hpy ((hstable he).mp hpx)
      simp only [c', hpx, hpy, ite_true, ite_false, hne, and_false, or_self]
      simp
    · have hne : c x ≠ c y := fun he => hpx ((hstable he).mpr hpy)
      simp only [c', hpx, hpy, ite_true, ite_false, hne, false_and, or_self,
        Option.some_ne_none]
    · simp only [c', hpx, hpy, ite_false, false_and, or_false, Option.some.injEq]
  simp_rw [hnew, ← hc]
  rw [sum_pairs_eq_sum_sq_fibres, sum_pairs_eq_sum_sq_fibres]
  have he := sum_sq_fibres_merge_at_arrival c z m hmz hit v
  dsimp only at he
  change (∑ i : Option G.ConnectedComponent, (∑ x ∈ Finset.univ.filter
      (fun x => c' x = i), m' x) ^ 2) = _
  rw [he]
  exact sum_sq_after_attachment Finset.univ hit (Finset.subset_univ _) w v


open Classical in
/-- The integrated one-arrival inequality for an actual finite graph. The old graph and
masses are fixed on the history, and the eligible neighbours use fresh bond coordinates. -/
theorem setIntegral_pair_mass_increment_le_of_star {X : Type*} [Fintype X]
    (G : SimpleGraph X) (z : X) (hz : ∀ x, G.Reachable x z → x = z)
    (m : X → ℝ) (hm : ∀ x, 0 ≤ m x) (hmz : m z = 0)
    (B : Finset X) (hzB : z ∉ B) (p : Sym2 X → unitInterval) {v t : ℝ}
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hprob : ∀ x ∈ B, (p s(z, x) : ℝ) ≤ t * v * m x)
    (P : Set (Sym2 X)) (hP : Disjoint P ↑(B.image fun x => s(z, x)))
    (H : Set (Config X)) (hH : MeasurableSet H)
    (hHd : ∀ ω, ω ∈ H ↔ ω ∩ P ∈ H) :
    let K := fun ω : Config X => openGraph (ω ∩ ↑(B.image fun x => s(z, x)))
    let m' := fun x => if x = z then v else m x
    let Q := ∑ x, ∑ y, m x * m y * (if G.Reachable x y then 1 else 0)
    (∫ ω in H,
      (∑ x, ∑ y, m' x * m' y * (if (G ⊔ K ω).Reachable x y then 1 else 0)) - Q ∂law p) ≤
      (law p).real H * (v ^ 2 * (1 + t * Q) ^ 2) := by
  intro K m' Q
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let c := G.connectedComponentMk
  let w : G.ConnectedComponent → ℝ := fun i => ∑ x ∈ Finset.univ.filter (fun x => c x = i), m x
  let D (i : G.ConnectedComponent) := (B.filter (fun x => c x = i)).image fun x => s(z, x)
  let E (i : G.ConnectedComponent) : Set (Config X) := {ω | ∃ e ∈ D i, e ∈ ω}
  have hinj : Function.Injective (fun x : X => s(z, x)) := by
    intro x y h
    rcases Sym2.eq_iff.mp h with ⟨_, he⟩ | ⟨h₁, h₂⟩
    · exact he
    · exact h₂.trans h₁
  have hds : Pairwise (Disjoint on fun i => (D i : Set (Sym2 X))) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun e hi hj => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hj
    have heq := hinj he
    subst y
    exact hij ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hfresh (i : G.ConnectedComponent) : Disjoint P ↑(D i) :=
    hP.mono_right (by
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩)
  have hbound (i : G.ConnectedComponent) :
      (∑ e ∈ D i, (p e : ℝ)) ≤ t * v * w i := by
    dsimp only [D, w]
    rw [Finset.sum_image hinj.injOn, Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => hprob x (Finset.mem_filter.mp hx).1).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ _
      exact mul_nonneg (mul_nonneg ht hv) (hm x)
  have hQ : Q = ∑ i, w i ^ 2 := by
    have hc (x y : X) : G.Reachable x y ↔ c x = c y := SimpleGraph.ConnectedComponent.eq.symm
    dsimp only [Q]
    simp_rw [hc]
    exact sum_pairs_eq_sum_sq_fibres c m
  rw [hQ]
  refine le_trans (le_of_eq ?_) (setIntegral_attachment_increment_le_of_fresh p Finset.univ w
    hv ht (fun i _ => Finset.sum_nonneg fun x _ => hm x) D hds (fun i _ => hbound i)
    P hfresh H hH hHd)
  apply integral_congr_ae
  filter_upwards with ω
  have hstar {a b : X} (he : (K ω).Adj a b) : a = z ∨ b = z := by
    have hmem := ((openGraph_adj_iff _ _ _).mp he).1.2
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    rcases Sym2.eq_iff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hhit (i : G.ConnectedComponent) : (∃ x : X, c x = i ∧ (K ω).Adj z x) ↔ ω ∈ E i := by
    constructor
    · rintro ⟨x, hx, he⟩
      have ho := ((openGraph_adj_iff _ _ _).mp he).1
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp ho.2
      have heq := hinj hxy
      subst y
      exact ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hy, hx⟩, rfl⟩, ho.1⟩
    · rintro ⟨e, he, hω⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hxB, hc⟩ := Finset.mem_filter.mp hx
      exact ⟨x, hc, (openGraph_adj_iff _ _ _).mpr
        ⟨⟨hω, Finset.mem_image.mpr ⟨x, hxB, rfl⟩⟩, fun h => hzB (h ▸ hxB)⟩⟩
  let hit := Finset.univ.filter (fun i => ω ∈ E i)
  have hpair : (hit.offDiag : Finset _) =
      Finset.univ.offDiag.filter (fun ij => ω ∈ E ij.1 ∩ E ij.2) := by
    ext ⟨i, j⟩
    simp only [hit, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and, Set.mem_inter_iff]
    tauto
  have hsum : 2 * v * (∑ i ∈ hit, w i) =
      ∑ i, (E i).indicator (fun _ => 2 * v * w i) ω := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ω ∈ E i <;> simp [hi]
  have hsum₂ : (∑ ij ∈ hit.offDiag, w ij.1 * w ij.2) =
      ∑ ij ∈ Finset.univ.offDiag, (E ij.1 ∩ E ij.2).indicator (fun _ => w ij.1 * w ij.2) ω := by
    simp only [hpair, Finset.sum_filter, Set.indicator_apply]
  have h := sum_reachable_pair_weight_after_star G (K ω) z hz hstar m hmz v
  dsimp only at h
  have hfilter : Finset.univ.filter (fun i => ∃ x : X, c x = i ∧ (K ω).Adj z x) = hit :=
    Finset.filter_congr fun i _ => hhit i
  rw [hfilter] at h
  change (∑ x, ∑ y, m' x * m' y * (if (G ⊔ K ω).Reachable x y then 1 else 0)) =
    Q + v ^ 2 + 2 * v * (∑ i ∈ hit, w i) + ∑ ij ∈ hit.offDiag, w ij.1 * w ij.2 at h
  rw [h, hQ, hsum, hsum₂]
  ring


private theorem integral_restrict_le_of_partition {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset I) (H : I → Set Ω)
    (hH : ∀ i ∈ s, MeasurableSet (H i))
    (hd : Set.Pairwise (↑s) (Disjoint on H)) {f : Ω → ℝ} (hf : Integrable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hi : ∀ i ∈ s, (∫ ω in H i, f ω ∂μ) ≤ μ.real (H i) * C) :
    (∫ ω in ⋃ i ∈ s, H i, f ω ∂μ) ≤ C := by
  rw [integral_biUnion_finset s hH hd (fun _ _ => hf.integrableOn)]
  calc
    _ ≤ ∑ i ∈ s, μ.real (H i) * C := Finset.sum_le_sum hi
    _ = μ.real (⋃ i ∈ s, H i) * C := by
      rw [← Finset.sum_mul, measureReal_biUnion_finset hd hH]
    _ ≤ C := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((measureReal_mono (Set.subset_univ _)).trans (by simp : μ.real univ ≤ 1)) hC

open Classical in
/-- Finite bipartite attachment bound. On each eligible edge the parameter need only be
bounded by its mass-product rate. The graph uses only the eligible edges. The fixed
reference value `a` may be any upper bound on the initial squared mass. -/
theorem law_bipartite_squared_mass_tail_fin {L : Type*} [Fintype L] {N : ℕ}
    (u : L → ℝ) (v : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (p : Sym2 (L ⊕ Fin N) → unitInterval) {t a ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (ha : ∑ i, u i ^ 2 ≤ a)
    (hp : ∀ i j, (p s(Sum.inl i, Sum.inr j) : ℝ) ≤ t * v j * u i) :
    let P : Set (Sym2 (L ⊕ Fin N)) := {e | ∃ i j, e = s(Sum.inl i, Sum.inr j)}
    let m : L ⊕ Fin N → ℝ := Sum.elim u v
    (law p).real {ω | a + ε < ∑ x, ∑ y,
      m x * m y * (if (openGraph (ω ∩ P)).Reachable x y then 1 else 0)} ≤
      (1 + t * (a + ε)) ^ 2 * (∑ j, v j ^ 2) / ε := by
  intro P m
  let X := L ⊕ Fin N
  let edge (i : L) (j : Fin N) : Sym2 X := s(Sum.inl i, Sum.inr j)
  let D (n : ℕ) : Set (Sym2 X) := {e | ∃ i j, j.val < n ∧ e = edge i j}
  let G (n : ℕ) (ω : Config X) := openGraph (ω ∩ D n)
  let M (n : ℕ) : X → ℝ := Sum.elim u (fun j => if j.val < n then v j else 0)
  let Q (n : ℕ) (ω : Config X) : ℝ :=
    ∑ x, ∑ y, M n x * M n y * (if (G n ω).Reachable x y then 1 else 0)
  let μ := law p
  let budget (n : ℕ) := if hn : n < N then (v ⟨n, hn⟩) ^ 2 * (1 + t * (a + ε)) ^ 2 else 0
  have ha₀ : 0 ≤ a := (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans ha
  have hM0 (n : ℕ) (x : X) : 0 ≤ M n x := by
    cases x with
    | inl i => exact hu i
    | inr j =>
      change 0 ≤ if j.val < n then v j else 0
      split_ifs
      · exact hv j
      · exact le_rfl
  have hMle {i j : ℕ} (hij : i ≤ j) (x : X) : M i x ≤ M j x := by
    cases x with
    | inl x => rfl
    | inr x =>
      by_cases hx : x.val < i
      · simp only [M, Sum.elim_inr, ite_eq_left hx, ite_eq_left (hx.trans_le hij), le_refl]
      · simp only [M, Sum.elim_inr, ite_eq_right hx]
        exact hM0 j (Sum.inr x)
  have hD : Monotone D := by
    intro i j hij e
    rintro ⟨x, y, hy, he⟩
    exact ⟨x, y, hy.trans_le hij, he⟩
  have hG : ∀ ω : Config X, Monotone (fun n => G n ω) :=
    fun ω i j hij => openGraph_mono (inter_subset_inter_right _ (hD hij))
  have hQmono (ω : Config X) : Monotone (fun n => Q n ω) := by
    intro i j hij
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases h : (G i ω).Reachable x y
    · have hj := h.mono (hG ω hij)
      simp only [h, hj, ite_true, mul_one]
      exact mul_le_mul (hMle hij x) (hMle hij y) (hM0 _ _) (hM0 _ _)
    · simp only [h, ite_false, mul_zero]
      positivity [hM0 j x, hM0 j y]
  have hQm (n : ℕ) : Measurable (Q n) := by
    apply measurable_of_determined_finite (Set.toFinite (D n))
    intro ω
    have he : G n (ω ∩ D n) = G n ω := by
      dsimp only [G]
      rw [Set.inter_assoc, Set.inter_self]
    simp only [Q, he]
  have hQi (n : ℕ) : Integrable (Q n) μ := by
    have hterm (x y : X) : Integrable (fun ω =>
        M n x * M n y * (if (G n ω).Reachable x y then (1 : ℝ) else 0)) μ := by
      have hE : MeasurableSet {ω : Config X | (G n ω).Reachable x y} := by
        apply measurableSet_of_determined_finite (Set.toFinite (D n))
        intro ω
        change (G n ω).Reachable x y ↔ (G n (ω ∩ D n)).Reachable x y
        dsimp only [G]
        rw [Set.inter_assoc, Set.inter_self]
      have hF := (integrable_const (M n x * M n y) (μ := μ)).indicator hE
      convert hF using 1
      ext ω
      have h (ω : Config X) : (ω ∈ {ω : Config X | (G n ω).Reachable x y}) ↔
          (G n ω).Reachable x y := Iff.rfl
      simp only [Set.indicator_apply, h]
      split_ifs <;> simp
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hterm x y
  have hinit (ω : Config X) : Q 0 ω ≤ a := by
    have hd : D 0 = ∅ := by ext e; simp [D]
    have hg : G 0 ω = ⊥ := by simp [G, hd, openGraph_empty]
    simp_rw [Q, hg, SimpleGraph.reachable_bot]
    have hx (x : X) : (∑ y : X, M 0 x * M 0 y * (if x = y then 1 else 0)) =
        M 0 x ^ 2 := by
      rw [Finset.sum_eq_single x]
      · simp [pow_two]
      · intro y _ hy
        simp [hy.symm]
      · simp
    simp_rw [hx]
    change (∑ x : L ⊕ Fin N, M 0 x ^ 2) ≤ a
    rw [Fintype.sum_sum_type]
    simpa [M] using ha
  have hfin : D N = P := by
    ext e
    change (∃ (i : L) (j : Fin N), j.val < N ∧ e = edge i j) ↔
      ∃ (i : L) (j : Fin N), e = edge i j
    simp
  have hmfin : M N = m := by funext x; cases x <;> simp [M, m]
  have hbudget : (∑ n ∈ Finset.range N, budget n) =
      (1 + t * (a + ε)) ^ 2 * ∑ j, v j ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range budget, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [budget, mul_comm]
  have hevent : {ω : Config X | a + ε < ∑ x, ∑ y,
      m x * m y * (if (openGraph (ω ∩ P)).Reachable x y then 1 else 0)} =
      {ω : Config X | a + ε < Q N ω} := by
    ext ω
    have hg : G N ω = openGraph (ω ∩ P) := congrArg (fun S => openGraph (ω ∩ S)) hfin
    simp only [Set.mem_ofPred_eq, Q, hg, hmfin]
    rfl
  rw [hevent, ← hbudget]
  apply measureReal_crossing_le_sum_stopped_bounds μ Q hQm hQmono hε hinit N budget
    (fun n _ => (hQi (n + 1)).sub (hQi n))
  intro n hn
  let j : Fin N := ⟨n, hn⟩
  let z : X := Sum.inr j
  let B : Finset X := Finset.univ.image Sum.inl
  have hzB : z ∉ B := by simp [B, z]
  have he : D (n + 1) = D n ∪ ↑(B.image fun x => s(z, x)) := by
    ext e
    simp only [D, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_image, B,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, k, hk, rfl⟩
      by_cases h : k.val < n
      · exact Or.inl ⟨i, k, h, rfl⟩
      · have hj : k = j := Fin.ext (by change k.val = n; omega)
        subst k
        exact Or.inr ⟨Sum.inl i, ⟨i, rfl⟩, Sym2.eq_swap⟩
    · rintro (⟨i, k, hk, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨i, k, hk.trans (Nat.lt_succ_self _), rfl⟩
      · exact ⟨i, j, Nat.lt_succ_self _, Sym2.eq_swap⟩
  have hK (ω : Config X) : G (n + 1) ω =
      G n ω ⊔ openGraph (ω ∩ ↑(B.image fun x => s(z, x))) := by
    simp only [G, he, Set.inter_union_distrib_left, SimpleGraph.fromEdgeSet_union, openGraph]
  have hstarM (x : X) : M (n + 1) x = if x = z then v j else M n x := by
    cases x with
    | inl i => simp [M, z]
    | inr k =>
      by_cases hk : k = j
      · subst k
        simp [M, z, j]
      · have hkv : k.val ≠ n := fun h => hk (Fin.ext h)
        have hiff : k.val < n + 1 ↔ k.val < n := by omega
        have hz' : (Sum.inr k : X) ≠ z := fun h => hk (Sum.inr.inj h)
        simp only [M, Sum.elim_inr, hiff, ite_eq_right hz']
  have hzero : M n z = 0 := by simp [M, z, j]
  have hfresh : Disjoint (D n) ↑(B.image fun x => s(z, x)) := by
    refine Set.disjoint_left.mpr fun e h₁ h₂ => ?_
    obtain ⟨i, k, hk, rfl⟩ := h₁
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h₂
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hx
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact Sum.inr_ne_inl h
    · have heq' : j = k := Sum.inr.inj h
      exact (Nat.lt_irrefl _ (heq' ▸ hk))
  have hno (η : Config X) {x : X} (hx : (G n η).Adj x z) : False := by
    have hm := ((openGraph_adj_iff _ _ _).mp hx).1.2
    obtain ⟨i, k, hk, heq⟩ := hm
    rcases Sym2.eq_iff.mp heq with ⟨_, hz'⟩ | ⟨_, hz'⟩
    · exact (Nat.lt_irrefl _ ((Sum.inr.inj hz') ▸ hk))
    · change Sum.inr j = Sum.inl i at hz'
      exact Sum.inr_ne_inl hz'
  have hisol (η : Config X) (x : X) (hx : (G n η).Reachable x z) : x = z := by
    obtain ⟨w⟩ := hx.symm
    cases w with
    | nil => rfl
    | cons h _ => exact (hno η h.symm).elim
  let : Fintype (Config X) := Fintype.ofFinite _
  let hist (η : Config X) : Set (Config X) := {ω | ω ∩ D n = η}
  let good := Finset.univ.filter (fun η : Config X => η ⊆ D n ∧ Q n η ≤ a + ε)
  have hstable {ω η : Config X} (hh : ω ∈ hist η) : G n ω = G n η := by
    change ω ∩ D n = η at hh
    dsimp only [G]
    rw [← hh, Set.inter_assoc, Set.inter_self]
  have hstableQ {ω η : Config X} (hh : ω ∈ hist η) : Q n ω = Q n η := by
    dsimp only [Q]
    rw [hstable hh]
  have hpart : {ω : Config X | Q n ω ≤ a + ε} = ⋃ η ∈ good, hist η := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hω
      have hh : ω ∈ hist (ω ∩ D n) := rfl
      exact ⟨ω ∩ D n, ⟨Set.inter_subset_right, hstableQ hh ▸ hω⟩, hh⟩
    · rintro ⟨η, hη, hh⟩
      exact (hstableQ hh).trans_le hη.2
  have hdet (η ω : Config X) : ω ∈ hist η ↔ ω ∩ D n ∈ hist η := by
    change ω ∩ D n = η ↔ (ω ∩ D n) ∩ D n = η
    rw [Set.inter_assoc, Set.inter_self]
  have hmeas (η : Config X) : MeasurableSet (hist η) :=
    measurableSet_of_determined_finite (Set.toFinite (D n)) (hdet η)
  rw [hpart]
  apply integral_restrict_le_of_partition μ good hist (fun η _ => hmeas η) _
    ((hQi _).sub (hQi _))
  · simp only [budget, dite_eq_left hn]
    positivity
  · intro η hη
    have hsmall := (Finset.mem_filter.mp hη).2.2
    have hprob (x : X) (hx : x ∈ B) : (p s(z, x) : ℝ) ≤ t * v j * M n x := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      simpa only [M, Sum.elim_inl, z, Sym2.eq_swap] using hp i j
    have h := setIntegral_pair_mass_increment_le_of_star (G n η) z (hisol η) (M n)
      (hM0 n) hzero B hzB p (hv j) ht hprob (D n) (by simpa only [Finset.coe_image] using hfresh)
      (hist η) (hmeas η) (hdet η)
    dsimp only at h
    calc
      _ ≤ μ.real (hist η) * (v j ^ 2 * (1 + t * Q n η) ^ 2) := by
        refine le_trans (le_of_eq ?_) h
        refine setIntegral_congr_fun (hmeas η) fun ω hω => ?_
        change Q (n + 1) ω - Q n ω = _
        simp only [Q, hK, hstable hω, hstarM, Finset.coe_image]
        congr 1
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases hx : x = z <;> by_cases hy : y = z <;>
            simp only [hx, hy, ite_true, ite_false]
      _ ≤ _ := by
        have hq₀ : 0 ≤ Q n η := by
          exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
            split_ifs <;> positivity [hM0 n x, hM0 n y]
        have hle : 1 + t * Q n η ≤ 1 + t * (a + ε) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hsmall ht) 1
        simp only [budget, dite_eq_left hn]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr hle)
            (sq_nonneg _)) measureReal_nonneg
  · intro η _ η' _ hne
    exact Set.disjoint_left.mpr fun ω hω hω' => hne (Eq.trans hω.symm hω')

end PercLib.Percolation.Bond
