/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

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

end PercLib.Percolation.Bond
