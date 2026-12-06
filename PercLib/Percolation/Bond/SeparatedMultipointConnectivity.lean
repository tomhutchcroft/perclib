/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterPartition
public import PercLib.Percolation.Bond.Ergodic
public import PercLib.Percolation.Bond.Transport
public import PercLib.Probability.Mixing

/-! # Separation of translated bond events

## Main results

* `prodBernoulli_tendsto_iInter_preimage_pow` gives asymptotic factorization for a fixed
  finite number of measure-preserving relabellings that separate finite coordinate sets.
* `law_real_tendsto_all_infinite_clusters` applies the factorization to infinite clusters.
* `law_real_tendsto_separated_multipoint` gives the connectivity limit under uniqueness.
* `law_real_tendsto_separated_three_point_ratio` gives the ratio limit at positive density.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory PercLib.Probability
open scoped ENNReal Topology BigOperators symmDiff

namespace PercLib.Percolation.Bond

private theorem prodBernoulli_measure_biInter_finite_blocks {ι κ : Type*}
    (p : ι → unitInterval) (F : κ → Finset ι) (S : ∀ j, Set (F j → Prop))
    (hm : ∀ j, MeasurableSet (S j))
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) (J : Finset κ) :
    prodBernoulli p (⋂ j ∈ J, {ω | (fun i : F j => (i : ι) ∈ ω) ∈ S j}) =
      ∏ j ∈ J, prodBernoulli p {ω | (fun i : F j => (i : ι) ∈ ω) ∈ S j} := by
  classical
  let B (j : κ) := {ω : Set ι | (fun i : F j => (i : ι) ∈ ω) ∈ S j}
  change prodBernoulli p (⋂ j ∈ J, B j) = ∏ j ∈ J, prodBernoulli p (B j)
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    let H := J.biUnion F
    have hsub (i : κ) (hi : i ∈ J) : F i ⊆ H :=
      fun _ he => Finset.mem_biUnion.mpr ⟨i, hi, he⟩
    have hdisj : Disjoint (F j) H := by
      rw [Finset.disjoint_left]
      intro e he heH
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heH
      exact Finset.disjoint_left.mp (hd (show j ≠ i from fun h => hj (h.symm ▸ hi))) he hei
    let T : Set (H → Prop) :=
      {χ | ∀ i (hi : i ∈ J), (fun e : F i => χ ⟨e, hsub i hi e.prop⟩) ∈ S i}
    have hmT : MeasurableSet T := by
      have hT : T = ⋂ i : J,
          (fun (χ : H → Prop) (e : F i) => χ ⟨e, hsub i i.prop e.prop⟩) ⁻¹' S i := by
        ext χ
        simp [T]
      rw [hT]
      exact MeasurableSet.iInter fun i =>
        (measurable_pi_iff.mpr fun _ => measurable_pi_apply _) (hm i)
    have hrepr : (⋂ i ∈ J, B i) = {ω | (fun e : H => (e : ι) ∈ ω) ∈ T} := by
      ext ω
      simp [B, T]
    rw [Finset.set_biInter_insert, Finset.prod_insert hj, ← ih, hrepr]
    exact (prodBernoulli_indepFun_finset p (F j) H hdisj).measure_inter_preimage_eq_mul
      (S j) T (hm j) hmT

/-- Several relabelled copies of a cylindrical event are independent if their
coordinate blocks are pairwise disjoint. -/
private theorem prodBernoulli_measure_iInter_preimage_cylinder {ι κ : Type*} [Fintype κ]
    (p : ι → unitInterval) (e : κ → ι ≃ ι) (F : Finset ι) {S : Set (F → Prop)}
    (hS : MeasurableSet S)
    (hd : Pairwise fun i j => Disjoint (F.map (e i).symm.toEmbedding)
      (F.map (e j).symm.toEmbedding)) :
    let B := {ω : Set ι | (fun a : F => (a : ι) ∈ ω) ∈ S}
    prodBernoulli p (⋂ i, (fun ω => e i '' ω) ⁻¹' B) =
      ∏ i, prodBernoulli p ((fun ω => e i '' ω) ⁻¹' B) := by
  classical
  intro B
  let D (i : κ) := F.map (e i).symm.toEmbedding
  let m (i : κ) (a : F) : D i := ⟨(e i).symm a,
    Finset.mem_map_of_mem (e i).symm.toEmbedding a.prop⟩
  let T (i : κ) : Set (D i → Prop) := (fun χ a => χ (m i a)) ⁻¹' S
  have hT (i : κ) : MeasurableSet (T i) :=
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _) hS
  have hrepr (i : κ) : (fun ω => e i '' ω) ⁻¹' B =
      {ω : Set ι | (fun a : D i => (a : ι) ∈ ω) ∈ T i} := by
    ext ω
    simp only [mem_preimage, B, T, m, mem_ofPred_eq, Set.mem_image_equiv]
  simp_rw [hrepr]
  simpa using prodBernoulli_measure_biInter_finite_blocks p D T hT hd Finset.univ

/-- A fixed finite family of relabellings of a product bond law asymptotically
decouples a measurable event when the images of finite coordinate blocks separate. -/
theorem prodBernoulli_tendsto_iInter_preimage_pow {ι : Type*}
    (p : ι → unitInterval) {k : ℕ} (e : ℕ → Fin k → ι ≃ ι)
    (hpres : ∀ n i, MeasurePreserving (fun ω : Set ι => e n i '' ω)
      (prodBernoulli p) (prodBernoulli p))
    (hsep : ∀ F : Finset ι, ∀ᶠ n in atTop, Pairwise fun i j =>
      Disjoint (F.map (e n i).symm.toEmbedding) (F.map (e n j).symm.toEmbedding))
    {A : Set (Set ι)} (hA : MeasurableSet A) :
    Tendsto (fun n => (prodBernoulli p).real (⋂ i, (fun ω => e n i '' ω) ⁻¹' A)) atTop
      (𝓝 ((prodBernoulli p).real A ^ k)) := by
  classical
  let μ := prodBernoulli p
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (2 * (k + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨F, S, hS, happ⟩ := exists_finset_measure_symmDiff_lt μ hA (ENNReal.ofReal_pos.mpr hδ)
  let B := {ω : Set ι | (fun a : F => (a : ι) ∈ ω) ∈ S}
  have hB : MeasurableSet B := measurableSet_finset_cylinder F hS
  have happ' : μ.real (B ∆ A) < δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr happ
      |>.trans_eq (ENNReal.toReal_ofReal hδ.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsep F)
  refine ⟨N, fun n hn => ?_⟩
  let f (i : Fin k) (ω : Set ι) := e n i '' ω
  have hfac : μ.real (⋂ i, f i ⁻¹' B) = μ.real B ^ k := by
    have h := prodBernoulli_measure_iInter_preimage_cylinder p (e n) F hS (hN n hn)
    change μ (⋂ i, f i ⁻¹' B) = ∏ i, μ (f i ⁻¹' B) at h
    have hpre (i : Fin k) : μ (f i ⁻¹' B) = μ B :=
      (hpres n i).measure_preimage hB.nullMeasurableSet
    simp_rw [hpre] at h
    rw [measureReal_def, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, measureReal_def]
  have hAB : (⋂ i, f i ⁻¹' A) ∆ (⋂ i, f i ⁻¹' B) ⊆ ⋃ i, f i ⁻¹' (B ∆ A) := by
    intro ω hω
    simp only [symmDiff_def, mem_union, Set.mem_sdiff, mem_iInter, mem_iUnion, mem_preimage,
      not_forall] at hω ⊢
    rcases hω with ⟨hL, i, hi⟩ | ⟨hR, i, hi⟩
    · exact ⟨i, Or.inr ⟨hL i, hi⟩⟩
    · exact ⟨i, Or.inl ⟨hR i, hi⟩⟩
  have hdiff : |μ.real (⋂ i, f i ⁻¹' A) - μ.real (⋂ i, f i ⁻¹' B)| ≤ (k : ℝ) * δ := by
    refine (abs_measureReal_sub_le_measureReal_symmDiff
      (MeasurableSet.iInter fun i => (hpres n i).measurable hA).nullMeasurableSet
      (MeasurableSet.iInter fun i => (hpres n i).measurable hB).nullMeasurableSet).trans ?_
    refine (measureReal_mono hAB).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hpre (i : Fin k) : μ.real (f i ⁻¹' (B ∆ A)) = μ.real (B ∆ A) :=
      (hpres n i).measureReal_preimage (hB.symmDiff hA).nullMeasurableSet
    simp_rw [hpre]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left happ'.le (by positivity)
  have hdensity : |μ.real B - μ.real A| ≤ δ :=
    (abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hA.nullMeasurableSet)
      |>.trans happ'.le
  have hpow : |μ.real B ^ k - μ.real A ^ k| ≤ (k : ℝ) * δ := by
    have hab : max |μ.real B| |μ.real A| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
      exact max_le measureReal_le_one measureReal_le_one
    calc
      _ ≤ |μ.real B - μ.real A| * (k : ℝ) * max |μ.real B| |μ.real A| ^ (k - 1) :=
        abs_pow_sub_pow_le _ _ _
      _ ≤ |μ.real B - μ.real A| * (k : ℝ) :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hab)
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hdensity (by positivity)
  rw [Real.dist_eq]
  change |μ.real (⋂ i, f i ⁻¹' A) - μ.real A ^ k| < ε
  refine (abs_sub_le _ (μ.real (⋂ i, f i ⁻¹' B)) _).trans_lt ?_
  rw [hfac] at hdiff ⊢
  refine (add_le_add hdiff hpow).trans_lt ?_
  dsimp [δ]
  have hk : (0 : ℝ) ≤ k := by positivity
  field_simp
  nlinarith

private theorem eventually_no_edge_translation_collision {G : Type*} [NormedAddCommGroup G]
    {x y : ℕ → G} (hxy : Tendsto (fun n => ‖x n - y n‖) atTop atTop) (a b : Sym2 G) :
    ∀ᶠ n in atTop, Sym2.map (· + x n) a ≠ Sym2.map (· + y n) b := by
  induction a using Sym2.ind with
  | _ u v =>
    induction b using Sym2.ind with
    | _ w z =>
      filter_upwards [hxy.eventually_gt_atTop (max ‖w - u‖ ‖z - u‖)] with n hn he
      simp only [Sym2.map_mk, Sym2.eq_iff] at he
      have hbound {t : G} (ht : u + x n = t + y n) :
          ‖x n - y n‖ = ‖t - u‖ := congrArg norm (by
        calc
          _ = (u + x n) - (u + y n) := by abel
          _ = _ := by rw [ht]; abel)
      rcases he with ⟨he, _⟩ | ⟨he, _⟩
      · exact (not_lt_of_ge (le_max_left _ _)) (hbound he ▸ hn)
      · exact (not_lt_of_ge (le_max_right _ _)) (hbound he ▸ hn)

/-- At separated marks, the joint probability that all their clusters are infinite
converges to the corresponding power of the one-point density. -/
theorem law_real_tendsto_all_infinite_clusters {G : Type*} [NormedAddCommGroup G] [Countable G]
    (q : Sym2 G → unitInterval)
    (hq : ∀ x y g : G, q s(x + g, y + g) = q s(x, y)) {k : ℕ} (x : ℕ → Fin k → G)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n => ‖x n i - x n j‖) atTop atTop) :
    Tendsto (fun n => (law q).real {ω | ∀ i, (cluster ω (x n i)).Infinite}) atTop
      (𝓝 ((law q).real {ω | (cluster ω 0).Infinite} ^ k)) := by
  classical
  let e (n : ℕ) (i : Fin k) := (exists_equiv_sym2Map_add (-x n i)).choose
  have he (n : ℕ) (i : Fin k) : ⇑(e n i) = Sym2.map (· + -x n i) :=
    (exists_equiv_sym2Map_add (-x n i)).choose_spec
  have he' (n : ℕ) (i : Fin k) (a : Sym2 G) :
      (e n i).symm a = Sym2.map (· + x n i) a := by
    apply (e n i).injective
    rw [Equiv.apply_symm_apply, show (e n i) _ = _ from congrFun (he n i) _]
    induction a using Sym2.ind with | _ u v => simp
  have hpres (n : ℕ) (i : Fin k) :
      MeasurePreserving (fun ω : Config G => e n i '' ω) (law q) (law q) := by
    simpa only [he] using measurePreserving_image_sym2Map_add q hq (-x n i)
  have hsep' (F : Finset (Sym2 G)) : ∀ᶠ n in atTop, Pairwise fun i j =>
      Disjoint (F.map (e n i).symm.toEmbedding) (F.map (e n j).symm.toEmbedding) := by
    have hblock (i j : Fin k) : ∀ᶠ n in atTop, i ≠ j →
        Disjoint (F.map (e n i).symm.toEmbedding) (F.map (e n j).symm.toEmbedding) := by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · have hpair (a b : F) := eventually_no_edge_translation_collision (hsep i j hij)
          (a : Sym2 G) (b : Sym2 G)
        have hall : ∀ᶠ n in atTop, ∀ a b : F,
            Sym2.map (· + x n i) a ≠ Sym2.map (· + x n j) b :=
          eventually_all.mpr fun a => eventually_all.mpr fun b => hpair a b
        filter_upwards [hall] with n hn _
        rw [Finset.disjoint_left]
        intro z hzi hzj
        obtain ⟨a, haF, ha⟩ := Finset.mem_map.mp hzi
        obtain ⟨b, hbF, hb⟩ := Finset.mem_map.mp hzj
        have hab := ha.trans hb.symm
        simp only [Equiv.toEmbedding_apply, he'] at hab
        exact hn ⟨a, haF⟩ ⟨b, hbF⟩ hab
    change ∀ᶠ n in atTop, ∀ i j : Fin k, i ≠ j → _
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => hblock i j
  have hI (n : ℕ) (i : Fin k) : (fun ω : Config G => e n i '' ω) ⁻¹'
      {ω | (cluster ω 0).Infinite} = {ω | (cluster ω (x n i)).Infinite} := by
    rw [he]
    have h := preimage_cluster_infinite_image (Equiv.addRight (-x n i)) (x n i)
    change (fun ω : Config G => Sym2.map (· + -x n i) '' ω) ⁻¹'
      {ω | (cluster ω (x n i + -x n i)).Infinite} = _ at h
    rwa [add_neg_cancel] at h
  have h := prodBernoulli_tendsto_iInter_preimage_pow q e hpres hsep'
    (measurableSet_cluster_infinite (0 : G))
  simpa only [hI, Set.iInter_ofPred, law] using h

private theorem measurableSet_finite_cluster_escape {G : Type*}
    [NormedAddCommGroup G] [Countable G] (r : ℕ) :
    MeasurableSet {ω | (cluster ω (0 : G)).Finite ∧ ∃ z ∈ cluster ω 0, (r : ℝ) ≤ ‖z‖} := by
  have he : {ω | (cluster ω (0 : G)).Finite ∧
    ∃ z ∈ cluster ω 0, (r : ℝ) ≤ ‖z‖} = {ω | (cluster ω (0 : G)).Infinite}ᶜ ∩
      ⋃ z : {z : G // (r : ℝ) ≤ ‖z‖}, conn 0 z := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, Set.not_infinite,
      mem_iUnion, Subtype.exists, mem_cluster_iff]
    exact and_congr_right fun _ => exists_congr fun _ =>
      ⟨fun h => ⟨h.2, h.1⟩, fun ⟨hr, hz⟩ => ⟨hz, hr⟩⟩
  rw [he]
  exact (measurableSet_cluster_infinite (0 : G)).compl.inter
    (MeasurableSet.iUnion fun z => measurableSet_conn (0 : G) z.val)

private theorem tendsto_law_real_finite_cluster_escape {G : Type*}
    [NormedAddCommGroup G] [Countable G] (q : Sym2 G → unitInterval) :
    let E := fun r : ℕ => {ω | (cluster ω (0 : G)).Finite ∧
      ∃ z ∈ cluster ω 0, (r : ℝ) ≤ ‖z‖}
    Tendsto (fun r => (law q).real (E r)) atTop (𝓝 0) := by
  intro E
  have hm (r : ℕ) : MeasurableSet (E r) := measurableSet_finite_cluster_escape r
  have ha : Antitone E := by
    intro n m hnm ω hω
    exact ⟨hω.1, hω.2.imp fun z hz => ⟨hz.1, (by exact_mod_cast hnm : (n : ℝ) ≤ m).trans hz.2⟩⟩
  have hi : (⋂ r, E r) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have h (r : ℕ) := Set.mem_iInter.mp hω r
    obtain ⟨B, hB⟩ := ((h 0).1.image fun z => ‖z‖).bddAbove
    obtain ⟨r, hr⟩ := exists_nat_gt B
    obtain ⟨z, hz, hz'⟩ := (h r).2
    exact (not_le_of_gt hr) (hz'.trans (hB ⟨z, hz, rfl⟩))
  have h := tendsto_measure_iInter_atTop (μ := law q) (fun r => (hm r).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  rw [hi, measure_empty] at h
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

/-- Under almost-sure uniqueness of the infinite cluster, the probability that all
separating marks belong to one cluster tends to the corresponding density power.
Countable normed additive groups include the integer lattice with its sup norm. -/
theorem law_real_tendsto_separated_multipoint {G : Type*} [NormedAddCommGroup G] [Countable G]
    (q : Sym2 G → unitInterval) (hq : ∀ x y g : G, q s(x + g, y + g) = q s(x, y))
    (hu : ∀ᵐ ω ∂law q, ∀ u v, (cluster ω u).Infinite → (cluster ω v).Infinite → ω ∈ conn u v)
    {k : ℕ} (hk : 2 ≤ k) (x : ℕ → Fin k → G)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n => ‖x n i - x n j‖) atTop atTop) :
    Tendsto (fun n => (law q).real {ω | ∀ i j, ω ∈ conn (x n i) (x n j)}) atTop
      (𝓝 ((law q).real {ω | (cluster ω 0).Infinite} ^ k)) := by
  let μ := law q
  let θ := μ.real {ω | (cluster ω (0 : G)).Infinite}
  let C (n : ℕ) := {ω | ∀ i j, ω ∈ conn (x n i) (x n j)}
  let I (n : ℕ) := {ω | ∀ i, (cluster ω (x n i)).Infinite}
  let E (r : ℕ) := {ω | (cluster ω (0 : G)).Finite ∧
    ∃ z ∈ cluster ω 0, (r : ℝ) ≤ ‖z‖}
  have hmC (n : ℕ) : MeasurableSet (C n) := by
    have hC : C n = ⋂ i, ⋂ j, conn (x n i) (x n j) := by ext ω; simp [C]
    rw [hC]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_conn _ _
  have hmI (n : ℕ) : MeasurableSet (I n) := by
    have hI : I n = ⋂ i, {ω | (cluster ω (x n i)).Infinite} := by ext ω; simp [I]
    rw [hI]
    exact MeasurableSet.iInter fun i => measurableSet_cluster_infinite _
  have hmE (r : ℕ) : MeasurableSet (E r) := measurableSet_finite_cluster_escape r
  have hinf : Tendsto (fun n => μ.real (I n)) atTop (𝓝 (θ ^ k)) :=
    law_real_tendsto_all_infinite_clusters q hq x hsep
  have htail : Tendsto (fun r => μ.real (E r)) atTop (𝓝 0) :=
    tendsto_law_real_finite_cluster_escape q
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : j ≠ i := by simp [i, j]
  rw [Metric.tendsto_atTop] at hinf htail ⊢
  intro ε hε
  have hh : 0 < ε / 2 := by positivity
  obtain ⟨r, hr⟩ := htail (ε / 2) hh
  have hr' : μ.real (E r) < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hr r le_rfl
  obtain ⟨N, hN⟩ := hinf (ε / 2) hh
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hsep j i hij).eventually_ge_atTop (r : ℝ))
  refine ⟨max N M, fun n hn => ?_⟩
  let shift (ω : Config G) := Sym2.map (· + -x n i) '' ω
  have hp : MeasurePreserving shift μ μ := measurePreserving_image_sym2Map_add q hq _
  have hsub : ∀ᵐ ω ∂μ, ω ∈ C n ∆ I n → ω ∈ shift ⁻¹' E r := by
    filter_upwards [hu] with ω hω hhω
    have hc : ω ∈ C n ∧ ω ∉ I n := by
      rcases hhω with h | h
      · exact h
      · exact (h.2 fun a b => hω _ _ (h.1 a) (h.1 b)).elim
    have hfin : (cluster ω (x n i)).Finite := by
      rw [← Set.not_infinite]
      intro hinf'
      apply hc.2
      intro l
      rw [← (cluster_eq_iff_conn ω _ _).2 (hc.1 i l)]
      exact hinf'
    have hEq : cluster (shift ω) 0 = Equiv.addRight (-x n i) '' cluster ω (x n i) := by
      have h := cluster_image (Equiv.addRight (-x n i)) ω (x n i)
      change cluster (shift ω) (x n i + -x n i) = _ at h
      rwa [add_neg_cancel] at h
    change (cluster (shift ω) 0).Finite ∧ ∃ z ∈ cluster (shift ω) 0, (r : ℝ) ≤ ‖z‖
    rw [hEq]
    exact ⟨hfin.image _, x n j - x n i,
      ⟨x n j, hc.1 i j, by simp [sub_eq_add_neg]⟩, hM n ((le_max_right _ _).trans hn)⟩
  have hdiff : |μ.real (C n) - μ.real (I n)| ≤ μ.real (E r) := by
    refine (abs_measureReal_sub_le_measureReal_symmDiff
      (hmC n).nullMeasurableSet (hmI n).nullMeasurableSet).trans ?_
    rw [← hp.measureReal_preimage (hmE r).nullMeasurableSet]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  change dist (μ.real (C n)) (θ ^ k) < ε
  rw [Real.dist_eq]
  refine (abs_sub_le _ (μ.real (I n)) _).trans_lt ?_
  have hi' := hN n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at hi'
  linarith [hdiff.trans_lt hr', hi']

/-- If the infinite cluster has positive density, the three-point connectivity
divided by the geometric square root of the three pair probabilities tends to one.
The denominator is eventually positive. -/
theorem law_real_tendsto_separated_three_point_ratio {G : Type*}
    [NormedAddCommGroup G] [Countable G] (q : Sym2 G → unitInterval)
    (hq : ∀ x y g : G, q s(x + g, y + g) = q s(x, y))
    (hu : ∀ᵐ ω ∂law q, ∀ u v, (cluster ω u).Infinite → (cluster ω v).Infinite → ω ∈ conn u v)
    (hθ : 0 < (law q).real {ω | (cluster ω (0 : G)).Infinite}) (x : ℕ → Fin 3 → G)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n => ‖x n i - x n j‖) atTop atTop) :
    let p := fun n i j => (law q).real (conn (x n i) (x n j))
    let D := fun n => Real.sqrt (p n 0 1 * p n 0 2 * p n 1 2)
    (∀ᶠ n in atTop, 0 < D n) ∧
      Tendsto (fun n => (law q).real {ω | ∀ i j, ω ∈ conn (x n i) (x n j)} / D n)
        atTop (𝓝 1) := by
  intro p D
  let θ := (law q).real {ω | (cluster ω (0 : G)).Infinite}
  have hp (a b : Fin 3) (hab : a ≠ b) :
      Tendsto (fun n => p n a b) atTop (𝓝 (θ ^ 2)) := by
    let z (n : ℕ) (i : Fin 2) := if i = 0 then x n a else x n b
    have hs (i j : Fin 2) (hij : i ≠ j) : Tendsto (fun n => ‖z n i - z n j‖) atTop atTop := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [z] using hsep a b hab
      · simpa [z] using hsep b a hab.symm
      · exact (hij rfl).elim
    have heq (n : ℕ) : {ω | ∀ i j, ω ∈ conn (z n i) (z n j)} = conn (x n a) (x n b) := by
      ext ω
      constructor
      · intro h
        simpa [z] using h (0 : Fin 2) (1 : Fin 2)
      · intro h i j
        fin_cases i <;> fin_cases j
        · simp [z, conn_self]
        · simpa [z] using h
        · simpa [z, conn_symm (x n b) (x n a)] using h
        · simp [z, conn_self]
    simpa only [heq, p] using law_real_tendsto_separated_multipoint q hq hu le_rfl z hs
  have hprod := ((hp 0 1 (by decide)).mul (hp 0 2 (by decide))).mul (hp 1 2 (by decide))
  have hD : Tendsto D atTop (𝓝 (θ ^ 3)) := by
    have hs : Real.sqrt (θ ^ 2 * θ ^ 2 * θ ^ 2) = θ ^ 3 := by
      rw [show θ ^ 2 * θ ^ 2 * θ ^ 2 = (θ ^ 3) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg hθ.le _)]
    rw [← hs]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hprod
  have hn : θ ^ 3 ≠ 0 := pow_ne_zero _ hθ.ne'
  refine ⟨hD.eventually (lt_mem_nhds (pow_pos hθ _)), ?_⟩
  have hC : Tendsto (fun n => (law q).real {ω | ∀ i j, ω ∈ conn (x n i) (x n j)})
      atTop (𝓝 (θ ^ 3)) := law_real_tendsto_separated_multipoint q hq hu (by decide) x hsep
  have hd := hC.div hD hn
  rw [div_self hn] at hd
  exact hd

end PercLib.Percolation.Bond
