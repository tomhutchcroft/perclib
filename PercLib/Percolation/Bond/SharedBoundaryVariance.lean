/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Probability.Moments.Variance
public import PercLib.Percolation.Bond.ClusterLaw
public import PercLib.Percolation.Bond.ClusterPartition
public import PercLib.Percolation.Bond.SusceptibilityDerivative
public import PercLib.Probability.Cylinder
public import PercLib.Probability.DeterminedIndependence
public import PercLib.Probability.HarrisDecreasing
public import TauCeti.Algebra.Order.BigOperators.Ring.Multiset

/-!
# Shared-boundary bounds for truncated cluster counts

## Main results

* `law_shared_boundary_closed_eq_prod`: the finite product of shared closing probabilities.
* `one_sub_law_shared_boundary_closed_toReal_le_sum`: the shared opening union bound.
* `law_cluster_eq_mul_law_cluster_eq_of_disjoint`: the exact shared-boundary factor
  for distinct prescribed cluster sets.
* `law_cluster_eq_inter_toReal_sub_mul_le_of_disjoint`: the disjoint atom covariance bound.
* `variance_cluster_threshold_eq_sum_atoms`: the finite atom expansion of the variance.
* `variance_cluster_threshold_le_on_host`: the two bounds using oriented host edges
  and the maximum opening row sum.
* `variance_cluster_threshold_le_of_regular_transitive`: the regular transitive bound.
-/

@[expose] public section

open MeasureTheory Set PercLib.Probability

namespace PercLib.Percolation.Bond

variable {V : Type*} [Finite V]

open scoped ENNReal in
/-- The shared closing probability is a product over unordered pairs in the shared boundary.
If the profile vanishes off a host graph, pairs outside the host contribute one. -/
theorem law_shared_boundary_closed_eq_prod (q : Sym2 V → unitInterval) (C D : Finset V) :
    let F := (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).toFinset
    law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω} =
      ∏ e ∈ F, (1 - (unitInterval.toNNReal (q e) : ℝ≥0∞)) := by
  classical
  intro F
  let K : Set (Config V) := {ω | (F : Set (Sym2 V)) ⊆ ω}
  have hF (e : Sym2 V) : e ∈ F ↔ ∃ u ∈ C, ∃ v ∈ D, e = s(u, v) :=
    (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).mem_toFinset
  have hK : {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω} = compl ⁻¹' K := by
    ext ω
    constructor
    · rintro h e he
      obtain ⟨u, hu, v, hv, rfl⟩ := ((hF e).mp he)
      exact h u hu v hv
    · intro h u hu v hv
      exact h ((hF _).mpr ⟨u, hu, v, hv, rfl⟩)
  rw [hK]
  change prodBernoulli q (compl ⁻¹' K) = _
  rw [← Measure.map_apply measurable_compl (Set.toFinite K).measurableSet,
    prodBernoulli_map_compl]
  change prodBernoulli (fun e => unitInterval.symm (q e)) {ω | (F : Set (Sym2 V)) ⊆ ω} = _
  rw [prodBernoulli_subset]
  exact Finset.prod_congr rfl fun e _ => coe_toNNReal_symm_eq_one_sub _

/-- The probability that at least one shared pair opens is at most the sum of the
individual opening probabilities. -/
theorem one_sub_law_shared_boundary_closed_toReal_le_sum
    (q : Sym2 V → unitInterval) (C D : Finset V) :
    let F := (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).toFinset
    1 - (law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}).toReal ≤
      ∑ e ∈ F, (q e : ℝ) := by
  classical
  intro F
  have hprob : (law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}).toReal =
      ∏ e ∈ F, (1 - (q e : ℝ)) := by
    rw [law_shared_boundary_closed_eq_prod, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro e _
    rw [← coe_toNNReal_symm_eq_one_sub, ENNReal.coe_toReal, unitInterval.coe_toNNReal]
    rfl
  rw [hprob]
  let m := F.val.map (fun e => (q e : ℝ))
  have h₀ (t : ℝ) (ht : t ∈ m) : 0 ≤ t := by
    obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp ht
    exact (q e).2.1
  have h₁ (t : ℝ) (ht : t ∈ m) : t ≤ 1 := by
    obtain ⟨e, _, rfl⟩ := Multiset.mem_map.mp ht
    exact (q e).2.2
  change 1 - (F.val.map fun e => 1 - (q e : ℝ)).prod ≤ m.sum
  simpa only [m, Multiset.map_map, Function.comp_def] using
    Multiset.one_sub_prod_map_one_sub_le_sum h₀ h₁

/-- For two disjoint prescribed clusters, the product of the separate atom probabilities
is the joint atom probability times the probability that the shared boundary is closed. -/
theorem law_cluster_eq_mul_law_cluster_eq_of_disjoint (q : Sym2 V → unitInterval)
    (x y : V) (C D : Finset V) (hx : x ∈ C) (hy : y ∈ D) (hCD : Disjoint C D) :
    law q {ω | cluster ω x = (C : Set V)} * law q {ω | cluster ω y = (D : Set V)} =
      law q {ω | cluster ω x = (C : Set V) ∧ cluster ω y = (D : Set V)} *
        law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω} := by
  classical
  let A : Set (Config V) := {ω | cluster ω x = (C : Set V)}
  let B : Set (Config V) := {ω | cluster ω y = (D : Set V)}
  let J : Set (Config V) := {ω | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}
  let P : Set (Sym2 V) := {e | ∀ u ∈ e, u ∉ C}
  let Q : Set (Sym2 V) := {e | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}
  let P_D : Set (Sym2 V) := {e | ∃ v ∈ e, v ∈ D}
  let B' : Set (Config V) := (fun ω => ω ∩ P) ⁻¹' B
  have hd (u : V) (hu : u ∈ C) : u ∉ D := fun h => Finset.disjoint_left.mp hCD hu h
  have hA : A ⊆ J := by
    intro ω hω u hu v hv
    have hn : v ∉ C := fun h => hd v h hv
    exact ((cluster_eq_finset_iff ω x C hx).mp hω).2 u hu v hn
  have hB : B ⊆ J := by
    intro ω hω u hu v hv
    rw [Sym2.eq_swap]
    exact ((cluster_eq_finset_iff ω y D hy).mp hω).2 v hv u (hd u hu)
  have hcut (ω : Config V) (hω : ω ∈ J) : ω ∩ P_D = (ω ∩ P) ∩ P_D := by
    ext e
    constructor
    · rintro ⟨he, v, hv, hvD⟩
      refine ⟨⟨he, fun u hu huC => ?_⟩, v, hv, hvD⟩
      have hne : u ≠ v := fun h => hd u huC (h ▸ hvD)
      have heq := (Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩
      exact hω u huC v hvD (heq ▸ he)
    · rintro ⟨⟨he, _⟩, hd⟩
      exact ⟨he, hd⟩
  have hsplit : B = B' ∩ J := by
    ext ω
    have he (hJ : ω ∈ J) : ω ∈ B ↔ ω ∈ B' := by
      change ω ∈ B ↔ ω ∩ P ∈ B
      rw [cluster_eq_finset_determined y D hy ω, cluster_eq_finset_determined y D hy (ω ∩ P)]
      rw [hcut ω hJ]
    exact ⟨fun hw => ⟨(he (hB hw)).mp hw, hB hw⟩, fun ⟨hb, hj⟩ => (he hj).mpr hb⟩
  have hJm : MeasurableSet J := (Set.toFinite J).measurableSet
  have hB'm : MeasurableSet B' := (Set.toFinite B').measurableSet
  have hB'd (ω : Config V) : ω ∈ B' ↔ ω ∩ P ∈ B' := by
    change ω ∩ P ∈ B ↔ (ω ∩ P) ∩ P ∈ B
    rw [inter_assoc, inter_self]
  have hJd (ω : Config V) : ω ∈ J ↔ ω ∩ Q ∈ J := by
    change (∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω) ↔
      ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω ∩ Q
    refine forall_congr' fun u => forall_congr' fun hu => forall_congr' fun v =>
      forall_congr' fun hv => ?_
    have h : s(u, v) ∈ Q := ⟨u, hu, v, hv, rfl⟩
    simp [h]
  have hPQ : Disjoint P Q := Set.disjoint_left.mpr fun e hp ⟨u, hu, v, _, he⟩ =>
    hp u (he ▸ Sym2.mem_mk_left u v) hu
  have hBfactor : law q B = law q B' * law q J := by
    rw [hsplit]
    exact prodBernoulli_inter_of_determined_inter q P Q hPQ hB'm hJm hB'd hJd
  have hABfactor : law q (A ∩ B) = law q A * law q B' := by
    rw [hsplit, ← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans hA)]
    apply law_cluster_eq_inter q x C hx hB'm
    intro ω ω' h
    have he : ω ∩ P = ω' ∩ P := by
      ext e
      induction e using Sym2.inductionOn with
      | hf a b =>
        by_cases ha : a ∈ C
        · simp [P, Sym2.mem_iff, ha]
        by_cases hb : b ∈ C
        · simp [P, Sym2.mem_iff, hb]
        · have hP : s(a, b) ∈ P := by simp [P, Sym2.mem_iff, ha, hb]
          simp only [mem_inter_iff, hP, and_true, h a ha b hb]
    change ω ∩ P ∈ B ↔ ω' ∩ P ∈ B
    rw [he]
  change law q A * law q B = law q (A ∩ B) * law q J
  rw [hBfactor, hABfactor, mul_assoc]

/-- The covariance term for two disjoint prescribed clusters is at most the joint
atom probability times the sum of the shared opening probabilities. -/
theorem law_cluster_eq_inter_toReal_sub_mul_le_of_disjoint (q : Sym2 V → unitInterval)
    (x y : V) (C D : Finset V) (hx : x ∈ C) (hy : y ∈ D) (hCD : Disjoint C D) :
    let F := (Set.toFinite {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ D, e = s(u, v)}).toFinset
    let joint := (law q {ω | cluster ω x = (C : Set V) ∧
      cluster ω y = (D : Set V)}).toReal
    joint - (law q {ω | cluster ω x = (C : Set V)}).toReal *
        (law q {ω | cluster ω y = (D : Set V)}).toReal ≤
      joint * ∑ e ∈ F, (q e : ℝ) := by
  intro F joint
  have he := congrArg ENNReal.toReal
    (law_cluster_eq_mul_law_cluster_eq_of_disjoint q x y C D hx hy hCD)
  simp only [ENNReal.toReal_mul] at he
  rw [he]
  calc
    _ = joint * (1 - (law q {ω : Config V | ∀ u ∈ C, ∀ v ∈ D, s(u, v) ∉ ω}).toReal) := by
      dsimp only [joint]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_sub_law_shared_boundary_closed_toReal_le_sum q C D) ENNReal.toReal_nonneg

omit [Finite V] in
open scoped ENNReal in
private theorem rowSum_toReal_eq_sum_off_diag [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (u : V) :
    (rowSum (fun e => unitInterval.toENNReal (q e)) u).toReal =
      ∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ) := by
  rw [rowSum_toENNReal, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  simp only [ite_true, zero_add]
  rw [ENNReal.toReal_sum (fun v _ => by split <;> simp)]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hv), ENNReal.coe_toReal, unitInterval.coe_toNNReal]

open scoped ENNReal in
/-- The shared-boundary correction plus the truncated susceptibility is bounded by
`(1 + D * s)` times the total truncated susceptibility when `D` bounds every off-diagonal
row. For profiles supported on a host graph, the double sum counts its edges in both
orientations. -/
theorem truncated_cluster_edge_sum_le_of_rowSum [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (s D : ℝ) (hs : 0 ≤ s)
    (hD : ∀ u, (rowSum (fun e => unitInterval.toENNReal (q e)) u).toReal ≤ D) :
    let χ := fun u => ∫ ω, if ((cluster ω u).ncard : ℝ) < s then ((cluster ω u).ncard : ℝ)
      else 0 ∂law q
    let H := fun u v => ∫ ω, if ((cluster ω u).ncard : ℝ) < s ∧
        ((cluster ω v).ncard : ℝ) < s ∧ cluster ω u ≠ cluster ω v
      then ((cluster ω u).ncard : ℝ) * (cluster ω v).ncard else 0 ∂law q
    (∑ u, χ u) + (∑ u, ∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ) * H u v) ≤
      (1 + D * s) * ∑ u, χ u := by
  intro χ H
  classical
  have hInt (f : Config V → ℝ) : Integrable f (law q) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hχ (u : V) : 0 ≤ χ u := integral_nonneg fun ω => by
    change 0 ≤ (if ((cluster ω u).ncard : ℝ) < s then ((cluster ω u).ncard : ℝ) else 0)
    split <;> positivity
  have hpair (u v : V) : H u v ≤ s * χ u := by
    dsimp only [H, χ]
    rw [← integral_const_mul]
    apply integral_mono (hInt _) (hInt _)
    intro ω
    by_cases hu : ((cluster ω u).ncard : ℝ) < s
    · simp only [hu, ite_true, true_and]
      split
      · next hv =>
          rw [mul_comm s]
          exact mul_le_mul_of_nonneg_left hv.1.le (by positivity)
      · exact mul_nonneg hs (by positivity)
    · simp [hu]
  have hsum : (∑ u, ∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ) * H u v) ≤
      D * s * ∑ u, χ u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc
      _ ≤ ∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ) * (s * χ u) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpair u v) (q s(u, v)).2.1
      _ = (∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ)) * (s * χ u) := by
        rw [Finset.sum_mul]
      _ ≤ _ := by
        rw [← rowSum_toReal_eq_sum_off_diag, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hD u) (mul_nonneg hs (hχ u))
  rw [add_mul, one_mul]
  exact add_le_add le_rfl hsum

/-- Expanding the variance of the threshold count over the exact cluster atoms of size
strictly below the threshold. -/
theorem variance_cluster_threshold_eq_sum_atoms [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (s : ℝ) :
    let small := Finset.univ.filter (fun C : Finset V => (C.card : ℝ) < s)
    let E := fun (u : V) (C : Finset V) => {ω : Config V | cluster ω u = (C : Set V)}
    ProbabilityTheory.variance
      (fun ω => ∑ u : V, if s ≤ ((cluster ω u).ncard : ℝ) then (1 : ℝ) else 0) (law q) =
      ∑ u : V, ∑ v : V, ∑ C ∈ small, ∑ D ∈ small,
        ((law q (E u C ∩ E v D)).toReal -
          (law q (E u C)).toReal * (law q (E v D)).toReal) := by
  classical
  intro small E
  let I := fun (u : V) (ω : Config V) => if ((cluster ω u).ncard : ℝ) < s then (1 : ℝ) else 0
  let J := fun (u : V) (C : Finset V) => (E u C).indicator (fun _ => (1 : ℝ))
  have hLp (f : Config V → ℝ) : MemLp f 2 (law q) :=
    (SimpleFunc.ofFinite f).memLp_of_isFiniteMeasure _ _
  have hcomp :
      (fun ω : Config V => ∑ u : V, if s ≤ ((cluster ω u).ncard : ℝ) then (1 : ℝ) else 0) =
        fun ω => (Fintype.card V : ℝ) - ∑ u, I u ω := by
    funext ω
    calc
      _ = ∑ u, (1 - I u ω) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : ((cluster ω u).ncard : ℝ) < s
        · simp [I, h, not_le.mpr h]
        · simp [I, h, le_of_not_gt h]
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hI (u : V) (ω : Config V) : I u ω = ∑ C ∈ small, J u C ω := by
    let Cω := (Set.toFinite (cluster ω u)).toFinset
    have hC : (Cω : Set V) = cluster ω u := (Set.toFinite (cluster ω u)).coe_toFinset
    have hcard : Cω.card = (cluster ω u).ncard := by rw [← hC, Set.ncard_coe_finset]
    have he (C : Finset V) : ω ∈ E u C ↔ C = Cω := by
      change cluster ω u = (C : Set V) ↔ C = Cω
      rw [← hC, eq_comm (a := (Cω : Set V)), Finset.coe_inj]
    by_cases h : Cω ∈ small
    · have hlt : ((cluster ω u).ncard : ℝ) < s := by
        simpa only [small, Finset.mem_filter, Finset.mem_univ, true_and, hcard] using h
      rw [Finset.sum_eq_single_of_mem Cω h]
      · simp only [I, hlt, ite_true, J, indicator_of_mem ((he _).mpr rfl)]
      · intro C _ hne
        exact indicator_of_notMem (fun hmem => hne ((he _).mp hmem)) _
    · have hn : ¬ ((cluster ω u).ncard : ℝ) < s := by
        simpa only [small, Finset.mem_filter, Finset.mem_univ, true_and, hcard] using h
      simp only [I, hn, ite_false]
      symm
      refine Finset.sum_eq_zero fun C hCmem => ?_
      exact indicator_of_notMem (fun hw => h (((he _).mp hw) ▸ hCmem)) _
  have hJ (u v : V) (C D : Finset V) :
      (fun ω => J u C ω * J v D ω) = (E u C ∩ E v D).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h1 : ω ∈ E u C <;> by_cases h2 : ω ∈ E v D <;> simp [J, h1, h2]
  have hμ (S : Set (Config V)) :
      ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂law q = (law q S).toReal :=
    integral_indicator_one (Set.toFinite S).measurableSet
  rw [hcomp, ProbabilityTheory.variance_const_sub (hLp _).aestronglyMeasurable,
    ← ProbabilityTheory.covariance_self (hLp _).aemeasurable,
    ProbabilityTheory.covariance_fun_sum_fun_sum (fun u => hLp (I u)) (fun v => hLp (I v))]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [show I u = _ from funext (hI u), show I v = _ from funext (hI v),
    ProbabilityTheory.covariance_fun_sum_fun_sum' (fun C _ => hLp (J u C))
      (fun D _ => hLp (J v D))]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [ProbabilityTheory.covariance_eq_sub (hLp _) (hLp _)]
  change (∫ ω, J u C ω * J v D ω ∂law q) -
    (∫ ω, J u C ω ∂law q) * (∫ ω, J v D ω ∂law q) = _
  rw [hJ, hμ, hμ, hμ]

open Classical in
/-- The contribution of a prescribed pair of cluster atoms to the variance sum is
bounded by its joint probability times one for equal carriers, or times the total
opening weight of their shared pairs for distinct carriers. -/
theorem law_cluster_atom_covariance_le (q : Sym2 V → unitInterval)
    (u v : V) (C D : Finset V) :
    let F := (Set.toFinite {e : Sym2 V | ∃ a ∈ C, ∃ b ∈ D, e = s(a, b)}).toFinset
    let joint := (law q {ω | cluster ω u = (C : Set V) ∧
      cluster ω v = (D : Set V)}).toReal
    joint - (law q {ω | cluster ω u = (C : Set V)}).toReal *
        (law q {ω | cluster ω v = (D : Set V)}).toReal ≤
      joint * (if C = D then 1 else ∑ e ∈ F, (q e : ℝ)) := by
  classical
  intro F joint
  by_cases heq : C = D
  · simp only [heq, ite_true, mul_one]
    exact sub_le_self _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rw [ite_eq_right heq]
  by_cases hd : Disjoint C D ∧ u ∈ C ∧ v ∈ D
  · exact law_cluster_eq_inter_toReal_sub_mul_le_of_disjoint q u v C D hd.2.1 hd.2.2 hd.1
  have hj : {ω : Config V | cluster ω u = (C : Set V) ∧ cluster ω v = (D : Set V)} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hω
    obtain ⟨hC, hD⟩ := hω
    apply hd
    have hd' : Disjoint (cluster ω u) (cluster ω v) :=
      (cluster_eq_or_disjoint ω u v).resolve_left (fun h =>
        heq (Finset.coe_inj.mp (hC.symm.trans (h.trans hD))))
    refine ⟨?_, ?_, ?_⟩
    · rw [hC, hD] at hd'
      exact Finset.disjoint_left.mpr fun a ha hb => Set.disjoint_left.mp hd' ha hb
    · change u ∈ (C : Set V)
      rw [← hC]
      exact SimpleGraph.Reachable.refl u
    · change v ∈ (D : Set V)
      rw [← hD]
      exact SimpleGraph.Reachable.refl v
  have h0 : joint = 0 := by simp [joint, hj]
  rw [h0, zero_mul, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- After the atom expansion, each equal-carrier term is bounded by its joint mass, and
each distinct-carrier term by its joint mass times its shared opening weight. -/
theorem variance_cluster_threshold_le_integral_shared_weight [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (s : ℝ) :
    let K := fun (ω : Config V) (u : V) => (Set.toFinite (cluster ω u)).toFinset
    let W := fun (C D : Finset V) => if C = D then (1 : ℝ) else
      ∑ e ∈ (Set.toFinite {e : Sym2 V | ∃ a ∈ C, ∃ b ∈ D, e = s(a, b)}).toFinset, (q e : ℝ)
    ProbabilityTheory.variance
      (fun ω => ∑ u : V, if s ≤ ((cluster ω u).ncard : ℝ) then (1 : ℝ) else 0) (law q) ≤
      ∫ ω, ∑ u : V, ∑ v : V,
        if ((K ω u).card : ℝ) < s ∧ ((K ω v).card : ℝ) < s then W (K ω u) (K ω v) else 0
        ∂law q := by
  classical
  intro K W
  let small := Finset.univ.filter (fun C : Finset V => (C.card : ℝ) < s)
  let E := fun (u : V) (C : Finset V) => {ω : Config V | cluster ω u = (C : Set V)}
  have he (ω : Config V) (u : V) (C : Finset V) : ω ∈ E u C ↔ C = K ω u := by
    change cluster ω u = (C : Set V) ↔ C = K ω u
    have h : (K ω u : Set V) = cluster ω u := (Set.toFinite (cluster ω u)).coe_toFinset
    rw [← h, eq_comm (a := (K ω u : Set V)), Finset.coe_inj]
  have hi (f : Config V → ℝ) : Integrable f (law q) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  rw [variance_cluster_threshold_eq_sum_atoms]
  calc
    _ ≤ ∑ u : V, ∑ v : V, ∑ C ∈ small, ∑ D ∈ small,
        (law q (E u C ∩ E v D)).toReal * W C D := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro C _
      apply Finset.sum_le_sum
      intro D _
      convert law_cluster_atom_covariance_le q u v C D using 1 <;>
        first
        | rfl
        | by_cases h : C = D <;> simp only [W, h, ite_true, ite_false] <;> rfl
    _ = _ := by
      rw [integral_finsetSum _ (fun _ _ => hi _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_finsetSum _ (fun _ _ => hi _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hI (C D : Finset V) :
          (law q (E u C ∩ E v D)).toReal * W C D =
            ∫ ω, (E u C ∩ E v D).indicator (fun _ => W C D) ω ∂law q := by
        rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul]
        rfl
      have hI' (C : Finset V) :
          (∑ D ∈ small, ∫ ω, (E u C ∩ E v D).indicator (fun _ => W C D) ω ∂law q) =
            ∫ ω, ∑ D ∈ small, (E u C ∩ E v D).indicator (fun _ => W C D) ω ∂law q :=
        (integral_finsetSum _ (fun _ _ => hi _)).symm
      simp_rw [hI, hI']
      rw [← integral_finsetSum _ (fun _ _ => hi _)]
      apply integral_congr_ae
      filter_upwards with ω
      have hcollapse : (∑ C ∈ small, ∑ D ∈ small,
          (E u C ∩ E v D).indicator (fun _ => W C D) ω) =
          ∑ C ∈ small, if C = K ω u then
            (if K ω v ∈ small then W C (K ω v) else 0) else 0 := by
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases hC : C = K ω u
        · simp only [Set.indicator_apply, mem_inter_iff, he, hC, true_and, ite_true]
          rw [Finset.sum_ite_eq']
        · simp [he, hC]
      rw [hcollapse, Finset.sum_ite_eq']
      by_cases hu : ((K ω u).card : ℝ) < s <;>
        by_cases hv : ((K ω v).card : ℝ) < s <;> simp [small, hu, hv]

/-- With two disjoint carriers, each unordered shared pair is listed once by orienting
it from the first carrier to the second. -/
theorem sum_shared_pairs_eq_sum_product [DecidableEq V] (q : Sym2 V → unitInterval)
    (C D : Finset V) (hd : Disjoint C D) :
    (∑ e ∈ (Set.toFinite {e : Sym2 V | ∃ a ∈ C, ∃ b ∈ D, e = s(a, b)}).toFinset,
      (q e : ℝ)) = ∑ a ∈ C, ∑ b ∈ D, (q s(a, b) : ℝ) := by
  classical
  let F := (Set.toFinite {e : Sym2 V | ∃ a ∈ C, ∃ b ∈ D, e = s(a, b)}).toFinset
  let mk := fun p : V × V => s(p.1, p.2)
  have hF : F = (C ×ˢ D).image mk := by
    ext e
    rw [(Set.toFinite {e : Sym2 V | ∃ a ∈ C, ∃ b ∈ D, e = s(a, b)}).mem_toFinset,
      Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, h.symm⟩
    · rintro ⟨⟨a, b⟩, h, he⟩
      exact ⟨a, (Finset.mem_product.mp h).1, b, (Finset.mem_product.mp h).2, he.symm⟩
  change (∑ e ∈ F, (q e : ℝ)) = _
  rw [hF, Finset.sum_image, Finset.sum_product]
  intro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  change s(a, b) = s(c, d) at he
  rcases Sym2.eq_iff.mp he with ⟨hac, hbd⟩ | ⟨had, _⟩
  · exact Prod.ext hac hbd
  · exact False.elim (Finset.disjoint_left.mp hd (Finset.mem_product.mp hab).1
      (had ▸ (Finset.mem_product.mp hcd).2))

private theorem sum_cluster_shared_weights_eq [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (s : ℝ) (ω : Config V) :
    let K := fun u => (Set.toFinite (cluster ω u)).toFinset
    let small := fun u => ((K u).card : ℝ) < s
    let W := fun (C D : Finset V) => if C = D then (1 : ℝ) else
      ∑ e ∈ (Set.toFinite {e : Sym2 V | ∃ a ∈ C, ∃ b ∈ D, e = s(a, b)}).toFinset, (q e : ℝ)
    (∑ u : V, ∑ v : V, if small u ∧ small v then W (K u) (K v) else 0) =
      (∑ u : V, if small u then ((K u).card : ℝ) else 0) +
      ∑ a : V, ∑ b ∈ Finset.univ.erase a, (q s(a, b) : ℝ) *
        (if small a ∧ small b ∧ K a ≠ K b then ((K a).card : ℝ) * (K b).card else 0) := by
  classical
  intro K small W
  let different := fun u v => small u ∧ small v ∧ K u ≠ K v
  have hK (u : V) : (K u : Set V) = cluster ω u := (Set.toFinite _).coe_toFinset
  have hmem (u v : V) : v ∈ K u ↔ K u = K v := by
    change v ∈ (K u : Set V) ↔ K u = K v
    rw [hK, mem_cluster_iff, ← cluster_eq_iff_conn, ← hK u, ← hK v,
      Finset.coe_inj]
  have hsplit (u v : V) :
      (if small u ∧ small v then W (K u) (K v) else 0) =
        (if small u ∧ v ∈ K u then 1 else 0) +
          if different u v then ∑ a ∈ K u, ∑ b ∈ K v, (q s(a, b) : ℝ) else 0 := by
    by_cases he : K u = K v
    · have hs : small v ↔ small u := by simp [small, he]
      simp [W, different, he, hs, (hmem v v).mpr rfl]
    · have hd : Disjoint (K u) (K v) := by
        have hd' := (cluster_eq_or_disjoint ω u v).resolve_left (fun h =>
          he (Finset.coe_inj.mp ((hK u).trans (h.trans (hK v).symm))))
        apply Finset.disjoint_left.mpr
        intro a ha hb
        rw [← hK u, ← hK v] at hd'
        exact Set.disjoint_left.mp hd' ha hb
      rw [show W (K u) (K v) = ∑ a ∈ K u, ∑ b ∈ K v, (q s(a, b) : ℝ) by
        rw [show W (K u) (K v) = if K u = K v then 1 else _ from rfl, ite_eq_right he]
        exact sum_shared_pairs_eq_sum_product q _ _ hd]
      simp [different, he, (hmem u v).not.mpr he]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : small u
    · simp [h, Finset.sum_ite_mem]
    · simp [h]
  let f := fun u v a b => if a ∈ K u ∧ b ∈ K v ∧ different u v then
    (q s(a, b) : ℝ) else 0
  have hfour (u v : V) :
      (if different u v then ∑ a ∈ K u, ∑ b ∈ K v, (q s(a, b) : ℝ) else 0) =
        ∑ a : V, ∑ b : V, f u v a b := by
    by_cases h : different u v
    · simp only [h, ite_true, f, and_true]
      symm
      calc
        _ = ∑ a : V, if a ∈ K u then ∑ b ∈ K v, (q s(a, b) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ K u <;> simp [ha, Finset.sum_ite_mem]
        _ = _ := by simp [Finset.sum_ite_mem]
    · simp [f, h]
  simp_rw [hfour]
  have hswap : (∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V, f u v a b) =
      ∑ a : V, ∑ b : V, ∑ u : V, ∑ v : V, f u v a b := by
    calc
      _ = ∑ u : V, ∑ a : V, ∑ b : V, ∑ v : V, f u v a b := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hf (u v b : V) : f u v a b =
      if u ∈ K a ∧ v ∈ K b ∧ different a b then (q s(a, b) : ℝ) else 0 := by
    have ha : a ∈ K u ↔ u ∈ K a := by rw [hmem, hmem, eq_comm]
    have hb : b ∈ K v ↔ v ∈ K b := by rw [hmem, hmem, eq_comm]
    by_cases hau : u ∈ K a <;> by_cases hbv : v ∈ K b
    · have he : K u = K a := (hmem a u).1 hau |>.symm
      have he' : K v = K b := (hmem b v).1 hbv |>.symm
      simp [f, different, small, he, he', hau, hbv, (hmem a a).mpr rfl, (hmem b b).mpr rfl]
    · simp [f, ha, hb, hau, hbv]
    · simp [f, ha, hb, hau, hbv]
    · simp [f, ha, hb, hau, hbv]
  have hcount (b : V) : (∑ u : V, ∑ v : V, f u v a b) =
      (q s(a, b) : ℝ) * (if different a b then ((K a).card : ℝ) * (K b).card else 0) := by
    simp_rw [hf]
    by_cases h : different a b
    · simp only [h, and_true, ite_true]
      calc
        _ = ∑ u : V, if u ∈ K a then ∑ v ∈ K b, (q s(a, b) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ K a <;> simp [hu, Finset.sum_ite_mem]
        _ = _ := by
          simp [Finset.sum_ite_mem, nsmul_eq_mul]
          ring
    · simp [h]
  simp_rw [hcount]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp [different]

/-- The variance of the number of vertices at or above the threshold is bounded by
the total truncated susceptibility plus the oriented shared-edge correction. The edge
sum excludes loops. A profile supported on a host graph gives its oriented-edge sum. -/
theorem variance_cluster_threshold_le_shared_boundary [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (s : ℝ) :
    let χ := fun u => ∫ ω, if ((cluster ω u).ncard : ℝ) < s
      then ((cluster ω u).ncard : ℝ) else 0 ∂law q
    let H := fun u v => ∫ ω, if ((cluster ω u).ncard : ℝ) < s ∧
        ((cluster ω v).ncard : ℝ) < s ∧ cluster ω u ≠ cluster ω v
      then ((cluster ω u).ncard : ℝ) * (cluster ω v).ncard else 0 ∂law q
    ProbabilityTheory.variance
      (fun ω => ∑ u : V, if s ≤ ((cluster ω u).ncard : ℝ) then (1 : ℝ) else 0) (law q) ≤
      (∑ u, χ u) + ∑ u, ∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ) * H u v := by
  classical
  intro χ H
  have hi (f : Config V → ℝ) : Integrable f (law q) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  have hcard (ω : Config V) (u : V) :
      (Set.toFinite (cluster ω u)).toFinset.card = (cluster ω u).ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have hne (ω : Config V) (u v : V) :
      (Set.toFinite (cluster ω u)).toFinset ≠ (Set.toFinite (cluster ω v)).toFinset ↔
        cluster ω u ≠ cluster ω v := by
    apply not_congr
    rw [← Finset.coe_inj, (Set.toFinite (cluster ω u)).coe_toFinset,
      (Set.toFinite (cluster ω v)).coe_toFinset]
  refine (variance_cluster_threshold_le_integral_shared_weight q s).trans_eq ?_
  simp_rw [sum_cluster_shared_weights_eq, hcard, hne]
  rw [integral_add (hi _) (hi _)]
  congr 1
  · exact integral_finsetSum _ (fun _ _ => hi _)
  · rw [integral_finsetSum _ (fun _ _ => hi _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ (fun _ _ => hi _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact integral_const_mul _ _

open scoped ENNReal in
/-- The variance is at most `(1 + D * s)` times the total truncated susceptibility,
where `D` is an upper bound on the off-diagonal opening weight in every row. -/
theorem variance_cluster_threshold_le_of_rowSum [Fintype V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (s D : ℝ) (hs : 0 ≤ s)
    (hD : ∀ u, (rowSum (fun e => unitInterval.toENNReal (q e)) u).toReal ≤ D) :
    let χ := fun u => ∫ ω, if ((cluster ω u).ncard : ℝ) < s
      then ((cluster ω u).ncard : ℝ) else 0 ∂law q
    ProbabilityTheory.variance
      (fun ω => ∑ u : V, if s ≤ ((cluster ω u).ncard : ℝ) then (1 : ℝ) else 0) (law q) ≤
      (1 + D * s) * ∑ u, χ u :=
  (variance_cluster_threshold_le_shared_boundary q s).trans
    (truncated_cluster_edge_sum_le_of_rowSum q s D hs hD)

open Classical in
/-- For a profile supported on a nonempty finite host, the intermediate bound
sums over oriented host edges. The last bound uses the maximum weighted degree. -/
theorem variance_cluster_threshold_le_on_host [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : Sym2 V → unitInterval)
    (hq : ∀ e ∉ G.edgeSet, q e = 0) (s : ℝ) (hs : 0 ≤ s) :
    let D := Finset.univ.sup' Finset.univ_nonempty
      (fun u => ∑ v ∈ G.neighborFinset u, (q s(u, v) : ℝ))
    let χ := fun u => ∫ ω, if ((cluster ω u).ncard : ℝ) < s
      then ((cluster ω u).ncard : ℝ) else 0 ∂law q
    let H := fun u v => ∫ ω, if ((cluster ω u).ncard : ℝ) < s ∧
        ((cluster ω v).ncard : ℝ) < s ∧ cluster ω u ≠ cluster ω v
      then ((cluster ω u).ncard : ℝ) * (cluster ω v).ncard else 0 ∂law q
    let B := (∑ u, χ u) + ∑ u, ∑ v ∈ G.neighborFinset u, (q s(u, v) : ℝ) * H u v
    ProbabilityTheory.variance
      (fun ω => ∑ u : V, if s ≤ ((cluster ω u).ncard : ℝ) then (1 : ℝ) else 0) (law q) ≤ B ∧
      B ≤ (1 + D * s) * ∑ u, χ u := by
  classical
  intro D χ H B
  have hsum (u : V) (f : V → ℝ) :
      (∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ) * f v) =
        ∑ v ∈ G.neighborFinset u, (q s(u, v) : ℝ) * f v := by
    symm
    apply Finset.sum_subset
    · intro v hv
      exact Finset.mem_erase.mpr ⟨(G.mem_neighborFinset _ _ |>.mp hv).ne.symm, Finset.mem_univ _⟩
    · intro v _ hv
      rw [hq _ (by simpa only [SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_neighborFinset] using hv)]
      simp
  have hD (u : V) : (rowSum (fun e => unitInterval.toENNReal (q e)) u).toReal ≤ D := by
    calc
      _ = ∑ v ∈ Finset.univ.erase u, (q s(u, v) : ℝ) := rowSum_toReal_eq_sum_off_diag q u
      _ = ∑ v ∈ G.neighborFinset u, (q s(u, v) : ℝ) := by
        simpa only [mul_one] using hsum u (fun _ => 1)
      _ ≤ D := Finset.le_sup' (fun x => ∑ v ∈ G.neighborFinset x, (q s(x, v) : ℝ))
        (Finset.mem_univ u)
  have hB : B = (∑ u, χ u) + ∑ u, ∑ v ∈ Finset.univ.erase u,
      (q s(u, v) : ℝ) * H u v := by
    simp only [B, hsum]
  rw [hB]
  exact ⟨variance_cluster_threshold_le_shared_boundary q s,
    truncated_cluster_edge_sum_le_of_rowSum q s D hs hD⟩

open Classical in
open scoped ENNReal in
/-- On a finite vertex-transitive regular host, the truncated susceptibility is
the same at every root and the row sum is the common degree times the opening
probability. -/
theorem variance_cluster_threshold_le_of_regular_transitive [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hreg : ∀ u, G.degree u = m)
    (o : V) (htrans : ∀ u, ∃ σ : G ≃g G, σ u = o) (p : unitInterval) (s : ℝ) (hs : 0 ≤ s) :
    let q := fun e => if e ∈ G.edgeSet then p else 0
    let χ := ∫ ω, if ((cluster ω o).ncard : ℝ) < s
      then ((cluster ω o).ncard : ℝ) else 0 ∂law q
    ProbabilityTheory.variance
      (fun ω => ∑ u : V, if s ≤ ((cluster ω u).ncard : ℝ) then (1 : ℝ) else 0) (law q) ≤
      (1 + (m : ℝ) * (p : ℝ) * s) * Fintype.card V * χ := by
  classical
  intro q χ
  have hrow (u : V) : rowSum (fun e => unitInterval.toENNReal (q e)) u =
      (m : ℝ≥0∞) * unitInterval.toENNReal p := by
    rw [rowSum_toENNReal, tsum_fintype]
    calc
      _ = ∑ v, if v ∈ G.neighborFinset u then unitInterval.toENNReal p else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : G.Adj u v
        · have hn : v ≠ u := h.ne.symm
          simp only [hn, ite_false, SimpleGraph.mem_neighborFinset, h, ite_true, q,
            SimpleGraph.mem_edgeSet]
          rfl
        · by_cases huv : v = u <;> simp [huv, h, q]
      _ = _ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          G.card_neighborFinset_eq_degree, hreg, nsmul_eq_mul]
  have hD (u : V) : (rowSum (fun e => unitInterval.toENNReal (q e)) u).toReal ≤
      (m : ℝ) * (p : ℝ) := by
    rw [hrow, ENNReal.toReal_mul]
    simp
  let T := fun u (ω : Config V) =>
    if ((cluster ω u).ncard : ℝ) < s then ((cluster ω u).ncard : ℝ) else 0
  have hχ (u : V) : ∫ ω, T u ω ∂law q = χ := by
    obtain ⟨σ, hσ⟩ := htrans u
    have hp (e : Sym2 V) : q (Sym2.map σ.toEquiv e) = q e := by
      have he : Sym2.map σ.toEquiv e ∈ G.edgeSet ↔ e ∈ G.edgeSet :=
        σ.map_mem_edgeSet_iff
      simp only [q, he]
    have hmap := law_map_image_of_invariant σ.toEquiv hp
    calc
      _ = ∫ ω, T o (Sym2.map σ.toEquiv '' ω) ∂law q := by
        apply integral_congr_ae
        filter_upwards with ω
        have he : (cluster (Sym2.map σ.toEquiv '' ω) o).ncard = (cluster ω u).ncard := by
          have hroot : σ.toEquiv u = o := hσ
          rw [← hroot, cluster_image σ.toEquiv, Set.ncard_image_of_injective _ σ.toEquiv.injective]
        simp only [T, he]
      _ = ∫ ω, T o ω ∂(law q).map (fun ω => Sym2.map σ.toEquiv '' ω) := by
        exact (integral_map (measurable_image_sym2Map σ.toEquiv).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable).symm
      _ = χ := by rw [hmap]
  calc
    _ ≤ (1 + (m : ℝ) * (p : ℝ) * s) * ∑ u, ∫ ω, T u ω ∂law q :=
      variance_cluster_threshold_le_of_rowSum q s _ hs hD
    _ = _ := by simp_rw [hχ]; simp [nsmul_eq_mul, mul_assoc]

end PercLib.Percolation.Bond
