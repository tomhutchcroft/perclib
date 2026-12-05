/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.IndependentLayer.Ghost
public import PercLib.Percolation.Bond.Susceptibility
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Moments.Covariance

/-!
# Covariances for independent ghost marks

## Main results

* `covariance_bond_event_ghost_eq` integrates the independent marks out of a ghost hit.
* `covariance_cluster_size_ghost_ge` bounds the covariance above a size threshold.
* `covariance_bond_event_mark_eq_zero` gives independence at the level of covariance
  between a bond event and a single ghost mark.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PercLib.Probability
open scoped ENNReal ProbabilityTheory unitInterval

namespace PercLib.Percolation.Bond

private theorem mark_hit_real {V : Type*} [Finite V] (p : unitInterval) (h : ℝ)
    (hp : (p : ℝ) = 1 - Real.exp (-h)) (K : Set V) :
    (prodBernoulli (fun _ : V => p)).real {g | (K ∩ g).Nonempty} =
      1 - Real.exp (-h * (K.ncard : ℝ)) := by
  classical
  have hK : K.Finite := Set.toFinite K
  let F := hK.toFinset
  have hF : (F : Set V) = K := hK.coe_toFinset
  have hcard : F.card = K.ncard := (Set.ncard_eq_toFinset_card K hK).symm
  have hsymm : (σ p : ℝ) = Real.exp (-h) := by rw [unitInterval.coe_symm_eq, hp]; ring
  have hcompl : {g : Set V | (K ∩ g).Nonempty} =
      {g : Set V | K ∩ g = ∅}ᶜ := by ext g; simp [Set.nonempty_iff_ne_empty]
  have hmiss : MeasurableSet {g : Set V | K ∩ g = ∅} := by
    have hm := (measurableSet_inter_nonempty K).compl
    rwa [hcompl, compl_compl] at hm
  rw [hcompl, measureReal_compl hmiss, probReal_univ]
  congr 1
  change (prodBernoulli (fun _ : V => p) {g | K ∩ g = ∅}).toReal = _
  rw [← hF, prodBernoulli_finset_inter_eq_empty hsymm, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_nat_mul, hcard]
  rw [hF]
  congr 1
  ring

private theorem integral_bond_event_mul_ghost {V : Type*} [Finite V]
    (q : Sym2 V → unitInterval) (p : unitInterval) (h : ℝ)
    (hp : (p : ℝ) = 1 - Real.exp (-h)) (o : V) {A : Set (Config V)}
    (hA : MeasurableSet A) :
    (∫ η, A.indicator (fun _ => (1 : ℝ)) η.1 *
      {η : Config V × Set V | (cluster η.1 o ∩ η.2).Nonempty}.indicator
        (fun _ => (1 : ℝ)) η ∂(law q).prod (prodBernoulli fun _ : V => p)) =
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω *
        (1 - Real.exp (-h * ((cluster ω o).ncard : ℝ))) ∂law q := by
  let μ := law q
  let ν := prodBernoulli (fun _ : V => p)
  let B : Set (Config V × Set V) := {η | (cluster η.1 o ∩ η.2).Nonempty}
  have hB : MeasurableSet B :=
    measurableSet_prod_inter_nonempty (K := fun ω : Config V => cluster ω o)
      (fun v => measurableSet_conn o v)
  have hAp : MeasurableSet (Prod.fst ⁻¹' A : Set (Config V × Set V)) :=
    measurable_fst hA
  have hfun : (fun η : Config V × Set V =>
      A.indicator (fun _ => (1 : ℝ)) η.1 * B.indicator (fun _ => 1) η) =
      (Prod.fst ⁻¹' A ∩ B).indicator (fun _ => (1 : ℝ)) := by
    ext η
    by_cases ha : η.1 ∈ A <;> by_cases hb : η ∈ B <;> simp [ha, hb]
  have hint : Integrable (fun η : Config V × Set V =>
      A.indicator (fun _ => (1 : ℝ)) η.1 * B.indicator (fun _ => 1) η) (μ.prod ν) := by
    rw [hfun]
    exact (integrable_const (1 : ℝ)).indicator (hAp.inter hB)
  change (∫ η, A.indicator (fun _ => (1 : ℝ)) η.1 * B.indicator (fun _ => 1) η ∂μ.prod ν) = _
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards with ω
  have hslice : (fun g : Set V => B.indicator (fun _ => (1 : ℝ)) (ω, g)) =
      {g : Set V | (cluster ω o ∩ g).Nonempty}.indicator (fun _ => 1) := by
    ext g
    rfl
  rw [integral_const_mul, hslice]
  congr 1
  calc
    _ = ν.real {g | (cluster ω o ∩ g).Nonempty} :=
      integral_indicator_one (measurableSet_inter_nonempty (cluster ω o))
    _ = _ := mark_hit_real p h hp (cluster ω o)

private theorem measurable_cluster_ghost_mean {V : Type*} [Countable V] (o : V) (h : ℝ) :
    Measurable fun ω : Config V => 1 - Real.exp (-h * ((cluster ω o).ncard : ℝ)) :=
  measurable_const.sub (Real.measurable_exp.comp
    (measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_ncard.comp (measurable_cluster o)))))

private theorem memLp_cluster_ghost_mean {V : Type*} [Countable V]
    (μ : Measure (Config V)) [IsFiniteMeasure μ] (o : V) {h : ℝ} (hh : 0 ≤ h) :
    MemLp (fun ω => 1 - Real.exp (-h * ((cluster ω o).ncard : ℝ))) 2 μ := by
  apply MemLp.of_bound (measurable_cluster_ghost_mean o h).aestronglyMeasurable 1
  filter_upwards with ω
  have hexp : Real.exp (-h * ((cluster ω o).ncard : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (by positivity))
  change ‖1 - Real.exp (-h * ((cluster ω o).ncard : ℝ))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hexp)]
  exact sub_le_self _ (Real.exp_pos _).le

/-- The covariance of a bond event with a ghost hit is the covariance with the
conditional mean of its hit indicator. -/
theorem covariance_bond_event_ghost_eq {V : Type*} [Finite V]
    (q : Sym2 V → unitInterval) (p : unitInterval) {h : ℝ} (hh : 0 ≤ h)
    (hp : (p : ℝ) = 1 - Real.exp (-h)) (o : V) {A : Set (Config V)} (hA : MeasurableSet A) :
    cov[fun η : Config V × Set V => A.indicator (fun _ => (1 : ℝ)) η.1,
      {η : Config V × Set V | (cluster η.1 o ∩ η.2).Nonempty}.indicator (fun _ => 1);
      (law q).prod (prodBernoulli fun _ : V => p)] =
      cov[A.indicator (fun _ => (1 : ℝ)),
        fun ω => 1 - Real.exp (-h * ((cluster ω o).ncard : ℝ)); law q] := by
  let μ := law q
  let ν := prodBernoulli (fun _ : V => p)
  let B : Set (Config V × Set V) := {η | (cluster η.1 o ∩ η.2).Nonempty}
  let a := A.indicator (fun _ => (1 : ℝ))
  let b := B.indicator (fun _ => (1 : ℝ))
  let m (ω : Config V) := 1 - Real.exp (-h * ((cluster ω o).ncard : ℝ))
  change cov[fun η => a η.1, b; μ.prod ν] = cov[a, m; μ]
  have hB : MeasurableSet B :=
    measurableSet_prod_inter_nonempty (K := fun ω : Config V => cluster ω o)
      (fun v => measurableSet_conn o v)
  have ha : MemLp a 2 μ := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hb : MemLp b 2 (μ.prod ν) := (memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet
  have hm : MemLp m 2 μ := memLp_cluster_ghost_mean μ o hh
  have hab : (∫ η, a η.1 * b η ∂μ.prod ν) = ∫ ω, a ω * m ω ∂μ :=
    integral_bond_event_mul_ghost q p h hp o hA
  have hbm : (∫ η, b η ∂μ.prod ν) = ∫ ω, m ω ∂μ := by
    simpa [μ, ν, b, B, m] using
      integral_bond_event_mul_ghost q p h hp o (A := Set.univ) MeasurableSet.univ
  have hafst : (∫ η, a η.1 ∂μ.prod ν) = ∫ ω, a ω ∂μ := by
    simpa using integral_prod_mul a (fun _ : Set V => (1 : ℝ)) (μ := μ) (ν := ν)
  rw [covariance_eq_sub (ha.comp_fst ν) hb, covariance_eq_sub ha hm]
  simp only [Pi.mul_apply, hab, hbm, hafst]

/-- A bond event and the indicator of a single ghost mark have zero covariance
under the product law. -/
theorem covariance_bond_event_mark_eq_zero {V : Type*} (q : Sym2 V → unitInterval)
    (p : unitInterval) {A : Set (Config V)} (hA : MeasurableSet A) (v : V) :
    cov[fun η : Config V × Set V => A.indicator (fun _ => (1 : ℝ)) η.1,
      fun η : Config V × Set V => {g : Set V | v ∈ g}.indicator (fun _ => (1 : ℝ)) η.2;
      (law q).prod (prodBernoulli fun _ : V => p)] = 0 := by
  apply covariance_fst_snd_prod
  · exact (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  · exact (memLp_const (1 : ℝ)).indicator (measurableSet_mem v).nullMeasurableSet

/-- Above a size threshold the conditional ghost hit probability is at least the
probability of hitting a set of threshold size. -/
theorem covariance_cluster_size_ghost_ge {V : Type*} [Finite V]
    (q : Sym2 V → unitInterval) (p : unitInterval) {h : ℝ} (hh : 0 ≤ h)
    (hp : (p : ℝ) = 1 - Real.exp (-h)) (o : V) (n : ℕ) :
    cov[fun η : Config V × Set V =>
        {ω : Config V | n ≤ (cluster ω o).ncard}.indicator (fun _ => (1 : ℝ)) η.1,
      {η : Config V × Set V | (cluster η.1 o ∩ η.2).Nonempty}.indicator (fun _ => 1);
      (law q).prod (prodBernoulli fun _ : V => p)] ≥
      (law q).real {ω | n ≤ (cluster ω o).ncard} *
        (1 - Real.exp (-h * (n : ℝ)) -
          ((law q).prod (prodBernoulli fun _ : V => p)).real
            {η : Config V × Set V | (cluster η.1 o ∩ η.2).Nonempty}) := by
  let μ := law q
  let A : Set (Config V) := {ω | n ≤ (cluster ω o).ncard}
  let B : Set (Config V × Set V) := {η | (cluster η.1 o ∩ η.2).Nonempty}
  let a := A.indicator (fun _ => (1 : ℝ))
  let m (ω : Config V) := 1 - Real.exp (-h * ((cluster ω o).ncard : ℝ))
  let c := 1 - Real.exp (-h * (n : ℝ))
  have hA : MeasurableSet A :=
    (measurable_ncard.comp (measurable_cluster o)) (measurableSet_Ici (a := n))
  have hB : MeasurableSet B :=
    measurableSet_prod_inter_nonempty (K := fun ω : Config V => cluster ω o)
      (fun v => measurableSet_conn o v)
  have ha : MemLp a 2 μ := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hm : MemLp m 2 μ := memLp_cluster_ghost_mean μ o hh
  have hmean : (∫ ω, m ω ∂μ) = (μ.prod (prodBernoulli fun _ : V => p)).real B := by
    have hI : (∫ η, B.indicator (fun _ => (1 : ℝ)) η
        ∂μ.prod (prodBernoulli fun _ : V => p)) = ∫ ω, m ω ∂μ := by
      simpa [μ, B, m] using
        integral_bond_event_mul_ghost q p h hp o (A := Set.univ) MeasurableSet.univ
    exact hI.symm.trans (integral_indicator_one hB)
  have hlower : μ.real A * c ≤ ∫ ω, a ω * m ω ∂μ := by
    calc
      _ = ∫ ω, a ω * c ∂μ := by
        rw [integral_mul_const, show (∫ ω, a ω ∂μ) = μ.real A from integral_indicator_one hA]
      _ ≤ _ := by
        refine integral_mono ((ha.integrable (by simp)).mul_const c) (ha.integrable_mul hm) ?_
        intro ω
        by_cases hw : ω ∈ A
        · have hn : (n : ℝ) ≤ ((cluster ω o).ncard : ℝ) := by exact_mod_cast hw
          have hexp : Real.exp (-h * ((cluster ω o).ncard : ℝ)) ≤ Real.exp (-h * (n : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hh))
          simp only [a, Set.indicator_of_mem hw, one_mul, c, m]
          exact sub_le_sub_left hexp 1
        · simp [a, hw]
  change μ.real A * (c - (μ.prod (prodBernoulli fun _ : V => p)).real B) ≤ _
  rw [covariance_bond_event_ghost_eq q p hh hp o hA, covariance_eq_sub ha hm]
  simp only [Pi.mul_apply, show (∫ ω, a ω ∂μ) = μ.real A from integral_indicator_one hA, hmean]
  rw [mul_sub]
  exact sub_le_sub_right hlower _

end PercLib.Percolation.Bond
