/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.ClusterLaw
public import PercLib.Percolation.Bond.Intensity
public import PercLib.Percolation.Bond.IntensityMonotone
public import PercLib.Percolation.Bond.ProfileRegularity
public import PercLib.Percolation.Bond.Sharpness
public import PercLib.Percolation.Bond.UniformVolumeTail
public import PercLib.Percolation.Bond.Wiring.Collapse
public import PercLib.Probability.ProductExpectation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Subcritical analyticity

For a summable kernel with uniformly bounded row sums and uniformly bounded susceptibility
at an intensity `b`, cluster functionals are real-analytic in the intensity on `(0, b)`.
The proof extends the law of each finite cluster to complex intensities and controls the
complex open and closed edge weights by the real Bernoulli weights at intensity `b ≥ ‖z‖`.

## Main results

* `analyticOnNhd_integral_clusterCard_pow`: every moment of the root cluster size is
  real-analytic on `(0, b)`.
* `analyticOnNhd_integral_cluster_functional`: the same for every cluster functional with a
  polynomial bound in the cluster size.
* `analyticOnNhd_tsum_spatial_moment`: spatial moments of a finite-range kernel are
  real-analytic on `(0, b)`.
* `analyticOnNhd_integral_clusterCard_pow_of_transitive`,
  `analyticOnNhd_integral_cluster_functional_of_transitive`,
  `analyticOnNhd_tsum_spatial_moment_of_transitive`: for a transitive kernel these hold
  below the critical intensity.
* `strictMonoOn_and_deriv_pos_toReal_chi_of_transitive`: for a nonzero transitive kernel the
  susceptibility is strictly increasing below the critical intensity, with positive
  derivative.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace PercLib.Percolation.Bond

/-- The closed-edge comparison is exact. -/
theorem norm_closedEdgeWeight (z : ℂ) (j b : ℝ) :
    ‖Complex.exp (-(z * (j : ℂ)))‖ =
      Real.exp ((b - z.re) * j) * Real.exp (-(b * j)) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring

/-- Bounding the norm of the open-edge weight at a complex intensity by its value at
a larger real intensity uses the nonnegative power series of `exp - 1`. -/
theorem norm_openEdgeWeight_le (z : ℂ) {j b : ℝ} (hj : 0 ≤ j) (hb : ‖z‖ ≤ b) :
    ‖1 - Complex.exp (-(z * (j : ℂ)))‖ ≤
      Real.exp ((b - z.re) * j) * (1 - Real.exp (-(b * j))) := by
  let w : ℂ := z * (j : ℂ)
  have hw : ‖w‖ ≤ b * j := by
    simpa only [w, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hj] using
      mul_le_mul_of_nonneg_right hb hj
  have hseries : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  have hsub : 1 - Complex.exp (-w) = Complex.exp (-w) * (Complex.exp w - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  change ‖1 - Complex.exp (-w)‖ ≤ _
  rw [hsub, Complex.norm_mul]
  change ‖Complex.exp (-(z * (j : ℂ)))‖ * ‖Complex.exp w - 1‖ ≤ _
  rw [norm_closedEdgeWeight z j b, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc
    Real.exp (-(b * j)) * ‖Complex.exp w - 1‖ ≤
        Real.exp (-(b * j)) * (Real.exp (b * j) - 1) :=
      mul_le_mul_of_nonneg_left (hseries.trans (sub_le_sub_right (Real.exp_le_exp.mpr hw) _))
        (Real.exp_pos _).le
    _ = 1 - Real.exp (-(b * j)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

open Classical in
/-- The comparison for a finite configuration costs only the sum of all edge intensities. -/
theorem norm_finset_edgeWeight_prod_le {E : Type*} (S : Finset E) (A : Set E)
    (j : E → ℝ≥0) (z : ℂ) {b : ℝ} (hb : ‖z‖ ≤ b) :
    ‖∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
      else Complex.exp (-(z * (j e : ℂ)))‖ ≤
      Real.exp ((b - z.re) * ∑ e ∈ S, (j e : ℝ)) *
        ∏ e ∈ S, if e ∈ A then 1 - Real.exp (-(b * (j e : ℝ)))
          else Real.exp (-(b * (j e : ℝ))) := by
  classical
  rw [Complex.norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => ?_
  by_cases he : e ∈ A
  · simpa only [ite_eq_left he] using norm_openEdgeWeight_le z (j e).coe_nonneg hb
  · simpa only [ite_eq_right he] using (norm_closedEdgeWeight z (j e) b).le

open Classical in
/-- Summing over any family of internal configurations and imposing a closed boundary
retains the same exponential penalty in the internal plus boundary intensity. -/
theorem norm_edgeWeight_sum_mul_closed_le {E : Type*} (S : Finset E)
    (C : Finset (Set E)) (j : E → ℝ≥0) (z : ℂ) (B : ℝ) {b : ℝ} (hb : ‖z‖ ≤ b) :
    ‖(∑ A ∈ C, ∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
      else Complex.exp (-(z * (j e : ℂ)))) * Complex.exp (-(z * (B : ℂ)))‖ ≤
      Real.exp ((b - z.re) * ((∑ e ∈ S, (j e : ℝ)) + B)) *
        ((∑ A ∈ C, ∏ e ∈ S, if e ∈ A then 1 - Real.exp (-(b * (j e : ℝ)))
          else Real.exp (-(b * (j e : ℝ)))) * Real.exp (-(b * B))) := by
  classical
  rw [Complex.norm_mul, norm_closedEdgeWeight z B b, mul_add, Real.exp_add]
  calc
    _ ≤ (∑ A ∈ C, ‖∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
        else Complex.exp (-(z * (j e : ℂ)))‖) *
          (Real.exp ((b - z.re) * B) * Real.exp (-(b * B))) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ (∑ A ∈ C, Real.exp ((b - z.re) * ∑ e ∈ S, (j e : ℝ)) *
          ∏ e ∈ S, if e ∈ A then 1 - Real.exp (-(b * (j e : ℝ)))
            else Real.exp (-(b * (j e : ℝ)))) *
          (Real.exp ((b - z.re) * B) * Real.exp (-(b * B))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum fun A _ => norm_finset_edgeWeight_prod_le S A j z hb
    _ = _ := by rw [← Finset.mul_sum]; ring

open Classical in
/-- The polynomial in the internal edge weights times the closed-boundary exponential
is holomorphic for every complex intensity. -/
theorem differentiable_edgeWeight_sum_mul_closed {E : Type*}
    (S : Finset E) (C : Finset (Set E)) (j : E → ℝ≥0) (B : ℝ) :
    Differentiable ℂ (fun z =>
      (∑ A ∈ C, ∏ e ∈ S, if e ∈ A then 1 - Complex.exp (-(z * (j e : ℂ)))
        else Complex.exp (-(z * (j e : ℂ)))) * Complex.exp (-(z * (B : ℂ)))) := by
  apply Differentiable.mul
  · apply Differentiable.fun_sum
    intro A _
    apply Differentiable.fun_finsetProd
    intro e _
    by_cases he : e ∈ A
    · simp only [ite_eq_left he]
      fun_prop
    · simp only [ite_eq_right he]
      fun_prop
  · fun_prop

/-- A summable majorant on a complex neighborhood gives real analyticity of the
real part of the summed configuration weights. -/
theorem analyticAt_re_tsum_of_summable_majorant {ι : Type*} {F : ι → ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) {β : ℝ} (hβ : (β : ℂ) ∈ U) {a : ι → ℝ}
    (ha : Summable a) (hF : ∀ i, Differentiable ℂ (F i))
    (hbound : ∀ i z, z ∈ U → ‖F i z‖ ≤ a i) :
    AnalyticAt ℝ (fun x : ℝ => (∑' i, F i x).re) β :=
  ((Complex.differentiableOn_tsum_of_summable_norm ha
    (fun i => (hF i).differentiableOn) hU hbound).analyticOnNhd hU _ hβ).re_ofReal

/-- The boundary factor of a prescribed cluster is the exponential of its total boundary
intensity. The internal factor depends on the edges within the prescribed set. -/
theorem law_cluster_eq_mul_exponential_boundary {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (β : ℝ≥0) {x : V} {C : Set V} (hx : x ∈ C)
    (hJ : Summable fun p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} =>
      (J s(p.1.1, p.1.2) : ℝ)) :
    law (intensityProfile J β) {ω | cluster ω x = C} =
      law (intensityProfile J β) {ω | ∀ y ∈ C, ω ∈ localConn C x y} *
        ENNReal.ofReal (Real.exp (-(β : ℝ) *
          ∑' p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C}, (J s(p.1.1, p.1.2) : ℝ))) := by
  rw [law_cluster_eq_eq_mul _ hx]
  have hset : {ω : Config V | ∀ u ∈ C, ∀ v ∉ C, s(u, v) ∉ ω} =
      {ω | ∀ p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C}, s(p.1.1, p.1.2) ∉ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h p => h p.1.1 p.2.1 p.1.2 p.2.2,
      fun h u hu v hv => h ⟨(u, v), hu, hv⟩⟩
  rw [hset, law_all_closed_exponential _ (injective_sym2_mk_boundary C) J β hJ]

/-- Sprinkling a single edge out of an isolated root gives a lower bound on the
increase in the two-point function. -/
theorem tau_add_law_isolated_mul_le_tau_intensity_add {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (β δ : ℝ≥0) {x y : V} (hxy : x ≠ y) :
    tau (intensityProfile J β) x y +
        law (intensityProfile J β) {ω | cluster ω x = {x}} *
          law (intensityProfile J δ) {ω | s(x, y) ∈ ω} ≤
      tau (intensityProfile J (β + δ)) x y := by
  classical
  let A : Set (Config V) := {ω | cluster ω x = {x}}
  let B : Set (Config V) := {ω | s(x, y) ∈ ω}
  have hB : MeasurableSet B := measurableSet_mem _
  have hA : MeasurableSet A := measurableSet_setOf_cluster_eq x {x}
  have hdis : Disjoint (conn x y ×ˢ (Set.univ : Set (Config V))) (A ×ˢ B) := by
    refine Set.disjoint_left.mpr fun ω hconn hiso => hxy.symm ?_
    have hymem := (mem_cluster_iff ω.1 x y).2 hconn.1
    rw [show cluster ω.1 x = {x} from hiso.1] at hymem
    exact Set.mem_singleton_iff.mp hymem
  have hUnion : Measurable (fun ω : Config V × Config V => ω.1 ∪ ω.2) :=
    measurable_fst.union measurable_snd
  unfold tau
  rw [law_intensityProfile_add, Measure.map_apply hUnion (measurableSet_conn x y)]
  let P := (law (intensityProfile J β)).prod (law (intensityProfile J δ))
  calc
    _ = P ((conn x y ×ˢ Set.univ) ∪ (A ×ˢ B)) := by
      rw [measure_union hdis (hA.prod hB), Measure.prod_prod, Measure.prod_prod,
        measure_univ, mul_one]
    _ ≤ _ := by
      apply measure_mono
      intro ω hω
      rcases hω with hω | hω
      · exact conn_mono subset_union_left hω.1
      · exact mem_conn_of_mem hxy (Or.inr hω.2)

/-- At a subcritical intensity the common susceptibility of a transitive model supplies
a uniform finite bound for all roots. -/
theorem exists_nnreal_bound_chi_of_lt_rootCriticalIntensity {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, J (Sym2.map σ e) = J e)
    (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {o : V} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < rootCriticalIntensity J o) :
    ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M := by
  have hfin := (chi_lt_top_of_lt_rootCriticalIntensity J hT hJ hb).ne
  refine ⟨(chi (intensityProfile J b) o).toNNReal, fun x => ?_⟩
  rw [chi_eq_of_transitive J hT b x o, ENNReal.coe_toNNReal hfin]

/-- An exponential bound on the mass at each size gives a summable majorant even after
multiplication by a polynomial and a smaller exponential. -/
theorem summable_pow_mul_exp_mul_of_size_mass_le {ι : Type*} (size : ι → ℕ) (p : ι → ℝ)
    (hp : Summable p) (hp₀ : ∀ i, 0 ≤ p i) {C α ε : ℝ} (_hC : 0 ≤ C) (hε : ε < α)
    (hmass : ∀ n, (∑' i : {i // size i = n}, p i) ≤ C * Real.exp (-α * n)) (m : ℕ) :
    Summable fun i => ((size i : ℝ) + 1) ^ m * Real.exp (ε * size i) * p i := by
  classical
  let W : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ m * Real.exp (ε * n)
  let S : ℕ → Set ι := fun n => {i | size i = n}
  have hW (n : ℕ) : 0 ≤ W n := by dsimp [W]; positivity
  have hS (i : ι) : ∃! n, i ∈ S n := ⟨size i, rfl, fun _ h => h.symm⟩
  refine (summable_partition (fun i => mul_nonneg (hW (size i)) (hp₀ i)) hS).2 ⟨?_, ?_⟩
  · intro n
    have h (i : S n) : size i = n := i.2
    simp only [h]
    exact (hp.subtype (fun i => i ∈ S n)).mul_left (W n)
  · have hsum (n : ℕ) :
        (∑' i : S n, W (size i) * p i) = W n * ∑' i : S n, p i := by
      have h (i : S n) : size i = n := i.2
      simp only [h, tsum_mul_left]
    simp_rw [hsum]
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hW n) (tsum_nonneg fun i : S n => hp₀ i))
      (fun n => mul_le_mul_of_nonneg_left (hmass n) (hW n)) ?_
    let q := Real.exp (ε - α)
    have hq : 0 < q := Real.exp_pos _
    have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hε)
    have hgeom : Summable fun n : ℕ => ((n : ℝ) + 1) ^ m * q ^ n := by
      have h := (summable_pow_mul_geometric_of_norm_lt_one m
        (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hq])).comp_injective Nat.succ_injective
      have h' := h.mul_right q⁻¹
      simpa only [Function.comp_apply, Nat.cast_succ, pow_succ, mul_assoc,
        mul_inv_cancel₀ hq.ne', mul_one] using h'
    apply (hgeom.mul_left C).congr
    intro n
    dsimp [W, q]
    rw [← Real.exp_nat_mul, show (n : ℝ) * (ε - α) = ε * n + -α * n by ring,
      Real.exp_add]
    ring

open Classical in
/-- The probability of a finite cylinder in the exponential intensity family is a finite
sum of products of its real open and closed edge weights. -/
theorem real_law_intensity_cylinder {V : Type*} (J : Sym2 V → ℝ≥0) (β : ℝ≥0)
    (S : Finset (Sym2 V)) (T : Set (Set S)) :
    (law (intensityProfile J β)).real {ω | (Subtype.val ⁻¹' ω : Set S) ∈ T} =
      ∑ η : Set S, if η ∈ T then
        ∏ e : S, if e ∈ η then 1 - Real.exp (-(β : ℝ) * (J e : ℝ))
          else Real.exp (-(β : ℝ) * (J e : ℝ))
      else 0 := by
  have hm : Measurable (fun ω : Config V => (Subtype.val ⁻¹' ω : Set S)) :=
    Measurable.of_mem fun e => (measurableSet_mem e.val).mem
  have hT : MeasurableSet T := Set.Countable.measurableSet (Set.to_countable T)
  change (law (intensityProfile J β)).real ((fun ω : Config V =>
    (Subtype.val ⁻¹' ω : Set S)) ⁻¹' T) = _
  rw [← integral_indicator_one (hT.preimage hm)]
  change (∫ ω, T.indicator (fun _ => (1 : ℝ)) (Subtype.val ⁻¹' ω)
    ∂PercLib.Probability.prodBernoulli (intensityProfile J β)) = _
  rw [PercLib.Probability.integral_prodBernoulli_cylinder]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hη : η ∈ T
  · simp only [Set.indicator_of_mem hη, one_mul, ite_eq_left hη]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ η
    · simp [he, intensityProfile]
    · simp [he, intensityProfile]
  · simp [hη]

open Classical in
/-- The internal factor for a finite cluster is a finite cylinder on the pairs with
both endpoints in the cluster. -/
theorem real_law_internally_connected_eq_sum {V : Type*} (J : Sym2 V → ℝ≥0)
    (β : ℝ≥0) (C : Finset V) {x : V} (hx : x ∈ C) :
    let S := (C ×ˢ C).image (fun p => s(p.1, p.2))
    let T : Set (Set S) := {η | ∀ y ∈ (C : Set V), Subtype.val '' η ∈ localConn C x y}
    (law (intensityProfile J β)).real {ω | ∀ y ∈ (C : Set V), ω ∈ localConn C x y} =
      ∑ η : Set S, if η ∈ T then
        ∏ e : S, if e ∈ η then 1 - Real.exp (-(β : ℝ) * (J e : ℝ))
          else Real.exp (-(β : ℝ) * (J e : ℝ))
      else 0 := by
  let S := (C ×ˢ C).image (fun p => s(p.1, p.2))
  let T : Set (Set S) := {η | ∀ y ∈ (C : Set V), Subtype.val '' η ∈ localConn C x y}
  have h : {ω : Config V | ∀ y ∈ (C : Set V), ω ∈ localConn C x y} =
      {ω | (Subtype.val ⁻¹' ω : Set S) ∈ T} := by
    ext ω
    simp only [T, Set.mem_ofPred_eq]
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    rw [mem_localConn_iff_reachable hx hy, mem_localConn_iff_reachable hx hy]
    refine localConn_iff_of_agree (C : Set V) ⟨x, hx⟩ ⟨y, hy⟩ fun a ha b hb => ?_
    have hab : s(a, b) ∈ S :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    constructor
    · intro h
      exact ⟨⟨s(a, b), hab⟩, h, rfl⟩
    · rintro ⟨e, he, heq⟩
      exact heq ▸ he
  dsimp only
  rw [h]
  refine (real_law_intensity_cylinder J β S T).trans ?_
  refine Finset.sum_congr rfl fun η _ => ?_
  split <;> rfl

open Classical in
/-- For a prescribed finite cluster, the real cluster probability extends to an entire
function with a comparison bound in terms of the total internal and boundary intensity. -/
theorem exists_differentiable_clusterProbability {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (C : Finset V) {o : V} (ho : o ∈ C)
    (hJ : Summable fun p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} =>
      (J s(p.1.1, p.1.2) : ℝ)) :
    let S := (C ×ˢ C).image (fun p => s(p.1, p.2))
    let B := ∑' p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C}, (J s(p.1.1, p.1.2) : ℝ)
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ β : ℝ≥0, F (β : ℂ) =
        ((law (intensityProfile J β)).real {ω | cluster ω o = (C : Set V)} : ℂ)) ∧
      ∀ (z : ℂ) (b : ℝ≥0), ‖z‖ ≤ b →
        ‖F z‖ ≤ Real.exp (((b : ℝ) - z.re) * ((∑ e ∈ S, (J e : ℝ)) + B)) *
          (law (intensityProfile J b)).real {ω | cluster ω o = (C : Set V)} := by
  let S := (C ×ˢ C).image (fun p => s(p.1, p.2))
  let B := ∑' p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C}, (J s(p.1.1, p.1.2) : ℝ)
  let T : Set (Set S) := {η | ∀ y ∈ (C : Set V), Subtype.val '' η ∈ localConn C o y}
  let U : Finset (Set S) := Finset.univ.filter (· ∈ T)
  let F : ℂ → ℂ := fun z =>
    (∑ η ∈ U, ∏ e : S, if e ∈ η then 1 - Complex.exp (-(z * (J e : ℂ)))
      else Complex.exp (-(z * (J e : ℂ)))) * Complex.exp (-(z * (B : ℂ)))
  have hreal (β : ℝ≥0) :
      (law (intensityProfile J β)).real {ω | cluster ω o = (C : Set V)} =
        (∑ η ∈ U, ∏ e : S, if e ∈ η then 1 - Real.exp (-(β : ℝ) * (J e : ℝ))
          else Real.exp (-(β : ℝ) * (J e : ℝ))) * Real.exp (-(β : ℝ) * B) := by
    rw [measureReal_def, law_cluster_eq_mul_exponential_boundary J β ho hJ, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change (law (intensityProfile J β)).real _ * _ = _
    rw [real_law_internally_connected_eq_sum J β C ho]
    simp only [U, Finset.sum_filter, T, B, S]
    rfl
  refine ⟨F, differentiable_edgeWeight_sum_mul_closed Finset.univ U (fun e : S => J e) B,
    fun β => ?_, fun z b hb => ?_⟩
  · rw [hreal β]
    simp only [F, Finset.univ_eq_attach, neg_mul, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_prod, Complex.ofReal_exp, Complex.ofReal_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro η _
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ η <;> simp [he, Complex.ofReal_exp]
  · rw [hreal b]
    have h := norm_edgeWeight_sum_mul_closed_le Finset.univ U (fun e : S => J e) z B hb
    have hS : (∑ e : S, (J e : ℝ)) = ∑ e ∈ S, (J e : ℝ) := by
      change (∑ e ∈ S.attach, (J e : ℝ)) = _
      exact Finset.sum_attach S (fun e => (J e : ℝ))
    rw [hS] at h
    simpa only [F, S, B, neg_mul] using h

/-- If the complex cluster coefficients incur at most an exponential cost in cluster size,
uniform exponential tails make their polynomially weighted series real analytic. -/
theorem analyticOnNhd_re_tsum_of_cluster_bound {ι : Type*} (size : ι → ℕ)
    (F : ι → ℂ → ℂ) (p : ℝ → ι → ℝ) (w : ι → ℝ) (m : ℕ)
    {b R α C K : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hw : ∀ i, |w i| ≤ K * ((size i : ℝ) + 1) ^ m)
    (hF : ∀ i, Differentiable ℂ (F i))
    (hp : ∀ u ∈ Ioo 0 b, Summable (p u) ∧ ∀ i, 0 ≤ p u i)
    (hmass : ∀ u ∈ Ioo 0 b, ∀ n,
      (∑' i : {i // size i = n}, p u i) ≤ C * Real.exp (-α * n))
    (hbound : ∀ i z u, u ∈ Ioo 0 b → ‖z‖ ≤ u →
      ‖F i z‖ ≤ Real.exp ((u - z.re) * R * size i) * p u i) :
    AnalyticOnNhd ℝ (fun β : ℝ => (∑' i, (w i : ℂ) * F i β).re) (Ioo 0 b) := by
  intro β hβ
  let δ := min ((b - β) / 2) (α / (4 * (R + 1)))
  have hδ : 0 < δ := lt_min (by linarith [hβ.2]) (by positivity)
  have hδβ : δ ≤ (b - β) / 2 := min_le_left _ _
  have hδR : δ ≤ α / (4 * (R + 1)) := min_le_right _ _
  have hε : 2 * δ * R < α := by
    have h := (le_div_iff₀ (show 0 < 4 * (R + 1) by positivity)).mp hδR
    nlinarith
  let u := β + δ
  have hu : u ∈ Ioo 0 b := ⟨by dsimp [u]; linarith [hβ.1], by dsimp [u]; linarith [hβ.2]⟩
  obtain ⟨hpu, hp₀⟩ := hp u hu
  have hs := summable_pow_mul_exp_mul_of_size_mass_le size (p u) hpu hp₀
    hC hε (hmass u hu) m
  refine analyticAt_re_tsum_of_summable_majorant Metric.isOpen_ball (Metric.mem_ball_self hδ)
    (hs.mul_left K) (fun i => (hF i).const_mul _) ?_
  intro i z hz
  have hzδ : ‖z - (β : ℂ)‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hzNorm : ‖z‖ ≤ u := by
    calc ‖z‖ = ‖(z - (β : ℂ)) + (β : ℂ)‖ := by rw [sub_add_cancel]
         _ ≤ ‖z - (β : ℂ)‖ + ‖(β : ℂ)‖ := norm_add_le _ _
         _ ≤ u := by
           rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.1]
           dsimp [u]
           linarith
  have hzRe : u - z.re ≤ 2 * δ := by
    have h := Complex.abs_re_le_norm (z - (β : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    have h' := (neg_le_abs (z.re - β)).trans h
    dsimp [u]
    linarith
  have hcost : Real.exp ((u - z.re) * R * size i) ≤ Real.exp (2 * δ * R * size i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hzRe hR) (Nat.cast_nonneg _))
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (K * ((size i : ℝ) + 1) ^ m) * (Real.exp ((u - z.re) * R * size i) * p u i) :=
      mul_le_mul (hw i) (hbound i z u hu hzNorm) (norm_nonneg _) (by positivity)
    _ ≤ (K * ((size i : ℝ) + 1) ^ m) * (Real.exp (2 * δ * R * size i) * p u i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost (hp₀ i)) (by positivity)
    _ = _ := by ring

open Classical in
/-- The internal and boundary intensities of a finite set together are at most the sum
of the full rows at its vertices. In particular the boundary intensity is summable. -/
theorem cluster_internal_boundary_intensity_le {V : Type*} (J : Sym2 V → ℝ≥0)
    (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) (C : Finset V) {R : ℝ}
    (hR : ∀ u, ∑' v, (J s(u, v) : ℝ) ≤ R) :
    let S := (C ×ˢ C).image (fun p => s(p.1, p.2))
    let j : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} → ℝ := fun p => J s(p.1.1, p.1.2)
    Summable j ∧ (∑ e ∈ S, (J e : ℝ)) + (∑' p, j p) ≤ R * C.card := by
  let e : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} ≃
      ↥(C : Set V) × ↥((C : Set V)ᶜ)  :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun p => ⟨((p.1 : V), (p.2 : V)), p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : ↥(C : Set V) × ↥((C : Set V)ᶜ) → ℝ := fun p => J s(p.1, p.2)
  have hf : Summable f :=
    (summable_prod_of_nonneg (fun _ => NNReal.coe_nonneg _)).2
      ⟨fun u => (hJ (u : V)).subtype (fun v => v ∉ C), Summable.of_finite⟩
  refine ⟨e.summable_iff.mpr hf, ?_⟩
  have hboundary :
      (∑' p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C}, (J s(p.1.1, p.1.2) : ℝ)) =
        ∑ u ∈ C, ∑' v : ((C : Set V)ᶜ : Set V), (J s(u, (v : V)) : ℝ) := by
    calc
      _ = ∑' p, f p := e.tsum_eq f
      _ = ∑' u : (C : Set V), ∑' v : ((C : Set V)ᶜ : Set V), (J s(u, (v : V)) : ℝ) :=
        hf.tsum_prod
      _ = _ := by
        rw [tsum_fintype]
        change (∑ u ∈ C.attach, ∑' v : ((C : Set V)ᶜ : Set V),
          (J s((u : V), (v : V)) : ℝ)) = _
        exact Finset.sum_attach C (fun u => ∑' v : ((C : Set V)ᶜ : Set V),
          (J s(u, (v : V)) : ℝ))
  have himage (D : Finset (V × V)) :
      ∑ e ∈ D.image (fun p => s(p.1, p.2)), (J e : ℝ) ≤
        ∑ p ∈ D, (J s(p.1, p.2) : ℝ) := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases h : s(a.1, a.2) ∈ D.image (fun p => s(p.1, p.2))
      · rw [Finset.insert_eq_of_mem h]
        exact ih.trans (le_add_of_nonneg_left (NNReal.coe_nonneg _))
      · rw [Finset.sum_insert h]
        exact add_le_add le_rfl ih
  change (∑ e ∈ (C ×ˢ C).image (fun p => s(p.1, p.2)), (J e : ℝ)) + _ ≤ _
  rw [hboundary]
  calc
    _ ≤ (∑ p ∈ C ×ˢ C, (J s(p.1, p.2) : ℝ)) +
        ∑ u ∈ C, ∑' v : ((C : Set V)ᶜ : Set V), (J s(u, (v : V)) : ℝ) :=
      add_le_add (himage (C ×ˢ C)) le_rfl
    _ = ∑ u ∈ C, ∑' v, (J s(u, v) : ℝ) := by
      rw [Finset.sum_product, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (hJ u).sum_add_tsum_subtype_compl C
    _ ≤ R * C.card := by
      simpa [mul_comm] using Finset.sum_le_sum (s := C) (fun u _ => hR u)

/-- The masses of the individual finite root clusters are summable. The total mass at a
fixed size is bounded by the tail at that size. -/
theorem summable_real_clusterMass_and_size_le {V : Type*} [Countable V]
    (q : Sym2 V → unitInterval) (o : V) :
    let K := {C : Finset V // o ∈ C}
    let p : K → ℝ := fun C => (law q).real {ω | cluster ω o = (C.1 : Set V)}
    Summable p ∧ ∀ n : ℕ, (∑' i : {C : K // C.1.card = n}, p i) ≤
      (law q).real {ω | (n : ℕ∞) ≤ (cluster ω o).encard} := by
  classical
  let K := {C : Finset V // o ∈ C}
  let E : K → Set (Config V) := fun C => {ω | cluster ω o = (C.1 : Set V)}
  have hm (C : K) : MeasurableSet (E C) := measurableSet_cluster_eq_finset o C.1 C.2
  have hd : Pairwise fun C D : K => Disjoint (E C) (E D) := by
    intro C D hne
    refine Set.disjoint_left.mpr fun ω hC hD => hne (Subtype.ext ?_)
    exact Finset.coe_injective (hC.symm.trans hD)
  have hsum : ∑' C : K, law q (E C) ≤ 1 := by
    rw [← measure_iUnion hd hm]
    exact prob_le_one
  refine ⟨ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hsum), ?_⟩
  intro n
  let Kₙ := {C : K // C.1.card = n}
  have hdₙ : Pairwise fun C D : Kₙ => Disjoint (E C) (E D) :=
    fun _ _ hne => hd (fun h => hne (Subtype.ext h))
  change ∑' C : Kₙ, (law q (E C)).toReal ≤ _
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),
    ← measure_iUnion hdₙ (fun C => hm C)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hω
  change (n : ℕ∞) ≤ (cluster ω o).encard
  rw [show cluster ω o = (C.1.1 : Set V) from hC]
  simp [C.2]

/-- Integrate a cluster functional by summing over the finite sets it can attain. -/
theorem integral_cluster_eq_tsum_of_summable {V : Type*} [Countable V]
    (q : Sym2 V → unitInterval) (o : V) (f : Set V → ℝ)
    (hfin : ∀ᵐ ω ∂law q, (cluster ω o).Finite)
    (hs : Summable fun A : {C : Finset V // o ∈ C} =>
      ‖f (A.1 : Set V)‖ * (law q).real {ω | cluster ω o = (A.1 : Set V)}) :
    (∫ ω, f (cluster ω o) ∂law q) = ∑' A : {C : Finset V // o ∈ C},
      f (A.1 : Set V) * (law q).real {ω | cluster ω o = (A.1 : Set V)} := by
  classical
  let I := {C : Finset V // o ∈ C}
  let E : I → Set (Config V) := fun A => {ω | cluster ω o = (A.1 : Set V)}
  have hm (A : I) : MeasurableSet (E A) := measurableSet_cluster_eq_finset o A.1 A.2
  have hd : Pairwise fun A B : I => Disjoint (E A) (E B) := by
    intro A B hab
    exact Set.disjoint_left.mpr fun ω ha hb =>
      hab (Subtype.ext (Finset.coe_injective (ha.symm.trans hb)))
  have hall : (⋃ A, E A) =ᵐ[law q] univ := by
    filter_upwards [hfin] with ω hω
    have ho : o ∈ cluster ω o := SimpleGraph.Reachable.refl o
    have hi : o ∈ hω.toFinset := hω.mem_toFinset.mpr ho
    exact iff_of_true (mem_iUnion.mpr ⟨⟨hω.toFinset, hi⟩, hω.coe_toFinset.symm⟩) (mem_univ _)
  have hEq (A : I) :
      (fun ω => f (cluster ω o)) =ᵐ[(law q).restrict (E A)] fun _ => f (A.1 : Set V) := by
    change ∀ᵐ ω ∂(law q).restrict (E A), f (cluster ω o) = f (A.1 : Set V)
    rw [ae_restrict_iff' (hm A)]
    exact ae_of_all _ fun ω h => congrArg f h
  have hi (A : I) : IntegrableOn (fun ω => f (cluster ω o)) (E A) (law q) :=
    (integrable_const _).congr (hEq A).symm
  have hInt (A : I) : ∫ ω in E A, ‖f (cluster ω o)‖ ∂law q =
      ‖f (A.1 : Set V)‖ * (law q).real (E A) := by
    calc
      _ = ∫ _ in E A, ‖f (A.1 : Set V)‖ ∂law q :=
        integral_congr_ae ((hEq A).fun_comp norm)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hUnion := integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [hInt] using hs)
  calc
    _ = ∫ ω in ⋃ A, E A, f (cluster ω o) ∂law q := by
      rw [setIntegral_congr_set hall, setIntegral_univ]
    _ = ∑' A : I, ∫ ω in E A, f (cluster ω o) ∂law q := integral_iUnion hm hd hUnion
    _ = _ := by
      apply tsum_congr
      intro A
      rw [integral_congr_ae (hEq A), setIntegral_const, smul_eq_mul, mul_comm]

/-- A finite uniform susceptibility bound at the upper endpoint supplies an exponential
cluster-size tail uniformly at all smaller intensities. -/
theorem exists_uniform_real_cluster_tail {V : Type*} [Countable V] (J : Sym2 V → ℝ≥0)
    (b : ℝ≥0) (o : V) (hM : ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M) :
    ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧ ∀ u : ℝ≥0, u ≤ b → ∀ n : ℕ,
      (law (intensityProfile J u)).real {ω | (n : ℕ∞) ≤ (cluster ω o).encard} ≤
        C * Real.exp (-α * n) := by
  obtain ⟨M, hM⟩ := hM
  let q := intensityProfile J b
  have htop : (⨆ x, chi q x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le hM)
  let m := (⨆ x, chi q x).toReal
  obtain ⟨hm₁, hm₂⟩ := one_le_toReal_chi_le_toReal_iSup q o htop
  have hm : 0 < m := zero_lt_one.trans_le (hm₁.trans hm₂)
  let α := (4 * m ^ 2)⁻¹
  have hα : 0 < α := by dsimp [α]; positivity
  let T := max 0 (4 * m ^ 2 * Real.log (1 + (chi q o).toReal / m ^ 2))
  let C := Real.exp (α * T)
  have hC : 1 ≤ C := Real.one_le_exp_iff.mpr (mul_nonneg hα.le (le_max_left ..))
  refine ⟨α, C, hα, (Real.exp_pos _).le, fun u hu n => ?_⟩
  let E : Set (Config V) := {ω | (n : ℕ∞) ≤ (cluster ω o).encard}
  have hE : MeasurableSet E := measurableSet_le_encard_cluster o n
  have hUp : IsUpperSet E := by
    intro ω η hωη hω
    refine hω.trans (Set.encard_le_encard fun x hx => ?_)
    exact (mem_cluster_iff η o x).2 (conn_mono hωη ((mem_cluster_iff ω o x).1 hx))
  calc
    _ ≤ (law q).real E :=
      ENNReal.toReal_mono (measure_ne_top _ _) (law_intensityProfile_mono hUp hE J hu)
    _ ≤ C * Real.exp (-α * n) := by
      by_cases hn : T ≤ (n : ℝ)
      · have htail := law_encard_cluster_ge_le_exp q o htop ((le_max_right _ _).trans hn)
        have hconvert :
            {ω : Config V | ENNReal.ofReal (n : ℝ) ≤ ((cluster ω o).encard : ℝ≥0∞)} = E := by
          ext ω
          simp only [E, Set.mem_ofPred_eq, ENNReal.ofReal_natCast]
          rw [← ENat.toENNReal_coe, ENat.toENNReal_le]
        rw [hconvert] at htail
        have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
        have heq : -((n : ℝ) / (4 * m ^ 2)) = -α * n := by dsimp [α]; ring
        rw [heq] at hreal
        exact hreal.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)
      · refine measureReal_le_one.trans ?_
        dsimp [C]
        rw [← Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by nlinarith [le_of_not_ge hn, hα.le])

/-- Every polynomially bounded cluster functional is analytic strictly below an upper
endpoint with uniformly finite susceptibility. -/
theorem analyticOnNhd_integral_cluster_functional {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {R : ℝ}
    (hR₀ : 0 ≤ R) (hR : ∀ u, ∑' v, (J s(u, v) : ℝ) ≤ R)
    {b : ℝ≥0} (hM : ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M)
    (o : V) (f : Set V → ℝ) {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    (hf : ∀ A : Finset V, |f (A : Set V)| ≤ K * ((A.card : ℝ) + 1) ^ m) :
    AnalyticOnNhd ℝ
      (fun β : ℝ => ∫ ω, f (cluster ω o) ∂law (intensityProfile J β.toNNReal))
      (Ioo 0 (b : ℝ)) := by
  classical
  let I := {A : Finset V // o ∈ A}
  let size : I → ℕ := fun A => A.1.card
  let w : I → ℝ := fun A => f (A.1 : Set V)
  let p : ℝ → I → ℝ := fun β A =>
    (law (intensityProfile J β.toNNReal)).real {ω | cluster ω o = (A.1 : Set V)}
  have hrate (A : I) := cluster_internal_boundary_intensity_le J hJ A.1 hR
  choose F hF hreal hbound using fun A : I =>
    exists_differentiable_clusterProbability J A.1 A.2 (hrate A).1
  obtain ⟨α, C, hα, hC, htail⟩ := exists_uniform_real_cluster_tail J b o hM
  have hp (u : ℝ) : Summable (p u) ∧ ∀ A, 0 ≤ p u A :=
    ⟨(summable_real_clusterMass_and_size_le (intensityProfile J u.toNNReal) o).1,
      fun _ => measureReal_nonneg⟩
  have hs (u : ℝ) (hu : u ∈ Ioo 0 (b : ℝ)) (n : ℕ) :
      (∑' i : {i // size i = n}, p u i) ≤ C * Real.exp (-α * n) :=
    ((summable_real_clusterMass_and_size_le (intensityProfile J u.toNNReal) o).2 n).trans
      (htail u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2.le) n)
  have hnorm (A : I) (z : ℂ) (u : ℝ) (hu : u ∈ Ioo 0 (b : ℝ)) (hz : ‖z‖ ≤ u) :
      ‖F A z‖ ≤ Real.exp ((u - z.re) * R * size A) * p u A := by
    have hu' := Real.coe_toNNReal u hu.1.le
    have hz' : ‖z‖ ≤ (u.toNNReal : ℝ) := by rwa [hu']
    have h := hbound A z u.toNNReal hz'
    rw [hu'] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ((hp u).2 A))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrate A).2
      (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz))
  have hana := analyticOnNhd_re_tsum_of_cluster_bound size F p w m hR₀ hα hC hK
    (fun i => hf i.1) hF (fun u _ => hp u) hs hnorm
  intro β hβ
  apply (hana β hβ).congr
  filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with u hu
  have hu' := Real.coe_toNNReal u hu.1.le
  have hp' : u.toNNReal ≤ b := Real.toNNReal_le_iff_le_coe.mpr hu.2.le
  obtain ⟨M, hM⟩ := hM
  have hχ : chi (intensityProfile J u.toNNReal) o ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top
      ((chi_mono (fun e => intensityProfile_mono J hp' e) o).trans (hM o))
  have hfin : ∀ᵐ ω ∂law (intensityProfile J u.toNNReal), (cluster ω o).Finite := by
    rw [ae_iff]
    exact law_cluster_infinite_eq_zero_of_chi_ne_top _ o hχ
  have hw := summable_pow_mul_exp_mul_of_size_mass_le size (p u) (hp u).1 (hp u).2
    hC hα (hs u hu) m
  have hw' : Summable fun A : I => ‖w A‖ * p u A := by
    refine Summable.of_nonneg_of_le (fun A => mul_nonneg (norm_nonneg _) ((hp u).2 A))
      (fun A => ?_) ((by simpa only [zero_mul, Real.exp_zero, mul_one] using hw :
        Summable fun A => ((size A : ℝ) + 1) ^ m * p u A).mul_left K)
    rw [Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf A.1) ((hp u).2 A)
  rw [integral_cluster_eq_tsum_of_summable _ o f hfin hw']
  have hc (A : I) : F A u = (p u A : ℂ) := by
    have h := hreal A u.toNNReal
    change F A ((u.toNNReal : ℝ) : ℂ) = _ at h
    rw [hu'] at h
    exact h
  simp_rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rfl

/-- All cluster-size moments are analytic on the open interval below a uniformly
subcritical endpoint. -/
theorem analyticOnNhd_integral_clusterCard_pow {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {R : ℝ}
    (hR₀ : 0 ≤ R) (hR : ∀ u, ∑' v, (J s(u, v) : ℝ) ≤ R)
    {b : ℝ≥0} (hM : ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M)
    (o : V) (m : ℕ) :
    AnalyticOnNhd ℝ
      (fun β : ℝ => ∫ ω, ((cluster ω o).ncard : ℝ) ^ m ∂law (intensityProfile J β.toNNReal))
      (Ioo 0 (b : ℝ)) := by
  apply analyticOnNhd_integral_cluster_functional J hJ hR₀ hR hM o
    (fun A => (A.ncard : ℝ) ^ m) zero_le_one m
  intro A
  rw [abs_of_nonneg (by positivity), one_mul, Set.ncard_coe_finset]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _

/-- The isolated-root sprinkling bound also lower-bounds the susceptibility increment. -/
theorem chi_add_law_isolated_mul_le_chi_intensity_add {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (β δ : ℝ≥0) {x y : V} (hxy : x ≠ y) :
    chi (intensityProfile J β) x +
        law (intensityProfile J β) {ω | cluster ω x = {x}} *
          law (intensityProfile J δ) {ω | s(x, y) ∈ ω} ≤
      chi (intensityProfile J (β + δ)) x := by
  classical
  rw [chi_eq_tsum_tau, chi_eq_tsum_tau,
    tsum_eq_add_tsum_ite (f := fun v => tau (intensityProfile J β) x v) y,
    tsum_eq_add_tsum_ite (f := fun v => tau (intensityProfile J (β + δ)) x v) y,
    add_right_comm]
  refine add_le_add (tau_add_law_isolated_mul_le_tau_intensity_add J β δ hxy) ?_
  exact tsum_le_tsum fun v => by
    by_cases hv : v = y
    · simp [hv]
    · simpa only [ite_eq_right hv] using
        tau_mono (fun e => intensityProfile_mono J le_self_add e) x v

/-- A transitive intensity profile has the same total intensity in every row. -/
theorem real_intensity_row_eq_of_transitive {V : Type*} (J : Sym2 V → ℝ≥0)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, J (Sym2.map σ e) = J e)
    (o u : V) :
    (∑' v, (J s(u, v) : ℝ)) = ∑' v, (J s(o, v) : ℝ) := by
  obtain ⟨σ, hσ, hσJ⟩ := hT o u
  rw [← σ.tsum_eq (fun v => (J s(u, v) : ℝ))]
  apply tsum_congr
  intro v
  exact congrArg (fun j : ℝ≥0 => (j : ℝ))
    (by simpa only [Sym2.map_mk, hσ] using hσJ s(o, v))

/-- On a transitive model the analyticity interval extends to the critical intensity. -/
theorem analyticOnNhd_integral_cluster_functional_of_transitive {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, J (Sym2.map σ e) = J e)
    (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) (o : V) (f : Set V → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    (hf : ∀ A : Finset V, |f (A : Set V)| ≤ K * ((A.card : ℝ) + 1) ^ m) :
    AnalyticOnNhd ℝ
      (fun β : ℝ => ∫ ω, f (cluster ω o) ∂law (intensityProfile J β.toNNReal))
      {β | 0 < β ∧ (β.toNNReal : ℝ≥0∞) < rootCriticalIntensity J o} := by
  intro β hβ
  obtain ⟨hβ₀, hβc⟩ := hβ
  obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβc
  have hmem : β ∈ Ioo 0 (b : ℝ) :=
    ⟨hβ₀, by simpa only [Real.coe_toNNReal β hβ₀.le] using
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hβb))⟩
  let R := ∑' v, (J s(o, v) : ℝ)
  have hR₀ : 0 ≤ R := tsum_nonneg fun _ => NNReal.coe_nonneg _
  have hR (u : V) : (∑' v, (J s(u, v) : ℝ)) ≤ R :=
    (real_intensity_row_eq_of_transitive J hT o u).le
  exact analyticOnNhd_integral_cluster_functional J hJ hR₀ hR
    (exists_nnreal_bound_chi_of_lt_rootCriticalIntensity J hT hJ hb) o f hK m hf β hmem

/-- A range bound on each step of a walk bounds the displacement by the length of the
walk, with the diagonal value included for a pseudodistance with no zero-diagonal premise. -/
theorem walk_displacement_le {V : Type*} {G : SimpleGraph V}
    (ρ : V → V → ℝ≥0) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {r : ℝ≥0} (hstep : ∀ {x y}, G.Adj x y → ρ x y ≤ r)
    {x y : V} (p : G.Walk x y) :
    ρ x y ≤ (p.length : ℝ≥0) * r + ρ y y := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
      calc
        ρ u w ≤ ρ u v + ρ v w := htri u v w
        _ ≤ r + ((p.length : ℝ≥0) * r + ρ w w) := add_le_add (hstep huv) ih
        _ = _ := by simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]; ring

/-- The finite-range restriction holds almost surely for every open edge. -/
theorem ae_intensity_open_imp_nonzero {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (β : ℝ≥0) :
    ∀ᵐ ω ∂law (intensityProfile J β), ∀ e ∈ ω, J e ≠ 0 := by
  rw [ae_all_iff]
  intro e
  by_cases he : J e = 0
  · rw [ae_iff]
    simp [he, law, PercLib.Probability.prodBernoulli_setOf_mem, intensityProfile]
  · exact ae_of_all _ fun _ _ => he

/-- Finite-range paths in a finite cluster bound every displacement from its root by a
linear function of the cluster size. -/
theorem displacement_le_of_mem_finite_cluster {V : Type*} (ρ : V → V → ℝ≥0)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {r : ℝ≥0} {ω : Config V}
    (hstep : ∀ x y, s(x, y) ∈ ω → ρ x y ≤ r) {o x : V}
    (hx : x ∈ cluster ω o) (hfin : (cluster ω o).Finite) :
    ρ o x ≤ ((cluster ω o).ncard : ℝ≥0) * r + ρ o o := by
  let A := cluster ω o
  have ho : o ∈ A := SimpleGraph.Reachable.refl o
  have hconn := ((cluster_eq_iff_forall_localConn ω ho).mp rfl).1 x hx
  have hreach := (mem_localConn_iff_reachable ho hx ω).mp hconn
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hl := hp.length_lt_enatCard
  rw [ENat.card_coe_set_eq, hfin.encard_eq_coe] at hl
  have hlen : p.length ≤ A.ncard := (ENat.natCast_lt_natCast.mp hl).le
  have hρ := walk_displacement_le (ρ := fun a b : A => ρ (b : V) a)
    (fun a b c => by simpa only [add_comm] using htri (c : V) b a)
    (fun {a b} hab => hstep b a ((openGraph_adj_iff ω b a).mp hab.symm).1) p.reverse
  rw [SimpleGraph.Walk.length_reverse] at hρ
  exact hρ.trans
    (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)) le_rfl)

/-- Finite-range spatial moments are analytic on the same subcritical interval. -/
theorem analyticOnNhd_tsum_spatial_moment {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {R : ℝ}
    (hR₀ : 0 ≤ R) (hR : ∀ u, ∑' v, (J s(u, v) : ℝ) ≤ R)
    {b : ℝ≥0} (hM : ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M)
    (ρ : V → V → ℝ≥0) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (r : ℝ≥0) (hr : ∀ x y, r < ρ x y → J s(x, y) = 0) (o : V) (m : ℕ) :
    AnalyticOnNhd ℝ
      (fun β : ℝ => ∑' x, ((ρ o x : ℝ) ^ m) * (tau (intensityProfile J β.toNNReal) o x).toReal)
      (Ioo 0 (b : ℝ)) := by
  classical
  let L : ℝ≥0 := r + ρ o o
  let cap (A : Set V) : ℝ≥0 := (L * ((A.ncard : ℝ≥0) + 1)) ^ m
  let f (A : Set V) : ℝ := ∑' x : A, (min ((ρ o x : ℝ≥0) ^ m) (cap A) : ℝ≥0)
  have hf (A : Finset V) : |f (A : Set V)| ≤ (L : ℝ) ^ m * ((A.card : ℝ) + 1) ^ (m + 1) := by
    rw [abs_of_nonneg (tsum_nonneg fun _ => NNReal.coe_nonneg _)]
    calc
      _ ≤ ∑' _ : (A : Set V), (cap (A : Set V) : ℝ) := by
        exact Summable.tsum_le_tsum (fun _ => by exact_mod_cast min_le_right _ _)
          Summable.of_finite Summable.of_finite
      _ = (A.card : ℝ) * (cap (A : Set V) : ℝ) := by
        simp [tsum_fintype, nsmul_eq_mul]
      _ ≤ _ := by
        simp only [cap, Set.ncard_coe_finset, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_add,
          NNReal.coe_natCast, NNReal.coe_one, mul_pow, pow_succ]
        nlinarith [show (0 : ℝ) ≤ (L : ℝ) ^ m * ((A.card : ℝ) + 1) ^ m by positivity]
  have hana := analyticOnNhd_integral_cluster_functional J hJ hR₀ hR hM o f
    (show 0 ≤ (L : ℝ) ^ m by positivity) (m + 1) hf
  intro β hβ
  apply (hana β hβ).congr
  filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with u hu
  let q := intensityProfile J u.toNNReal
  obtain ⟨M, hM⟩ := hM
  have hχ : chi q o ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top
    ((chi_mono (fun e => intensityProfile_mono J
        (Real.toNNReal_le_iff_le_coe.mpr hu.2.le) e) o).trans (hM o))
  have hfin : ∀ᵐ ω ∂law q, (cluster ω o).Finite := by
    rw [ae_iff]
    exact law_cluster_infinite_eq_zero_of_chi_ne_top q o hχ
  let H : Config V → ℝ≥0∞ := fun ω =>
    ∑' x, (conn o x).indicator (fun _ => ((ρ o x : ℝ≥0∞) ^ m)) ω
  have hH : Measurable H :=
    Measurable.tsum fun x => measurable_const.indicator (measurableSet_conn o x)
  have hH_eq : ∀ᵐ ω ∂law q, H ω = ENNReal.ofReal (f (cluster ω o)) := by
    filter_upwards [hfin, ae_intensity_open_imp_nonzero J u.toNNReal] with ω hω hnonzero
    let A := cluster ω o
    let _ : Finite A := hω
    have hd (x : A) : ρ o x ≤ L * ((A.ncard : ℝ≥0) + 1) := by
      have hs := displacement_le_of_mem_finite_cluster ρ htri
        (fun x y he => le_of_not_gt fun hgt => hnonzero _ he (hr x y hgt)) x.2 hω
      apply hs.trans
      dsimp [L]
      exact_mod_cast (show (A.ncard : ℝ) * (r : ℝ) + (ρ o o : ℝ) ≤
        ((r : ℝ) + (ρ o o : ℝ)) * ((A.ncard : ℝ) + 1) by
          nlinarith [NNReal.coe_nonneg r, NNReal.coe_nonneg (ρ o o),
            mul_nonneg (NNReal.coe_nonneg (ρ o o)) (Nat.cast_nonneg A.ncard)])
    have hcap (x : A) : min ((ρ o x : ℝ≥0) ^ m) (cap A) = (ρ o x : ℝ≥0) ^ m :=
      min_eq_left (pow_le_pow_left' (hd x) _)
    change H ω = ENNReal.ofReal (f A)
    have hterm (x : V) : (conn o x).indicator (fun _ => ((ρ o x : ℝ≥0∞) ^ m)) ω =
        A.indicator (fun x => ((ρ o x : ℝ≥0∞) ^ m)) x := by
      have he : ω ∈ conn o x ↔ x ∈ A := (mem_cluster_iff ω o x).symm
      by_cases h : x ∈ A <;> simp [Set.indicator, h, he]
    simp only [H, hterm, ← tsum_subtype, f, hcap]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => NNReal.coe_nonneg _) Summable.of_finite]
    simp [← ENNReal.coe_pow]
  have htop : ∀ᵐ ω ∂law q, H ω < ⊤ := hH_eq.mono fun _ he =>
    he ▸ ENNReal.ofReal_lt_top
  have hnonneg (A : Set V) : 0 ≤ f A := tsum_nonneg fun _ => NNReal.coe_nonneg _
  have hreal : (fun ω => f (cluster ω o)) =ᵐ[law q] fun ω => (H ω).toReal :=
    hH_eq.mono fun ω he => by
      change f (cluster ω o) = (H ω).toReal
      rw [he, ENNReal.toReal_ofReal (hnonneg _)]
  change (∫ ω, f (cluster ω o) ∂law q) = _
  rw [integral_congr_ae hreal, integral_toReal hH.aemeasurable htop]
  unfold H
  rw [lintegral_tsum (fun x => (measurable_const.indicator (measurableSet_conn o x)).aemeasurable)]
  simp only [lintegral_indicator (measurableSet_conn o _), setLIntegral_const]
  rw [ENNReal.tsum_toReal_eq]
  · simp [q, tau, ENNReal.toReal_mul, ENNReal.toReal_pow]
  · intro x
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.coe_ne_top)) (measure_ne_top _ _)

/-- The expected finite cardinality agrees with susceptibility whenever the latter is finite. -/
theorem integral_ncard_cluster_eq_toReal_chi {V : Type*} [Countable V]
    (q : Sym2 V → unitInterval) (o : V) (hχ : chi q o ≠ ⊤) :
    (∫ ω, ((cluster ω o).ncard : ℝ) ∂law q) = (chi q o).toReal := by
  let X : Config V → ℝ≥0∞ := fun ω => (cluster ω o).encard
  have hm : Measurable X := (measurable_of_countable _).comp (measurable_encard_cluster o)
  have hfin : ∀ᵐ ω ∂law q, (cluster ω o).Finite := by
    rw [ae_iff]
    exact law_cluster_infinite_eq_zero_of_chi_ne_top q o hχ
  change _ = (∫⁻ ω, X ω ∂law q).toReal
  rw [← integral_toReal hm.aemeasurable (ae_lt_top hm hχ)]
  apply integral_congr_ae
  filter_upwards [hfin] with ω hω
  change _ = (((cluster ω o).encard : ℝ≥0∞)).toReal
  rw [hω.encard_eq_coe]
  simp [Set.ncard_def]

/-- The isolated-root probability is positive for a summable intensity kernel. -/
theorem law_intensity_isolated_pos {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {R : ℝ}
    (hR : ∀ u, ∑' v, (J s(u, v) : ℝ) ≤ R) (β : ℝ≥0) (o : V) :
    0 < law (intensityProfile J β) {ω | cluster ω o = {o}} := by
  classical
  have h : Summable fun p : {p : V × V // p.1 ∈ ({o} : Set V) ∧ p.2 ∉ ({o} : Set V)} =>
      (J s(p.1.1, p.1.2) : ℝ) := by
    have h' := (cluster_internal_boundary_intensity_le J hJ {o} hR).1
    let C : Set V := ↑({o} : Finset V)
    change Summable fun p : {p : V × V // p.1 ∈ C ∧ p.2 ∉ C} =>
      (J s(p.1.1, p.1.2) : ℝ) at h'
    exact Eq.mp (congrArg (fun S : Set V =>
      Summable fun p : {p : V × V // p.1 ∈ S ∧ p.2 ∉ S} =>
        (J s(p.1.1, p.1.2) : ℝ)) (Finset.coe_singleton o)) h'
  rw [law_cluster_eq_mul_exponential_boundary J β (mem_singleton o) h]
  have hi : {ω : Config V | ∀ y ∈ ({o} : Set V), ω ∈ localConn {o} o y} = univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_singleton_iff, forall_eq, mem_univ, iff_true]
    rw [localConn_self (mem_singleton o)]
    exact mem_univ ω
  rw [hi, measure_univ, one_mul]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- A positive incident edge yields a strictly positive susceptibility derivative
throughout the subcritical interval. -/
theorem deriv_toReal_chi_intensity_pos {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) {R : ℝ}
    (hR₀ : 0 ≤ R) (hR : ∀ u, ∑' v, (J s(u, v) : ℝ) ≤ R)
    {b : ℝ≥0} (hM : ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M)
    {o y : V} (hoy : o ≠ y) (hj : 0 < J s(o, y)) {β : ℝ} (hβ : β ∈ Ioo 0 (b : ℝ)) :
    0 < deriv (fun u : ℝ => (chi (intensityProfile J u.toNNReal) o).toReal) β := by
  let g := fun u : ℝ => (chi (intensityProfile J u.toNNReal) o).toReal
  have hχ (u : ℝ) (hu : u ≤ (b : ℝ)) : chi (intensityProfile J u.toNNReal) o ≠ ⊤ := by
    obtain ⟨M, hM⟩ := hM
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top
      ((chi_mono (fun e => intensityProfile_mono J (Real.toNNReal_le_iff_le_coe.mpr hu) e) o).trans
        (hM o))
  have hg : HasDerivAt g (deriv g β) β := by
    apply DifferentiableAt.hasDerivAt
    apply AnalyticAt.differentiableAt
    apply (analyticOnNhd_integral_clusterCard_pow J hJ hR₀ hR hM o 1 β hβ).congr
    filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with u hu
    simpa only [pow_one, g] using integral_ncard_cluster_eq_toReal_chi _ o (hχ u hu.2.le)
  let A := (law (intensityProfile J β.toNNReal)).real {ω | cluster ω o = {o}}
  let j := (J s(o, y) : ℝ)
  have hA : 0 < A := ENNReal.toReal_pos
    (law_intensity_isolated_pos J hJ hR β.toNNReal o).ne' (measure_ne_top _ _)
  have hj' : 0 < j := hj
  have hD : HasDerivAt (fun t : ℝ => A * (1 - Real.exp (-(t * j)))) (A * j) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const j
    have h' := ((hasDerivAt_const 0 (1 : ℝ)).sub h.neg.exp).const_mul A
    simpa using h'
  refine (mul_pos hA hj').trans_le
    (le_of_tendsto_of_tendsto hD.tendsto_slope_zero_right hg.tendsto_slope_zero_right ?_)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (b : ℝ) - β :=
    (gt_mem_nhds (show (0 : ℝ) < (b : ℝ) - β from sub_pos.mpr hβ.2)).filter_mono inf_le_left
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht htb
  have ht₀ : 0 < t := ht
  have htβ : β + t < (b : ℝ) := by linarith
  have h := chi_add_law_isolated_mul_le_chi_intensity_add J β.toNNReal t.toNNReal hoy
  have hadd : β.toNNReal + t.toNNReal = (β + t).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal β hβ.1.le, Real.coe_toNNReal t ht₀.le,
      Real.coe_toNNReal _ (by positivity [hβ.1])]
  rw [hadd] at h
  have hreal := ENNReal.toReal_mono (hχ (β + t) htβ.le) h
  rw [ENNReal.toReal_add (hχ β hβ.2.le)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul] at hreal
  have he : (law (intensityProfile J t.toNNReal)).real {ω | s(o, y) ∈ ω} =
      1 - Real.exp (-(t * j)) := by
    rw [measureReal_def, law, PercLib.Probability.prodBernoulli_setOf_mem, ENNReal.coe_toReal]
    simp [intensityProfile, Real.coe_toNNReal t ht₀.le, j]
  have hle : g β + A * (1 - Real.exp (-(t * j))) ≤ g (β + t) := by
    simpa only [← measureReal_def, he, g, A] using hreal
  simp only [zero_add, zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero,
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (by linarith)) (inv_nonneg.mpr ht₀.le)

/-- A nonzero transitive kernel with zero diagonal has strictly increasing susceptibility
and a positive susceptibility derivative below its critical intensity. -/
theorem strictMonoOn_and_deriv_pos_toReal_chi_of_transitive {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0) (hdiag : ∀ x, J s(x, x) = 0) (hJ₀ : J ≠ 0)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, J (Sym2.map σ e) = J e)
    (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) (o : V) :
    let D := {β : ℝ | 0 < β ∧ (β.toNNReal : ℝ≥0∞) < rootCriticalIntensity J o}
    let g := fun β : ℝ => (chi (intensityProfile J β.toNNReal) o).toReal
    StrictMonoOn g D ∧ ∀ β ∈ D, 0 < deriv g β := by
  let R := ∑' v, (J s(o, v) : ℝ)
  have hR₀ : 0 ≤ R := tsum_nonneg fun _ => NNReal.coe_nonneg _
  have hR (u : V) : (∑' v, (J s(u, v) : ℝ)) ≤ R :=
    (real_intensity_row_eq_of_transitive J hT o u).le
  have hEdge : ∃ y, o ≠ y ∧ 0 < J s(o, y) := by
    by_contra h
    apply hJ₀
    funext e
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨σ, hσ, hσJ⟩ := hT a o
      have hEq : J s(o, σ b) = J s(a, b) := by
        simpa only [Sym2.map_mk, hσ] using hσJ s(a, b)
      rw [← hEq]
      by_cases hb : o = σ b
      · rw [← hb, hdiag]
        rfl
      · exact le_antisymm (le_of_not_gt fun hp => h ⟨σ b, hb, hp⟩) (by positivity)
  obtain ⟨y, hoy, hj⟩ := hEdge
  have hbd (b : ℝ≥0) (hb : (b : ℝ≥0∞) < rootCriticalIntensity J o) :
      ∀ β ∈ Ioo 0 (b : ℝ),
        0 < deriv (fun u : ℝ => (chi (intensityProfile J u.toNNReal) o).toReal) β :=
    fun β hβ => deriv_toReal_chi_intensity_pos J hJ hR₀ hR
      (exists_nnreal_bound_chi_of_lt_rootCriticalIntensity J hT hJ hb) hoy hj hβ
  have hmem {β : ℝ} (hβ₀ : 0 < β) {b : ℝ≥0} (hβb : (β.toNNReal : ℝ≥0∞) < ↑b) :
      β ∈ Ioo 0 (b : ℝ) :=
    ⟨hβ₀, by simpa only [Real.coe_toNNReal β hβ₀.le] using
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hβb))⟩
  refine ⟨?_, ?_⟩
  · intro s hs t ht hst
    obtain ⟨hs₀, _⟩ := hs
    obtain ⟨ht₀, htcrit⟩ := ht
    obtain ⟨b, htb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp htcrit
    have ht' := hmem ht₀ htb
    have hs' : s ∈ Ioo 0 (b : ℝ) := ⟨hs₀, hst.trans ht'.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (b : ℝ))
      (fun u hu =>
        (differentiableAt_of_deriv_ne_zero (hbd b hb u hu).ne').continuousAt.continuousWithinAt)
      (fun u hu => hbd b hb u (interior_subset hu)) hs' ht' hst
  · intro β hβ
    obtain ⟨hβ₀, hβcrit⟩ := hβ
    obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβcrit
    exact hbd b hb β (hmem hβ₀ hβb)

/-- The cluster-size moments of a transitive model are analytic at every positive
subcritical intensity. -/
theorem analyticOnNhd_integral_clusterCard_pow_of_transitive {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, J (Sym2.map σ e) = J e)
    (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ)) (o : V) (m : ℕ) :
    AnalyticOnNhd ℝ
      (fun β : ℝ => ∫ ω, ((cluster ω o).ncard : ℝ) ^ m ∂law (intensityProfile J β.toNNReal))
      {β | 0 < β ∧ (β.toNNReal : ℝ≥0∞) < rootCriticalIntensity J o} := by
  apply analyticOnNhd_integral_cluster_functional_of_transitive J hT hJ o
    (fun A => (A.ncard : ℝ) ^ m) zero_le_one m
  intro A
  rw [abs_of_nonneg (by positivity), one_mul, Set.ncard_coe_finset]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _

/-- The finite-range spatial moments of a transitive model are analytic at every positive
subcritical intensity. -/
theorem analyticOnNhd_tsum_spatial_moment_of_transitive {V : Type*} [Countable V]
    (J : Sym2 V → ℝ≥0)
    (hT : ∀ x y : V, ∃ σ : V ≃ V, σ x = y ∧ ∀ e, J (Sym2.map σ e) = J e)
    (hJ : ∀ u, Summable fun v => (J s(u, v) : ℝ))
    (ρ : V → V → ℝ≥0) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (r : ℝ≥0) (hr : ∀ x y, r < ρ x y → J s(x, y) = 0) (o : V) (m : ℕ) :
    AnalyticOnNhd ℝ
      (fun β : ℝ => ∑' x, ((ρ o x : ℝ) ^ m) * (tau (intensityProfile J β.toNNReal) o x).toReal)
      {β | 0 < β ∧ (β.toNNReal : ℝ≥0∞) < rootCriticalIntensity J o} := by
  intro β hβ
  obtain ⟨hβ₀, hβc⟩ := hβ
  obtain ⟨b, hβb, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβc
  have hmem : β ∈ Ioo 0 (b : ℝ) :=
    ⟨hβ₀, by simpa only [Real.coe_toNNReal β hβ₀.le] using
      (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hβb))⟩
  let R := ∑' v, (J s(o, v) : ℝ)
  have hR₀ : 0 ≤ R := tsum_nonneg fun _ => NNReal.coe_nonneg _
  have hR (u : V) : (∑' v, (J s(u, v) : ℝ)) ≤ R :=
    (real_intensity_row_eq_of_transitive J hT o u).le
  exact analyticOnNhd_tsum_spatial_moment J hJ hR₀ hR
    (exists_nnreal_bound_chi_of_lt_rootCriticalIntensity J hT hJ hb) ρ htri r hr o m β hmem

end PercLib.Percolation.Bond
