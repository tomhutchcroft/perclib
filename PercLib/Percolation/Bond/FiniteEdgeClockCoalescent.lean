/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Order.Setoid.Basic
public import PercLib.Percolation.Bond.PartitionDerivative
public import PercLib.Probability.Characterization
public import PercLib.Probability.Exploration.Transcript
public import PercLib.Probability.Superposition

/-!
# Finite edge-clock coalescent

The open bonds at a nonnegative time are a Bernoulli snapshot of independent
rate-one clocks. Superposing independent snapshots adds their times.

## Main results

* `law_edgeClock_union`: independent rate-one snapshots compose by union.
* `map_expMeasure_pi_rung_eq_prodBernoulli`: the clock interpretation of
  a finite snapshot, applicable in particular to the nonloop bond index.
* `law_edgeClock_partition_add`: composition of the partition transitions.
* `law_edgeClock_no_crossing`: the first crossing ring has rate equal to the
  product of the two block sizes.
* `edgeClock_expectation_derivative`: smooth averaged expectations and the
  generator, including the time-zero right derivative, for any initial law.
* `law_edgeClock_partition_eq_map_expMeasure`: the state law from independent
  clocks agrees with the snapshot construction.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open PercLib.Probability.FiniteProfile
open scoped NNReal ENNReal

namespace PercLib.Percolation.Bond

variable {V I : Type*}

/-- Superposing rate-one snapshots adds their time parameters, including time zero. -/
theorem law_edgeClock_union (s t : ℝ≥0) :
    ((law (intensityProfile (fun _ : Sym2 V => 1) s)).prod
      (law (intensityProfile (fun _ => 1) t))).map (fun ω => ω.1 ∪ ω.2) =
    law (intensityProfile (fun _ : Sym2 V => 1) (s + t)) := by
  rw [law, law, law, Probability.prodBernoulli_prod_map_union]
  congr 1
  funext e
  apply Subtype.ext
  change 1 - (1 - (1 - Real.exp (-(s : ℝ) * 1))) *
    (1 - (1 - Real.exp (-(t : ℝ) * 1))) = 1 - Real.exp (-((s + t : ℝ≥0) : ℝ) * 1)
  simp only [mul_one, sub_sub_cancel, NNReal.coe_add, neg_add_rev, Real.exp_add]
  rw [mul_comm (Real.exp (-(s : ℝ)))]

/-- Thresholding a finite family of independent rate-one exponential clocks at
time `t` produces the Bernoulli law with opening probability `1 - exp (-t)`. -/
theorem map_expMeasure_pi_rung_eq_prodBernoulli [Fintype I] (t : ℝ≥0)
    (p : unitInterval) (hp : (p : ℝ) = 1 - Real.exp (-(t : ℝ))) :
    (Measure.pi (fun _ : I => expMeasure 1)).map
      (fun x : I → ℝ => {i | x i ≤ (t : ℝ)}) = Probability.prodBernoulli (fun _ => p) := by
  classical
  let μ := expMeasure 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  let f := fun x : I → ℝ => {i | x i ≤ (t : ℝ)}
  have hf : Measurable f :=
    Measurable.of_mem fun i =>
      measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply i) measurable_const)
  have : IsProbabilityMeasure ((Measure.pi (fun _ : I => μ)).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  change (Measure.pi (fun _ : I => μ)).map f = _
  apply Probability.eq_prodBernoulli_of_subset _ _
  intro F
  rw [Measure.map_apply hf (Probability.measurableSet_setOf_finset_coe_subset F)]
  let B := fun i : I => if i ∈ F then Iic (t : ℝ) else univ
  have hB : f ⁻¹' {ω | (F : Set I) ⊆ ω} = univ.pi B := by
    ext x
    change (∀ i ∈ F, x i ≤ (t : ℝ)) ↔ _
    simp only [mem_pi, mem_univ, forall_const]
    constructor
    · intro h i
      by_cases hi : i ∈ F <;> simp [B, hi, h]
    · intro h i hi
      simpa [B, hi] using h i
  have hcdf : μ (Iic (t : ℝ)) = (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [← ofReal_cdf]
    change ENNReal.ofReal (cdf (expMeasure 1) (t : ℝ)) = _
    rw [cdf_expMeasure_eq zero_lt_one]
    simp only [t.coe_nonneg, ite_true, one_mul, ← hp]
    change ENNReal.ofReal (((unitInterval.toNNReal p : ℝ≥0) : ℝ)) = _
    exact ENNReal.ofReal_coe_nnreal
  rw [hB, Measure.pi_pi]
  calc
    _ = ∏ i ∈ F, μ (B i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      simp [B, hi]
    _ = _ := Finset.prod_congr rfl (fun i hi => by simp only [B, hi, ite_true, hcdf])

/-- The rate-one bond snapshot restricted to nonloops is the law of the
independent exponential clocks indexed by distinct unordered pairs. -/
theorem law_edgeClock_preimage_nonloop [Fintype V] (t : ℝ≥0) :
    let S : Set (Sym2 V) := {e | ¬ e.IsDiag}
    letI := Fintype.ofFinite S
    (law (intensityProfile (fun _ : Sym2 V => 1) t)).map
      (fun ω => (Subtype.val ⁻¹' ω : Set S)) =
    (Measure.pi (fun _ : S => expMeasure 1)).map
      (fun x => {e | x e ≤ (t : ℝ)}) := by
  classical
  intro S
  rw [law, Probability.prodBernoulli_map_preimage_val _ S]
  symm
  let p : unitInterval := ⟨1 - Real.exp (-(t : ℝ)),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)),
    sub_le_self _ (Real.exp_pos _).le⟩
  convert map_expMeasure_pi_rung_eq_prodBernoulli t p rfl using 2
  funext e
  apply Subtype.ext
  change 1 - Real.exp (-(t : ℝ) * 1) = 1 - Real.exp (-(t : ℝ))
  rw [mul_one]

/-- Diagonal coordinates are irrelevant when passing from a snapshot to its open graph. -/
theorem openGraph_image_preimage_nonloop (ω : Config V) :
    openGraph (Subtype.val '' (Subtype.val ⁻¹' ω : Set {e : Sym2 V // ¬ e.IsDiag})) =
      openGraph ω := by
  ext a b
  simp only [openGraph_adj_iff, mem_image, mem_preimage]
  constructor
  · rintro ⟨⟨e, he, heq⟩, hab⟩
    exact ⟨heq ▸ he, hab⟩
  · rintro ⟨he, hab⟩
    exact ⟨⟨⟨s(a, b), fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩, he, rfl⟩, hab⟩

private theorem reachableSetoid_le_of_adj (G : SimpleGraph V) (P : Setoid V)
    (h : ∀ a b, G.Adj a b → P a b) : G.reachableSetoid ≤ P := by
  intro a b hab
  change G.Reachable a b at hab
  rw [reachable_iff_reflTransGen] at hab
  induction hab with
  | refl => exact P.iseqv.refl a
  | tail _ hadj ih => exact P.iseqv.trans ih (h _ _ hadj)

private theorem reachableSetoid_mono {G H : SimpleGraph V} (h : G ≤ H) :
    G.reachableSetoid ≤ H.reachableSetoid :=
  reachableSetoid_le_of_adj G _ (fun _ _ ha => (h ha).reachable)

/-- Joining the connectivity partitions of two snapshots agrees with opening their union. -/
theorem reachableSetoid_openGraph_union (ω η : Config V) :
    (openGraph (ω ∪ η)).reachableSetoid =
      (openGraph ω).reachableSetoid ⊔ (openGraph η).reachableSetoid := by
  change (SimpleGraph.fromEdgeSet (ω ∪ η)).reachableSetoid = _
  rw [SimpleGraph.fromEdgeSet_union]
  apply le_antisymm
  · apply reachableSetoid_le_of_adj
    intro a b hab
    rcases hab with hab | hab
    · exact (le_sup_left : (openGraph ω).reachableSetoid ≤ _) hab.reachable
    · exact (le_sup_right : (openGraph η).reachableSetoid ≤ _) hab.reachable
  · exact sup_le (reachableSetoid_mono le_sup_left) (reachableSetoid_mono le_sup_right)

/-- Inserting a pair whose endpoints are already in the same block does not
change the partition. -/
theorem sup_reachableSetoid_singleton_eq_of_rel (P : Setoid V) (a b : V) (hab : P a b) :
    P ⊔ (openGraph {s(a, b)}).reachableSetoid = P := by
  apply sup_eq_left.mpr
  apply reachableSetoid_le_of_adj
  intro x y hxy
  obtain ⟨h, _⟩ := (openGraph_adj_iff _ _ _).mp hxy
  rcases Sym2.eq_iff.mp (mem_singleton_iff.mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact P.iseqv.symm hab

/-- The rate-one snapshot integral is smoothly extendable across time zero
by its finite expectation polynomial composed with the exponential. -/
theorem contDiffOn_integral_edgeClock [Fintype V] (F : Config V → ℝ) :
    ContDiffOn ℝ ⊤
      (fun t : ℝ => ∫ ω, F ω ∂law (intensityProfile (fun _ => 1) (t.toNNReal))) (Ici 0) := by
  classical
  let H := fun t : ℝ =>
    expectation (E := Sym2 V) (fun _ => 1 - Real.exp (-t)) (fun ω => F (toSet ω))
  have hH : ContDiff ℝ ⊤ H := by
    dsimp only [H, expectation, weight]
    apply ContDiff.sum
    intro ω _
    apply contDiff_const.mul
    apply contDiff_prod
    intro e _
    cases ω e <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  apply hH.contDiffOn.congr
  intro t ht
  have h₀ : 0 ≤ t := ht
  rw [law, integral_prodBernoulli_eq_expectation]
  simp only [H, intensityProfile, Real.coe_toNNReal _ h₀, NNReal.coe_one, mul_one]

open Classical in
/-- The derivative on the nonnegative time domain, including its right derivative
at zero, is the expectation of one-ring increments. -/
theorem hasDerivWithinAt_integral_edgeClock [Fintype V] (F : Config V → ℝ)
    (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ ω, F ω ∂law (intensityProfile (fun _ => 1) (u.toNNReal)))
      (∫ ω, ∑ e : Sym2 V, if e ∈ ω then 0 else F (insert e ω) - F ω
        ∂law (intensityProfile (fun _ => 1) t)) (Ici 0) t := by
  classical
  let p := fun u : ℝ => intensityProfile (fun _ : Sym2 V => 1) (u.toNNReal)
  have hp (u : ℝ) (hu : u ∈ Ici 0) (e : Sym2 V) : (p u e : ℝ) = 1 - Real.exp (-u) := by
    have hu' : 0 ≤ u := hu
    simp [p, intensityProfile, Real.coe_toNNReal _ hu']
  have hd : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) (Real.exp (-(t : ℝ))) t := by
    simpa using (((hasDerivAt_id (t : ℝ)).neg.exp).const_sub 1)
  have h := integral_hasDerivWithinAt (E := Sym2 V)
    (fun _ u => 1 - Real.exp (-u)) (fun _ => Real.exp (-(t : ℝ))) t (fun _ => hd)
    p (Ici 0) (hp t t.coe_nonneg) hp F
  have hpt : p t = intensityProfile (fun _ : Sym2 V => 1) t := by
    simp [p]
  rw [hpt] at h
  change HasDerivWithinAt (fun u => ∫ ω, F ω ∂Probability.prodBernoulli (p u)) _ _ _
  refine h.congr_deriv ?_
  rw [law, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← one_sub_mul_integral_insert_sub]
  congr 1
  simp [intensityProfile]

open Classical in
/-- The fiber over a distinct unordered pair of labels contains exactly one bond
for each choice of a vertex from each of its two fibers. -/
theorem card_filter_sym2_map_eq_mul [Fintype V] [DecidableEq I] (f : V → I)
    {A B : I} (hAB : A ≠ B) :
    (Finset.univ.filter fun e : Sym2 V => Sym2.map f e = s(A, B)).card =
      (Finset.univ.filter fun a => f a = A).card * (Finset.univ.filter fun b => f b = B).card := by
  classical
  let U := Finset.univ.filter fun a => f a = A
  let W := Finset.univ.filter fun b => f b = B
  let edge := fun p : V × V => s(p.1, p.2)
  have hF : (Finset.univ.filter fun e : Sym2 V => Sym2.map f e = s(A, B)) =
      (U ×ˢ W).image edge := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk,
        Finset.mem_image, Prod.exists, Finset.mem_product, U, W, edge, Sym2.eq_iff]
      constructor
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact ⟨a, b, ⟨ha, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨b, a, ⟨hb, ha⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨x, y, ⟨hx, hy⟩, h | h⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact Or.inl ⟨hx, hy⟩
        · obtain ⟨rfl, rfl⟩ := h
          exact Or.inr ⟨hy, hx⟩
  rw [hF, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, _⟩
  · exact Prod.ext ha hb
  · have h₁ : f a = A := (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
    have h₂ : f d = B := (Finset.mem_filter.mp (Finset.mem_product.mp hcd).2).2
    exact False.elim (hAB (h₁.symm.trans ((congrArg f ha).trans h₂)))

/-- The snapshot transition for a fixed initial partition composes by addition
of times. The two steps on the left use independent bond snapshots. -/
theorem law_edgeClock_partition_add [Fintype V] [MeasurableSpace (Setoid V)]
    (P : Setoid V) (s t : ℝ≥0) :
    ((law (intensityProfile (fun _ : Sym2 V => 1) s)).prod
      (law (intensityProfile (fun _ => 1) t))).map
      (fun ω => (P ⊔ (openGraph ω.1).reachableSetoid) ⊔ (openGraph ω.2).reachableSetoid) =
    (law (intensityProfile (fun _ => 1) (s + t))).map
      (fun ω => P ⊔ (openGraph ω).reachableSetoid) := by
  rw [← law_edgeClock_union s t, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  congr 1
  funext ω
  rw [Function.comp_apply, reachableSetoid_openGraph_union, sup_assoc]

private theorem reachableSetoid_singleton_le_iff (Q : Setoid V) (a b : V) :
    (openGraph {s(a, b)}).reachableSetoid ≤ Q ↔ Q a b := by
  constructor
  · intro h
    apply h
    change (openGraph {s(a, b)}).Reachable a b
    by_cases hab : a = b
    · subst b
      exact Reachable.refl a
    · exact ((openGraph_adj_iff _ _ _).mpr ⟨mem_singleton _, hab⟩).reachable
  · intro hab
    apply reachableSetoid_le_of_adj
    intro x y hxy
    have he := ((openGraph_adj_iff _ _ _).mp hxy).1
    rcases Sym2.eq_iff.mp (mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact Q.iseqv.symm hab

private theorem sup_reachableSetoid_singleton_eq_of_rel_endpoints
    (P : Setoid V) {a b a' b' : V} (ha : P a a') (hb : P b b') :
    P ⊔ (openGraph {s(a, b)}).reachableSetoid =
      P ⊔ (openGraph {s(a', b')}).reachableSetoid := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [reachableSetoid_singleton_le_iff]
    have he := (reachableSetoid_singleton_le_iff
      (P ⊔ (openGraph {s(a', b')}).reachableSetoid) a' b').mp le_sup_right
    let Q := P ⊔ (openGraph {s(a', b')}).reachableSetoid
    have hPQ : P ≤ Q := le_sup_left
    exact Q.iseqv.trans (hPQ ha) (Q.iseqv.trans he (Q.iseqv.symm (hPQ hb)))
  · apply sup_le le_sup_left
    rw [reachableSetoid_singleton_le_iff]
    have he := (reachableSetoid_singleton_le_iff
      (P ⊔ (openGraph {s(a, b)}).reachableSetoid) a b).mp le_sup_right
    let Q := P ⊔ (openGraph {s(a, b)}).reachableSetoid
    have hPQ : P ≤ Q := le_sup_left
    exact Q.iseqv.trans (Q.iseqv.symm (hPQ ha)) (Q.iseqv.trans he (hPQ hb))

private theorem sup_reachableSetoid_insert (P : Setoid V) (ω : Config V) (e : Sym2 V) :
    P ⊔ (openGraph (insert e ω)).reachableSetoid =
      (P ⊔ (openGraph ω).reachableSetoid) ⊔ (openGraph {e}).reachableSetoid := by
  rw [← union_singleton, reachableSetoid_openGraph_union, sup_assoc]

open Classical in
private theorem sum_edgeClock_increments [Fintype V] (P : Setoid V) (F : Setoid V → ℝ)
    (ω : Config V) :
    let R := P ⊔ (openGraph ω).reachableSetoid
    letI := Fintype.ofFinite (Quotient R)
    let size := fun A : Quotient R => ((Finset.univ.filter fun a => Quotient.mk R a = A).card : ℝ)
    let rate := Sym2.lift ⟨fun A B => size A * size B, fun A B => mul_comm (size A) (size B)⟩
    let representative := Sym2.map (fun A : Quotient R => A.out)
    (∑ e : Sym2 V, if e ∈ ω then 0 else F (P ⊔ (openGraph (insert e ω)).reachableSetoid) - F R) =
      ∑ AB ∈ Finset.univ.filter (fun AB : Sym2 (Quotient R) => ¬ AB.IsDiag),
        rate AB * (F (R ⊔ (openGraph {representative AB}).reachableSetoid) - F R) := by
  classical
  intro R size rate representative
  let inst := Fintype.ofFinite (Quotient R)
  let block := Sym2.map (Quotient.mk R)
  have hincrement (e : Sym2 V) :
      (if e ∈ ω then 0 else F (P ⊔ (openGraph (insert e ω)).reachableSetoid) - F R) =
        if (block e).IsDiag then 0
        else F (R ⊔ (openGraph {representative (block e)}).reachableSetoid) - F R := by
    induction e using Sym2.ind with
    | _ a b =>
      have hd : (block s(a, b)).IsDiag ↔ R a b :=
        Sym2.mk_isDiag_iff.trans Quotient.eq'
      by_cases h : R a b
      · rw [ite_eq_left (hd.mpr h), sup_reachableSetoid_insert]
        change (if s(a, b) ∈ ω then 0 else F (R ⊔ (openGraph {s(a, b)}).reachableSetoid) - F R) = _
        rw [sup_reachableSetoid_singleton_eq_of_rel _ _ _ h, sub_self, ite_self]
      · have hclosed : s(a, b) ∉ ω := by
          intro he
          by_cases hab : a = b
          · subst b
            exact h (R.iseqv.refl _)
          · exact h ((le_sup_right : (openGraph ω).reachableSetoid ≤ R)
              ((openGraph_adj_iff _ _ _).mpr ⟨he, hab⟩).reachable)
        rw [ite_eq_right hclosed, ite_eq_right (mt hd.mp h), sup_reachableSetoid_insert]
        let a' := (Quotient.mk R a).out
        let b' := (Quotient.mk R b).out
        change F (R ⊔ (openGraph {s(a, b)}).reachableSetoid) - F R =
          F (R ⊔ (openGraph {s(a', b')}).reachableSetoid) - F R
        rw [sup_reachableSetoid_singleton_eq_of_rel_endpoints R
          (R.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk R a))))
          (R.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk R b))))]
  simp_rw [hincrement]
  rw [← Finset.sum_fiberwise Finset.univ block, Finset.sum_filter]
  refine Finset.sum_congr rfl fun AB _ => ?_
  have hfiber (e) (he : e ∈ Finset.univ.filter (fun e => block e = AB)) :
      block e = AB := (Finset.mem_filter.mp he).2
  by_cases hAB : AB.IsDiag
  · simp only [hAB, not_true_eq_false, ite_false]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [hfiber e he, ite_eq_left hAB]
  · simp only [hAB, not_false_eq_true, ite_true]
    calc
      _ = ∑ e ∈ Finset.univ.filter (fun e => block e = AB),
          (F (R ⊔ (openGraph {representative AB}).reachableSetoid) - F R) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hfiber e he, ite_eq_right hAB]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hr : ((Finset.univ.filter fun e => block e = AB).card : ℝ) = rate AB := by
          induction AB using Sym2.ind with
          | _ A B =>
            have hne := fun hab => hAB (Sym2.mk_isDiag_iff.mpr hab)
            change ((Finset.univ.filter fun e => block e = s(A, B)).card : ℝ) =
              size A * size B
            dsimp only [block, size]
            have he := congrArg (fun n : ℕ => (n : ℝ))
              (card_filter_sym2_map_eq_mul (Quotient.mk R) hne)
            simpa only [Nat.cast_mul] using he
        rw [hr]

open Classical in
/-- For a fixed initial partition, the time derivative of the expectation is
the expected unordered block-pair generator. The same statement at zero is
the right derivative. Each rate is the product of the two block sizes. -/
theorem hasDerivWithinAt_integral_edgeClock_partition [Fintype V]
    (P : Setoid V) (F : Setoid V → ℝ) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ ω, F (P ⊔ (openGraph ω).reachableSetoid)
        ∂law (intensityProfile (fun _ => 1) u.toNNReal))
      (∫ ω,
        let R := P ⊔ (openGraph ω).reachableSetoid
        letI := Fintype.ofFinite (Quotient R)
        let size := fun A : Quotient R =>
          ((Finset.univ.filter fun a => Quotient.mk R a = A).card : ℝ)
        let rate := Sym2.lift ⟨fun A B => size A * size B, fun A B => mul_comm (size A) (size B)⟩
        let representative := Sym2.map (fun A : Quotient R => A.out)
        ∑ AB ∈ Finset.univ.filter (fun AB : Sym2 (Quotient R) => ¬ AB.IsDiag),
          rate AB * (F (R ⊔ (openGraph {representative AB}).reachableSetoid) - F R)
        ∂law (intensityProfile (fun _ => 1) t)) (Ici 0) t := by
  refine (hasDerivWithinAt_integral_edgeClock
    (fun ω => F (P ⊔ (openGraph ω).reachableSetoid)) t).congr_deriv ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (sum_edgeClock_increments P F))

private theorem finite_setoid [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun P : Setoid V => P.r)
    (fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))

open Classical in
/-- The finite edge-clock generator for an arbitrary initial partition law
independent of the clocks. Both expectations are integrals against the product
of this law and the rate-one snapshot. Smoothness holds on the closed time
half-line, and the derivative there gives the right derivative at zero. -/
theorem edgeClock_expectation_derivative [Fintype V] [MeasurableSpace (Setoid V)]
    [MeasurableSingletonClass (Setoid V)] (ν : Measure (Setoid V)) [IsProbabilityMeasure ν]
    (F : Setoid V → ℝ) :
    let μ := fun t : ℝ => law (intensityProfile (fun _ => 1) t.toNNReal)
    let φ := fun (x : Setoid V × Config V) => x.1 ⊔ (openGraph x.2).reachableSetoid
    let E := fun t => ∫ x, F (φ x) ∂ν.prod (μ t)
    let gen := fun (R : Setoid V) =>
      letI := Fintype.ofFinite (Quotient R)
      let size := fun A : Quotient R => ((Finset.univ.filter fun a => Quotient.mk R a = A).card : ℝ)
      let rate := Sym2.lift ⟨fun A B => size A * size B, fun A B => mul_comm (size A) (size B)⟩
      let representative := Sym2.map (fun A : Quotient R => A.out)
      ∑ AB ∈ Finset.univ.filter (fun AB : Sym2 (Quotient R) => ¬ AB.IsDiag),
        rate AB * (F (R ⊔ (openGraph {representative AB}).reachableSetoid) - F R)
    ContDiffOn ℝ ⊤ E (Ici 0) ∧ ∀ t : ℝ≥0,
      HasDerivWithinAt E (∫ x, gen (φ x) ∂ν.prod (μ t)) (Ici 0) t := by
  classical
  intro μ φ E gen
  let _ : Finite (Setoid V) := finite_setoid
  let _ := Fintype.ofFinite (Setoid V)
  have hsum (H : Setoid V × Config V → ℝ) (u : ℝ) :
      ∫ x, H x ∂ν.prod (μ u) =
        ∑ P : Setoid V, ν.real {P} * ∫ ω, H (P, ω) ∂μ u := by
    rw [integral_prod _ Integrable.of_finite, integral_fintype Integrable.of_finite]
    rfl
  have hE : E = fun u => ∑ P : Setoid V, ν.real {P} *
      ∫ ω, F (P ⊔ (openGraph ω).reachableSetoid) ∂μ u := funext (hsum (F ∘ φ))
  rw [hE]
  constructor
  · apply ContDiffOn.sum
    intro P _
    exact contDiffOn_const.mul (contDiffOn_integral_edgeClock (fun ω =>
      F (P ⊔ (openGraph ω).reachableSetoid)))
  · intro t
    rw [hsum (fun x => gen (φ x)) t]
    apply HasDerivWithinAt.fun_sum
    intro P _
    simpa only [Function.comp_apply, φ, gen, μ, Real.toNNReal_coe] using
      (hasDerivWithinAt_integral_edgeClock_partition P F t).const_mul (ν.real {P})

/-- The state law computed from snapshots agrees with thresholding genuine
independent rate-one clocks on the nonloop bonds and joining the initial blocks. -/
theorem law_edgeClock_partition_eq_map_expMeasure [Fintype V] [MeasurableSpace (Setoid V)]
    [MeasurableSingletonClass (Setoid V)] (ν : Measure (Setoid V)) [IsProbabilityMeasure ν]
    (t : ℝ≥0) :
    let S : Set (Sym2 V) := {e | ¬ e.IsDiag}
    letI := Fintype.ofFinite S
    (ν.prod (law (intensityProfile (fun _ => 1) t))).map
      (fun x : Setoid V × Config V => x.1 ⊔ (openGraph x.2).reachableSetoid) =
    (ν.prod (Measure.pi (fun _ : S => expMeasure 1))).map
      (fun x : Setoid V × (S → ℝ) =>
        x.1 ⊔ (openGraph (Subtype.val '' {e | x.2 e ≤ (t : ℝ)})).reachableSetoid) := by
  classical
  intro S
  let _ := Fintype.ofFinite S
  let _ : Finite (Setoid V) := finite_setoid
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := law (intensityProfile (fun _ : Sym2 V => 1) t)
  let pre := fun ω : Config V => (Subtype.val ⁻¹' ω : Set S)
  let rung := fun x : S → ℝ => {e | x e ≤ (t : ℝ)}
  let join := fun x : Setoid V × Set S =>
    x.1 ⊔ (openGraph (Subtype.val '' x.2)).reachableSetoid
  have hpre : Measurable pre := measurable_of_finite _
  have hrung : Measurable rung := Measurable.of_mem fun i =>
    measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply i) measurable_const)
  have hjoin : Measurable join := measurable_of_finite _
  have heq : μ.map pre = (Measure.pi (fun _ : S => expMeasure 1)).map rung :=
    by simpa only [μ, pre, rung, S] using law_edgeClock_preimage_nonloop (V := V) t
  calc
    _ = (ν.prod (μ.map pre)).map join := by
      rw [← Measure.map_id (μ := ν), Measure.map_prod_map ν μ measurable_id hpre,
        Measure.map_map hjoin (measurable_id.prodMap hpre), Measure.map_id]
      congr 1
      funext x
      change x.1 ⊔ (openGraph x.2).reachableSetoid =
        x.1 ⊔ (openGraph (Subtype.val '' (Subtype.val ⁻¹' x.2 : Set S))).reachableSetoid
      exact congrArg (fun G : SimpleGraph V => x.1 ⊔ G.reachableSetoid)
        (openGraph_image_preimage_nonloop x.2).symm
    _ = _ := by
      rw [heq, ← Measure.map_id (μ := ν),
        Measure.map_prod_map ν _ measurable_id hrung,
        Measure.map_map hjoin (measurable_id.prodMap hrung), Measure.map_id]
      rfl

open Classical in
/-- For two distinct current blocks, all their crossing bonds survive time `t`
with probability `exp (-t * |A| * |B|)`. Here `f` is the block-label map.
Together with the clock interpretation this identifies the rate of the first ring. -/
theorem law_edgeClock_no_crossing [Fintype V] (f : V → I) {A B : I} (hAB : A ≠ B)
    (t : ℝ≥0) :
    let C := {e : Sym2 V | Sym2.map f e = s(A, B)}
    let nA := (Finset.univ.filter fun a => f a = A).card
    let nB := (Finset.univ.filter fun b => f b = B).card
    law (intensityProfile (fun _ => 1) t) {ω | ω ∩ C = ∅} =
      ENNReal.ofReal (Real.exp (-(t : ℝ) * ((nA : ℝ) * (nB : ℝ)))) := by
  classical
  intro C nA nB
  let _ := Fintype.ofFinite C
  rw [law, Probability.prodBernoulli_inter_eq_empty_exp _ C (t : ℝ) (fun _ => 1)
    ((hasSum_fintype (fun _ : C => (1 : ℝ))).summable) (by intro i; rfl)]
  have hc : Fintype.card C = nA * nB := by
    have he : Fintype.card C = (Finset.univ.filter fun e : Sym2 V =>
        Sym2.map f e = s(A, B)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => by simp [C])
    exact he.trans (card_filter_sym2_map_eq_mul f hAB)
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc,
    Nat.cast_mul]

end PercLib.Percolation.Bond
