/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PercLib.Percolation.Bond.PartitionDerivative
public import PercLib.Probability.Characterization
public import PercLib.Probability.Superposition

/-!
# Finite edge-clock coalescent

The open bonds at a nonnegative time are a Bernoulli snapshot of independent
rate-one clocks. Superposing independent snapshots adds their times.

## Main results

* `law_edgeClock_union`: independent rate-one snapshots compose by union.
* `map_expMeasure_pi_rung_eq_prodBernoulli`: the clock interpretation of
  a finite snapshot, applicable in particular to the nonloop bond index.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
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

end PercLib.Percolation.Bond
