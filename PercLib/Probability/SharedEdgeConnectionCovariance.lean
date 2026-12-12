/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.Cylinder

/-!
# Covariance for two connections sharing one edge

Three independent coordinates represent the common edge and the two private edges.

## Main results

* `sharedEdgeConnectionCovariance` gives the cylinder masses and their covariance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PercLib.Probability

/-- Two connection cylinders that require the same coordinate have covariance
(p(1-p)qr). It vanishes when the shared coordinate is deterministic. -/
theorem sharedEdgeConnectionCovariance (p q r : unitInterval) :
    let e : Fin 3 := 0
    let f : Fin 3 := 1
    let g : Fin 3 := 2
    let u : Fin 3 → unitInterval := fun i => if i = e then p else if i = f then q else r
    let μ := prodBernoulli u
    let A : Set (Set (Fin 3)) := {ω | e ∈ ω ∧ f ∈ ω}
    let B : Set (Set (Fin 3)) := {ω | e ∈ ω ∧ g ∈ ω}
    μ.real A = (p : ℝ) * q ∧
      μ.real B = (p : ℝ) * r ∧
      μ.real (A ∩ B) = (p : ℝ) * q * r ∧
      μ.real (A ∩ B) - μ.real A * μ.real B = (p : ℝ) * (1 - p) * q * r ∧
      (p = 0 ∨ p = 1 → μ.real (A ∩ B) - μ.real A * μ.real B = 0) := by
  intro e f g u μ A B
  have mass (F : Finset (Fin 3)) :
      μ.real {ω | (F : Set (Fin 3)) ⊆ ω} = ∏ i ∈ F, (u i : ℝ) := by
    rw [measureReal_def, prodBernoulli_subset, ENNReal.toReal_prod]
    simp
  have hA : A = {ω | (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ⊆ ω} := by
    ext ω
    simp [A, e, f, Set.insert_subset_iff]
  have hB : B = {ω | (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ⊆ ω} := by
    ext ω
    simp [B, e, g, Set.insert_subset_iff]
  have hAB : A ∩ B = {ω | (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) ⊆ ω} := by
    ext ω
    simp only [A, B, e, f, g, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_insert,
      Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
    tauto
  have h0 : u 0 = p := by simp [u, e]
  have h1 : u 1 = q := by norm_num [u, e, f]
  have h2 : u 2 = r := by norm_num [u, e, f]
  have hpq : μ.real A = (p : ℝ) * q := by
    rw [hA, mass]
    norm_num [Finset.prod_insert, h0, h1]
  have hpr : μ.real B = (p : ℝ) * r := by
    rw [hB, mass]
    norm_num [Finset.prod_insert, h0, h2]
  have hpqr : μ.real (A ∩ B) = (p : ℝ) * q * r := by
    rw [hAB, mass]
    norm_num [Finset.prod_insert, h0, h1, h2, mul_assoc]
  have hcov : μ.real (A ∩ B) - μ.real A * μ.real B = (p : ℝ) * (1 - p) * q * r := by
    rw [hpq, hpr, hpqr]
    ring
  refine ⟨hpq, hpr, hpqr, hcov, ?_⟩
  rw [hcov]
  rintro (rfl | rfl) <;> simp

end PercLib.Probability
