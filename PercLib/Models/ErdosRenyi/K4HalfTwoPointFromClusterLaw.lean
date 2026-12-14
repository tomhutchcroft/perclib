/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import PercLib.Percolation.Bond.FiniteTriangle

/-! # The half-density four-vertex two-point function from the cluster law

The cluster-size probabilities determine the root susceptibility by a finite
partition. Complete-graph symmetry then determines the off-diagonal
two-point probability.
-/

@[expose] public section

open MeasureTheory PercLib.Percolation.Bond
open scoped ENNReal

namespace PercLib.Models

/-- Given the four size probabilities at the root, the susceptibility is
`13/4` and every off-diagonal two-point probability is `3/4`. -/
theorem k4_half_two_point_from_cluster_law :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let q : Sym2 (Fin 4) → unitInterval := fun _ ↦ p
    let μ := law q
    μ.real {ω | (cluster ω 0).ncard = 1} = 4 / 32 →
    μ.real {ω | (cluster ω 0).ncard = 2} = 3 / 32 →
    μ.real {ω | (cluster ω 0).ncard = 3} = 6 / 32 →
    μ.real {ω | (cluster ω 0).ncard = 4} = 19 / 32 →
    (chi q 0).toReal = 13 / 4 ∧ ∀ x y : Fin 4, x ≠ y → (tau q x y).toReal = 3 / 4 := by
  intro p q μ h₁ h₂ h₃ h₄
  let E (i : Fin 4) : Set (Config (Fin 4)) := {ω | (cluster ω 0).ncard = i.val + 1}
  let F (i : Fin 4) : Config (Fin 4) → ℝ≥0∞ :=
    (E i).indicator (fun _ ↦ ((i.val + 1 : ℕ) : ℝ≥0∞))
  have hE (i : Fin 4) : MeasurableSet (E i) := (Set.toFinite _).measurableSet
  have hpart (ω : Config (Fin 4)) :
      ((cluster ω 0).encard : ℝ≥0∞) = ∑ i, F i ω := by
    let S := cluster ω 0
    have hlo : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).2 ⟨0, mem_cluster_self ω 0⟩
    have hhi : S.ncard ≤ 4 := by simpa using Set.ncard_le_card S
    have hvalues : S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 ∨ S.ncard = 4 := by omega
    have hcast : S.encard = (S.ncard : ℕ∞) := (Set.toFinite S).encard_eq_coe
    change (S.encard : ℝ≥0∞) = _
    rw [hcast]
    change (S.ncard : ℝ≥0∞) = _
    simp only [Fin.sum_univ_four, F, Set.indicator_apply, E, Set.mem_ofPred_eq]
    rcases hvalues with h | h | h | h <;>
      change (cluster ω 0).ncard = _ at h <;>
      norm_num [S, h]
  have hχ : (chi q 0).toReal = 13 / 4 := by
    change (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂μ).toReal = _
    simp_rw [hpart]
    rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (hE i))]
    have hterm (i : Fin 4) :
        (∫⁻ ω, F i ω ∂μ) = ((i.val + 1 : ℕ) : ℝ≥0∞) * μ (E i) :=
      lintegral_indicator_const (hE i) _
    have hsum : (∑ i, ∫⁻ ω, F i ω ∂μ) =
        ∑ i, ((i.val + 1 : ℕ) : ℝ≥0∞) * μ (E i) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    change (∑ i, ∫⁻ ω, F i ω ∂μ).toReal = _
    rw [hsum]
    rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top (i.val + 1))
      (measure_ne_top μ _))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def]
    have hE₁ : μ.real (E 0) = 4 / 32 := h₁
    have hE₂ : μ.real (E 1) = 3 / 32 := h₂
    have hE₃ : μ.real (E 2) = 6 / 32 := h₃
    have hE₄ : μ.real (E 3) = 19 / 32 := h₄
    rw [Fin.sum_univ_four, hE₁, hE₂, hE₃, hE₄]
    norm_num
  refine ⟨hχ, ?_⟩
  obtain ⟨a, -, -, hτ, ha⟩ := exists_tau_const_eq p (0 : Fin 4)
  change ((chi q 0).toReal - 1) / (Fintype.card (Fin 4) - 1) = a at ha
  rw [hχ] at ha
  have ha' : a = 3 / 4 := by norm_num at ha ⊢; exact ha.symm
  intro x y hxy
  change (tau (fun _ ↦ p) x y).toReal = _
  rw [hτ x y, ite_eq_right hxy, mul_zero, zero_add, ha']

end PercLib.Models
