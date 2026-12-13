/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.BinaryTreeCatalan

/-!
# Finite binary-tree cluster masses at complementary parameters

The Catalan law leaves the same factor for every positive finite cluster size
when the opening and closing probabilities are interchanged.

## Main results

* `binaryTree_law_cluster_card_toReal_eq_mul_symm` gives the comparison.
* `binaryTree_law_cluster_card_toReal_two_thirds` gives the factor `1 / 4`.
-/

@[expose] public section

open PercLib.Percolation.Bond

namespace PercLib.Models

/-- The finite root-cluster mass at `p` is the mass at `1 - p` multiplied by
`((1 - p) / p)^2`. The formula includes the singleton root cluster. -/
theorem binaryTree_law_cluster_card_toReal_eq_mul_symm (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    (q q' : Sym2 (List (Fin 2)) → unitInterval)
    (hq : ∀ e, ¬ e.IsDiag → q e =
      if e ∈ (SimpleGraph.fromRel fun u w : List (Fin 2) => ∃ b, w = b :: u).edgeSet then p
        else 0)
    (hq' : ∀ e, ¬ e.IsDiag → q' e =
      if e ∈ (SimpleGraph.fromRel fun u w : List (Fin 2) => ∃ b, w = b :: u).edgeSet then
        unitInterval.symm p else 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (law q {ω | (cluster ω []).ncard = n ∧ (cluster ω []).Finite}).toReal =
      ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 *
        (law q' {ω | (cluster ω []).ncard = n ∧ (cluster ω []).Finite}).toReal := by
  rw [binaryTree_law_cluster_card_toReal p q hq hn,
    binaryTree_law_cluster_card_toReal (unitInterval.symm p) q' hq' hn]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel]
  have hsplit : n + 1 = (n - 1) + 2 := by omega
  rw [hsplit, pow_add (1 - (p : ℝ)), pow_add (p : ℝ), div_pow]
  field_simp [ne_of_gt hp0]

/-- At `p = 2 / 3` the mass of every finite positive size is one quarter of its
mass at `1 / 3`. -/
theorem binaryTree_law_cluster_card_toReal_two_thirds
    (q q' : Sym2 (List (Fin 2)) → unitInterval) {n : ℕ} (hn : 1 ≤ n) :
    let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
    (∀ e, ¬ e.IsDiag → q e =
      if e ∈ (SimpleGraph.fromRel fun u w : List (Fin 2) => ∃ b, w = b :: u).edgeSet then p
        else 0) →
    (∀ e, ¬ e.IsDiag → q' e =
      if e ∈ (SimpleGraph.fromRel fun u w : List (Fin 2) => ∃ b, w = b :: u).edgeSet then
        ⟨1 / 3, by constructor <;> norm_num⟩ else 0) →
    (law q {ω | (cluster ω []).ncard = n ∧ (cluster ω []).Finite}).toReal =
      (1 / 4 : ℝ) *
        (law q' {ω | (cluster ω []).ncard = n ∧ (cluster ω []).Finite}).toReal := by
  intro p hq hq'
  have hp : (p : ℝ) = 2 / 3 := rfl
  have hsymm : unitInterval.symm p = ⟨1 / 3, by constructor <;> norm_num⟩ := by
    apply Subtype.ext
    norm_num [unitInterval.coe_symm_eq, hp]
  have hfactor : ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 = 1 / 4 := by norm_num [hp]
  rw [← hfactor]
  exact binaryTree_law_cluster_card_toReal_eq_mul_symm p (by norm_num [hp]) (by norm_num [hp])
    q q' hq (by simpa only [hsymm] using hq') hn

end PercLib.Models
