/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum
public import PercLib.Percolation.Bond.Basic
public import PercLib.Probability.FiniteEnergy.Insertion

/-! # The root-cluster size law of the half-density complete graph on four vertices

The six off-diagonal bonds determine the cluster. Each assignment of these
bonds has the same probability, so the cluster law follows by counting
the assignments with each root-cluster size.
-/

@[expose] public section

open MeasureTheory PercLib.Percolation.Bond PercLib.Probability SimpleGraph

namespace PercLib.Models

/-- For a fixed finite edge assignment, the root cluster cardinality is the
cardinality of the reachable vertices in the corresponding finite graph. -/
private theorem k4_card_reachable (A : Finset (Sym2 (Fin 4))) :
    let G := openGraph (A : Set (Sym2 (Fin 4)))
    letI : DecidableRel G.Adj := fun x y ↦
      decidable_of_iff (s(x, y) ∈ A ∧ x ≠ y) (openGraph_adj_iff _ x y).symm
    (cluster (A : Set (Sym2 (Fin 4))) 0).ncard =
      (Finset.univ.filter (G.Reachable 0)).card := by
  intro G
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [G, cluster]

/-- On the complete graph on four vertices at bond density one half, the
probabilities of root-cluster sizes one through four are (4,3,6,19) over (32). -/
theorem k4_half_root_cluster_size_law :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let μ := law (fun _ : Sym2 (Fin 4) ↦ p)
    μ.real {ω | (cluster ω 0).ncard = 1} = 4 / 32 ∧
      μ.real {ω | (cluster ω 0).ncard = 2} = 3 / 32 ∧
      μ.real {ω | (cluster ω 0).ncard = 3} = 6 / 32 ∧
      μ.real {ω | (cluster ω 0).ncard = 4} = 19 / 32 := by
  intro p μ
  let E : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}
  have hE : ∀ x y : Fin 4, x ≠ y → s(x, y) ∈ E := by decide
  have hcardE : E.card = 6 := by decide
  let size (A : Finset (Sym2 (Fin 4))) : ℕ :=
    let G := openGraph (A : Set (Sym2 (Fin 4)))
    letI : DecidableRel G.Adj := fun x y ↦
      decidable_of_iff (s(x, y) ∈ A ∧ x ≠ y) (openGraph_adj_iff _ x y).symm
    (Finset.univ.filter (G.Reachable 0)).card
  let patterns (k : ℕ) := E.powerset.filter (fun A ↦ size A = k)
  have h1 : (patterns 1).card = 8 := by decide
  have h2 : (patterns 2).card = 6 := by decide
  have h3 : (patterns 3).card = 12 := by decide
  have h4 : (patterns 4).card = 38 := by decide
  classical
  let cylinder (A : Finset (Sym2 (Fin 4))) : Set (Config (Fin 4)) :=
    {ω | ω ∩ (E : Set (Sym2 (Fin 4))) = (A : Set (Sym2 (Fin 4)))}
  have hsize {ω : Config (Fin 4)} {A : Finset (Sym2 (Fin 4))} (h : ω ∈ cylinder A) :
      (cluster ω 0).ncard = size A := by
    have hG : openGraph ω = openGraph (A : Set (Sym2 (Fin 4))) := by
      ext x y
      rw [openGraph_adj_iff, openGraph_adj_iff]
      exact and_congr_left fun hxy ↦ by
        change ω ∩ (E : Set (Sym2 (Fin 4))) = (A : Set (Sym2 (Fin 4))) at h
        rw [← h]
        exact ⟨fun he ↦ ⟨he, hE x y hxy⟩, fun he ↦ he.1⟩
    have hC : cluster ω 0 = cluster (A : Set (Sym2 (Fin 4))) 0 := by
      unfold cluster
      rw [hG]
    exact (congrArg Set.ncard hC).trans (k4_card_reachable A)
  have hprob (k : ℕ) : μ.real {ω | (cluster ω 0).ncard = k} =
      ((patterns k).card : ℝ) * (1 / 2) ^ 6 := by
    have hEvent : {ω | (cluster ω 0).ncard = k} = ⋃ A ∈ patterns k, cylinder A := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hk
        let A := (ω ∩ (E : Set (Sym2 (Fin 4)))).toFinite.toFinset
        have hA : ω ∩ (E : Set (Sym2 (Fin 4))) = (A : Set (Sym2 (Fin 4))) :=
          (Set.Finite.coe_toFinset _).symm
        have hsub : A ⊆ E := Finset.coe_subset.mp (hA ▸ Set.inter_subset_right)
        exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
          (hsize hA).symm.trans hk⟩, hA⟩
      · rintro ⟨A, hA, hω⟩
        exact (hsize hω).trans (Finset.mem_filter.mp hA).2
    have hDisj : Set.PairwiseDisjoint (↑(patterns k)) cylinder := by
      intro A _ B _ hAB
      refine Set.disjoint_left.mpr fun ω hA hB ↦ hAB ?_
      exact Finset.coe_injective (hA.symm.trans hB)
    rw [hEvent, measureReal_biUnion_finset hDisj (fun A _ ↦ (Set.toFinite _).measurableSet)]
    have hMass (A : Finset (Sym2 (Fin 4))) (hA : A ∈ patterns k) :
        μ.real (cylinder A) = (1 / 2) ^ 6 := by
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      change (prodBernoulli (fun _ : Sym2 (Fin 4) ↦ p)).real _ = _
      rw [prodBernoulli_real_inter_finset_eq _ E A hsub]
      simp only [Finset.prod_const]
      change (1 / 2 : ℝ) ^ A.card * (1 - 1 / 2) ^ (E \ A).card = _
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add,
        add_comm, Finset.card_sdiff_add_card_eq_card hsub, hcardE]
    rw [Finset.sum_congr rfl hMass, Finset.sum_const, nsmul_eq_mul]
  rw [hprob 1, hprob 2, hprob 3, hprob 4, h1, h2, h3, h4]
  norm_num

end PercLib.Models
