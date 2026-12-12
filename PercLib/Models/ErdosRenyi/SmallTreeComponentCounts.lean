/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.ErdosRenyi.TreeComponentMoments
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Small tree components in Erdős–Rényi percolation

On two vertices the only tree is the complete graph. On three vertices the
missing edge identifies the star centered at the third vertex.

## Main results

* `nat_card_isTree_fin_two` and `nat_card_isTree_fin_three` count the labelled trees.
* `erdosRenyi_tree_component_support_probability_two` and
  `erdosRenyi_tree_component_support_probability_three` evaluate the fixed-support masses.
-/

@[expose] public section

open SimpleGraph PercLib.Percolation.Bond

namespace PercLib.Models

private theorem isTree_fin_two_eq_top {G : SimpleGraph (Fin 2)} (hG : G.IsTree) :
    G = ⊤ := by
  classical
  have ht := hG.card_edgeFinset
  rw [Fintype.card_fin] at ht
  have htop : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  apply edgeFinset_inj.mp
  exact Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega)

/-- There is exactly one labelled tree on two vertices. -/
theorem nat_card_isTree_fin_two : Nat.card {G : SimpleGraph (Fin 2) // G.IsTree} = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun G H => Subtype.ext
      ((isTree_fin_two_eq_top G.property).trans (isTree_fin_two_eq_top H.property).symm)⟩,
      ⟨⟨starGraph (0 : Fin 2), isTree_starGraph _⟩⟩⟩

open Classical in
private theorem card_missing_edges_fin_three {G : SimpleGraph (Fin 3)}
    [Fintype G.edgeSet] (hG : G.IsTree) :
    ((⊤ : SimpleGraph (Fin 3)).edgeFinset \ G.edgeFinset).card = 1 := by
  classical
  have ht := hG.card_edgeFinset
  rw [Fintype.card_fin] at ht
  have htop : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [Finset.card_sdiff_of_subset (edgeFinset_mono le_top), htop]
  omega

open Classical in
private theorem missing_edges_eq_singleton_fin_three {G : SimpleGraph (Fin 3)}
    [Fintype G.edgeSet] (hG : G.IsTree) {e : Sym2 (Fin 3)}
    (he : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset \ G.edgeFinset) :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset \ G.edgeFinset = {e} := by
  classical
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (card_missing_edges_fin_three hG)
  have hef : e = f := Finset.mem_singleton.mp (hf ▸ he)
  simpa only [hef] using hf

/-- A tree on three vertices is determined by its single missing edge. -/
theorem nat_card_isTree_fin_three : Nat.card {G : SimpleGraph (Fin 3) // G.IsTree} = 3 := by
  classical
  let missing (c : Fin 3) : Sym2 (Fin 3) := s(c + 1, c + 2)
  let star (c : Fin 3) : {G : SimpleGraph (Fin 3) // G.IsTree} :=
    ⟨starGraph c, isTree_starGraph c⟩
  have hstar (c : Fin 3) :
      missing c ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset \ (star c).val.edgeFinset := by
    simp only [missing, star, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet,
      top_adj, starGraph_adj]
    fin_cases c <;> decide
  have hstar_eq (c : Fin 3) :
      (⊤ : SimpleGraph (Fin 3)).edgeFinset \ (star c).val.edgeFinset = {missing c} :=
    missing_edges_eq_singleton_fin_three (star c).property (hstar c)
  have hinj : Function.Injective star := by
    intro i j hij
    have he : missing i = missing j := by
      apply Finset.mem_singleton.mp
      rw [← hstar_eq j]
      have hi := hstar i
      simp only [Finset.mem_sdiff, mem_edgeFinset] at hi ⊢
      simpa only [hij] using hi
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact False.elim ((by decide : missing _ ≠ missing _) he)
  have hsurj : Function.Surjective star := by
    intro G
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (card_missing_edges_fin_three G.property)
    have he_top : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
      apply mem_edgeFinset.mp
      exact (Finset.mem_sdiff.mp (he.symm ▸ Finset.mem_singleton_self e)).1
    have hlabel : ∃ c, missing c = e := by
      revert he_top
      refine Sym2.inductionOn e fun x y hxy => ?_
      have hne : x ≠ y := by simpa only [mem_edgeSet, top_adj] using hxy
      fin_cases x <;> fin_cases y <;>
        first | exact (hne rfl).elim | exact ⟨0, by decide⟩ |
          exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    obtain ⟨c, hc⟩ := hlabel
    refine ⟨c, Subtype.ext (edgeFinset_inj.mp ?_)⟩
    calc
      (star c).val.edgeFinset =
          (⊤ : SimpleGraph (Fin 3)).edgeFinset \
            ((⊤ : SimpleGraph (Fin 3)).edgeFinset \ (star c).val.edgeFinset) :=
        (Finset.sdiff_sdiff_eq_self (edgeFinset_mono le_top)).symm
      _ = (⊤ : SimpleGraph (Fin 3)).edgeFinset \
            ((⊤ : SimpleGraph (Fin 3)).edgeFinset \ G.val.edgeFinset) := by rw [hstar_eq, hc, he]
      _ = G.val.edgeFinset := Finset.sdiff_sdiff_eq_self (edgeFinset_mono le_top)
  simpa using (Nat.card_congr (Equiv.ofBijective star ⟨hinj, hsurj⟩)).symm

open ErdosRenyiTreeComponentMoments

/-- A fixed pair forms one tree component when its internal edge is open and
all edges leaving the pair are closed. -/
theorem erdosRenyi_tree_component_support_probability_two {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (S : Finset (Fin N)) (hS : S.card = 2) :
    (law profile).real (erdosRenyiTreeComponentEvent S) =
      (p : ℝ) * (1 - (p : ℝ)) ^ (2 * (N - 2)) := by
  unfold erdosRenyiTreeComponentEvent
  rw [erdosRenyi_tree_component_support_probability profile p hp S, hS, nat_card_isTree_fin_two]
  norm_num [Nat.choose]

/-- A fixed triple forms one tree component in three ways, with two open edges
and one closed edge internally in each case. -/
theorem erdosRenyi_tree_component_support_probability_three {N : ℕ}
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (S : Finset (Fin N)) (hS : S.card = 3) :
    (law profile).real (erdosRenyiTreeComponentEvent S) =
      3 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (3 * (N - 3) + 1) := by
  unfold erdosRenyiTreeComponentEvent
  rw [erdosRenyi_tree_component_support_probability profile p hp S, hS, nat_card_isTree_fin_three]
  norm_num [Nat.choose, mul_assoc]

end PercLib.Models
