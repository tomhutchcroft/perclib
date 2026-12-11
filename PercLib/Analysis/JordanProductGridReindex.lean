/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Int.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reindexing finite product-grid sums

A sum over a finite grid specified by two coordinate blocks is the
iterated sum over the two block grids.
-/

open scoped BigOperators

namespace PercLib.Analysis

public section

/-- The sum over the pullback of two lattice finsets along the coordinate split
is the iterated sum over the two grids. The membership specification permits
either factor to be empty. -/
theorem sum_jordan_product_grid {m n : ℕ} {E : Type*} [AddCommMonoid E]
    (A : Finset (Fin m → ℤ)) (B : Finset (Fin n → ℤ)) (G : Finset (Fin (m + n) → ℤ))
    (hG : ∀ z, z ∈ G ↔ (fun i => z (Fin.castAdd n i)) ∈ A ∧
      (fun j => z (Fin.natAdd m j)) ∈ B)
    (f : ((Fin m → ℤ) × (Fin n → ℤ)) → E) :
    (∑ z ∈ G, f (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd m j))) =
      ∑ x ∈ A, ∑ y ∈ B, f (x, y) := by
  let reindex := Equiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℤ) finSumFinEquiv.symm
  let split := reindex.trans (Equiv.sumPiEquivProdPi fun _ => ℤ)
  have hsplit (z : Fin (m + n) → ℤ) :
      split z = (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd m j)) := by
    apply Prod.ext
    · funext i
      change reindex z (Sum.inl i) = z (Fin.castAdd n i)
      rw [← finSumFinEquiv_symm_apply_castAdd]
      exact Equiv.piCongrLeft_apply_apply _ _ _ _
    · funext j
      change reindex z (Sum.inr j) = z (Fin.natAdd m j)
      rw [← finSumFinEquiv_symm_apply_natAdd]
      exact Equiv.piCongrLeft_apply_apply _ _ _ _
  rw [← Finset.sum_product A B f]
  apply Finset.sum_equiv split
  · intro z
    rw [hsplit, Finset.mem_product]
    exact hG z
  · intro z _
    rw [hsplit]

end

end PercLib.Analysis
