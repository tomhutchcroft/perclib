/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Splitting coordinates for product lattice sums

The coordinates indexed by `Fin (m + n)` split into two consecutive blocks.
The split preserves volume and commutes with the lattice embedding at each scale.
-/

open MeasureTheory

namespace PercLib.Analysis

private theorem coe_product_coordinates_equiv (m n : ℕ) (α : Type*) :
    ⇑((Equiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => α) finSumFinEquiv.symm).trans
      (Equiv.sumPiEquivProdPi fun _ => α)) =
      (fun x : Fin (m + n) → α =>
        (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))) := by
  funext x
  apply Prod.ext
  · funext i
    change (Equiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => α) finSumFinEquiv.symm) x
      (Sum.inl i) = x (Fin.castAdd n i)
    rw [← finSumFinEquiv_symm_apply_castAdd, Equiv.piCongrLeft_apply_apply]
  · funext j
    change (Equiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => α) finSumFinEquiv.symm) x
      (Sum.inr j) = x (Fin.natAdd m j)
    rw [← finSumFinEquiv_symm_apply_natAdd, Equiv.piCongrLeft_apply_apply]

public section

/-- The coordinate split is bijective, in particular for integer lattice points. -/
theorem jordan_product_coordinates_bijective (m n : ℕ) (α : Type*) :
    Function.Bijective (fun x : Fin (m + n) → α =>
      (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))) := by
  rw [← coe_product_coordinates_equiv]
  exact Equiv.bijective _

/-- Both blocks of the coordinate split vary continuously with the original coordinates. -/
theorem continuous_jordan_product_coordinates (m n : ℕ) :
    Continuous (fun x : Fin (m + n) → ℝ =>
      (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))) :=
  (continuous_pi fun i => continuous_apply (Fin.castAdd n i)).prodMk
    (continuous_pi fun j => continuous_apply (Fin.natAdd m j))

/-- Splitting the real coordinates takes Lebesgue measure to product Lebesgue measure. -/
theorem measurePreserving_jordan_product_coordinates (m n : ℕ) :
    MeasurePreserving (fun x : Fin (m + n) → ℝ =>
      (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))) volume volume := by
  rw [← coe_product_coordinates_equiv]
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) finSumFinEquiv.symm)

/-- Embedding a lattice point by casting and dividing by the scale commutes
with splitting its coordinates into two blocks. -/
theorem jordan_product_coordinates_cast_div (m n : ℕ) (R : ℝ) (z : Fin (m + n) → ℤ) :
    (Prod.map (fun x : Fin m → ℤ => fun i => (x i : ℝ) / R)
        (fun y : Fin n → ℤ => fun j => (y j : ℝ) / R)
        (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd m j))) =
      (fun i : Fin m => (z (Fin.castAdd n i) : ℝ) / R,
        fun j : Fin n => (z (Fin.natAdd m j) : ℝ) / R) :=
  rfl

end

end PercLib.Analysis
