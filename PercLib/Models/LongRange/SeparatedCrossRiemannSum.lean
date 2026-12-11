/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PercLib.Analysis.JordanLatticeRiemannSum
import PercLib.Analysis.JordanProductCoordinates
import PercLib.Analysis.JordanProductGridReindex
import PercLib.Analysis.JordanProductIntegrals
import PercLib.Analysis.JordanProductSets
import PercLib.Models.LongRange.SeparatedKernelTruncation

/-!
# Riemann sums for the separated cross kernel

Splitting the coordinates identifies a product-grid sum with a lattice sum
in double dimension. A continuous truncation of the inverse power gives the
weight on separated sets.
-/

open Filter MeasureTheory Set WithLp
open scoped BigOperators Topology

namespace PercLib.Models.LongRange

open PercLib.Analysis

private theorem tendsto_weighted_cross_grid {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hAf : volume (frontier A) = 0) (hBf : volume (frontier B) = 0)
    {f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (U W : ℝ → Finset (Fin d → ℤ))
    (hU : ∀ R > 0, ∀ z, z ∈ U R ↔ (fun i => (z i : ℝ) / R) ∈ A)
    (hW : ∀ R > 0, ∀ z, z ∈ W R ↔ (fun i => (z i : ℝ) / R) ∈ B) :
    Tendsto (fun R : ℝ => (R ^ (2 * d))⁻¹ *
        ∑ x ∈ U R, ∑ y ∈ W R, f (fun i => (x i : ℝ) / R, fun j => (y j : ℝ) / R))
      atTop (𝓝 (∫ x in A, ∫ y in B, f (x, y))) := by
  classical
  let reindex : (Fin (d + d) → ℝ) ≃ₜ (Fin d ⊕ Fin d → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ : Fin d ⊕ Fin d => ℝ) finSumFinEquiv.symm
  let split := reindex.trans (Homeomorph.sumPiEquivProdPi (Fin d) (Fin d) (fun _ => ℝ))
  have hsplit (x : Fin (d + d) → ℝ) :
      split x = (fun i => x (Fin.castAdd d i), fun j => x (Fin.natAdd d j)) := by
    apply Prod.ext
    · funext i
      change reindex x (Sum.inl i) = x (Fin.castAdd d i)
      rw [← finSumFinEquiv_symm_apply_castAdd]
      exact Homeomorph.piCongrLeft_apply_apply _ _ _
    · funext j
      change reindex x (Sum.inr j) = x (Fin.natAdd d j)
      rw [← finSumFinEquiv_symm_apply_natAdd]
      exact Homeomorph.piCongrLeft_apply_apply _ _ _
  have hvol : MeasurePreserving split volume volume := by
    rw [show (⇑split) = fun x => (fun i => x (Fin.castAdd d i), fun j => x (Fin.natAdd d j))
      from funext hsplit]
    exact measurePreserving_jordan_product_coordinates d d
  let D := split ⁻¹' (A ×ˢ B)
  have hD : Bornology.IsBounded D :=
    ((hA.isCompact_closure.prod hB.isCompact_closure).image split.symm.continuous).isBounded.subset
      (fun x hx =>
        ⟨split x, Set.prod_mono subset_closure subset_closure hx, split.symm_apply_apply x⟩)
  have hDf : volume (frontier D) = 0 := by
    change volume (frontier (split ⁻¹' (A ×ˢ B))) = 0
    rw [← split.preimage_frontier, ← Measure.map_apply split.measurable
      isClosed_frontier.measurableSet, hvol.map_eq]
    exact (jordan_measurable_prod hA hB hAf hBf).2.1
  let e := Equiv.ofBijective _ (jordan_product_coordinates_bijective d d ℤ)
  let G := fun R => ((U R).product (W R)).map e.symm.toEmbedding
  have hG (R : ℝ) (z : Fin (d + d) → ℤ) :
      z ∈ G R ↔ (fun i => z (Fin.castAdd d i)) ∈ U R ∧
        (fun j => z (Fin.natAdd d j)) ∈ W R := by
    rw [show G R = ((U R).product (W R)).map e.symm.toEmbedding from rfl,
      Finset.mem_map_equiv, Equiv.symm_symm]
    exact Finset.mem_product
  have hgrid (R : ℝ) (hR : 0 < R) (z : Fin (d + d) → ℤ) :
      z ∈ G R ↔ (fun i => (z i : ℝ) / R) ∈ D := by
    rw [hG]
    change _ ↔ split (fun i => (z i : ℝ) / R) ∈ A ×ˢ B
    rw [hsplit, Set.mem_prod, hU R hR, hW R hR]
  have hlim := tendsto_jordan_lattice_riemann_sum hD hDf
    (nullMeasurableSet_of_null_frontier hDf) (hf.comp split.continuous) G hgrid
  have hint : (∫ x in D, f (split x)) = ∫ x in A, ∫ y in B, f (x, y) :=
    (hvol.setIntegral_preimage_emb split.measurableEmbedding f (A ×ˢ B)).trans
      (setIntegral_jordan_product hA hB hf)
  simp only [Function.comp_apply] at hlim
  rw [hint] at hlim
  convert hlim using 1
  funext R
  rw [two_mul]
  congr 1
  simp only [hsplit]
  exact (sum_jordan_product_grid (U R) (W R) (G R) (hG R)
    (fun p => f (fun i => (p.1 i : ℝ) / R, fun j => (p.2 j : ℝ) / R))).symm

public section

/-- On separated bounded coordinate sets with null frontiers, the normalized
cross-grid sum of the marginal inverse-power kernel converges to the iterated
Lebesgue integral of that kernel. -/
theorem tendsto_separated_cross_riemann_sum {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hAf : volume (frontier A) = 0) (hBf : volume (frontier B) = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ A, ∀ y ∈ B,
      δ ≤ ‖(toLp 2 x : EuclideanSpace ℝ (Fin d)) - toLp 2 y‖)
    (U W : ℝ → Finset (Fin d → ℤ))
    (hU : ∀ R > 0, ∀ z, z ∈ U R ↔ (fun i => (z i : ℝ) / R) ∈ A)
    (hW : ∀ R > 0, ∀ z, z ∈ W R ↔ (fun i => (z i : ℝ) / R) ∈ B) :
    Tendsto (fun R : ℝ => (R ^ (2 * d))⁻¹ * ∑ x ∈ U R, ∑ y ∈ W R,
      1 / ‖(toLp 2 (fun i => (x i : ℝ) / R) : EuclideanSpace ℝ (Fin d)) -
        toLp 2 (fun j => (y j : ℝ) / R)‖ ^ (2 * d)) atTop
      (𝓝 (∫ x in A, ∫ y in B,
        1 / ‖(toLp 2 x : EuclideanSpace ℝ (Fin d)) - toLp 2 y‖ ^ (2 * d))) := by
  let cutoff (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    1 / (max δ ‖p.1 - p.2‖) ^ (2 * d)
  let lift (p : (Fin d → ℝ) × (Fin d → ℝ)) :
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := (toLp 2 p.1, toLp 2 p.2)
  let f := cutoff ∘ lift
  have hlift : Continuous lift :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp continuous_snd)
  have hcutoff : Continuous cutoff := continuous_separated_kernel_truncation d hδ
  have hf : Continuous f := hcutoff.comp hlift
  have heq (x : Fin d → ℝ) (hx : x ∈ A) (y : Fin d → ℝ) (hy : y ∈ B) :
      f (x, y) = 1 / ‖(toLp 2 x : EuclideanSpace ℝ (Fin d)) - toLp 2 y‖ ^ (2 * d) :=
    separated_kernel_truncation_eq (hsep x hx y hy)
  have hint : (∫ x in A, ∫ y in B, f (x, y)) =
      ∫ x in A, ∫ y in B,
        1 / ‖(toLp 2 x : EuclideanSpace ℝ (Fin d)) - toLp 2 y‖ ^ (2 * d) := by
    apply setIntegral_congr_fun₀ (nullMeasurableSet_of_null_frontier hAf)
    intro x hx
    exact setIntegral_congr_fun₀ (nullMeasurableSet_of_null_frontier hBf)
      (fun y hy => heq x hx y hy)
  have hlim := tendsto_weighted_cross_grid hA hB hAf hBf hf U W hU hW
  rw [hint] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  congr 1
  exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
    heq _ ((hU R hR x).mp hx) _ ((hW R hR y).mp hy)

end

end PercLib.Models.LongRange
