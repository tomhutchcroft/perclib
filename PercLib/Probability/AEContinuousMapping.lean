/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/FunctionalLimit/ContinuousMapping.lean at
642cfe616ff9cac7357068d0bb3f4043ef4a7be6, the open-preimage inclusion and
probability-measure continuous mapping statements.
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Almost-everywhere continuous mapping for weak convergence

## Main results

* `subset_interior_preimage_union_compl_continuousAt` controls the open preimage
  by its interior and the discontinuity set.
* `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_ae_continuousAt`
  proves convergence of the pushed-forward laws.
* `MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt`
  gives the measurable-map specialization.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

section OpenPreimage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}

/-- For an open set `U ⊆ Y` and an arbitrary map `g : X → Y`, every point of `g ⁻¹' U` either lies
in `interior (g ⁻¹' U)` or is a point at which `g` fails to be continuous. -/
theorem subset_interior_preimage_union_compl_continuousAt {U : Set Y} (hU : IsOpen U) :
    g ⁻¹' U ⊆ interior (g ⁻¹' U) ∪ {x | ¬ ContinuousAt g x} := by
  intro x hx
  by_cases hcont : ContinuousAt g x
  · exact Or.inl <| mem_interior_iff_mem_nhds.mpr <| hcont.preimage_mem_nhds (hU.mem_nhds hx)
  · exact Or.inr hcont

end OpenPreimage

namespace MeasureTheory.ProbabilityMeasure

section ContinuousMapping

variable {X Y ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {L : Filter ι} [L.IsCountablyGenerated]
  {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {g : X → Y}

/-- **Mann–Wald–Rubin continuous mapping theorem** for `ProbabilityMeasure`s: if `μs` converges
weakly to `μ` along a countably generated filter `L`, `g` is a.e.-measurable under each `μs i` and
under `μ`, and `g` is continuous at `μ`-almost every point, then `(μs i).map g` converges weakly to
`μ.map g`. -/
theorem tendsto_map_of_tendsto_of_ae_continuousAt
    (hlim : Tendsto μs L (𝓝 μ)) (hgi : ∀ i, AEMeasurable g (μs i)) (hg : AEMeasurable g μ)
    (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt g x) :
    Tendsto (fun i ↦ (μs i).map g) L (𝓝 (μ.map g)) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun U hU ↦ ?_
  have hdisc : (μ : Measure X) {x | ¬ ContinuousAt g x} = 0 := ae_iff.mp hcont
  calc
    ((μ.map g : ProbabilityMeasure Y) : Measure Y) U
        = (μ : Measure X) (g ⁻¹' U) := μ.map_apply' hg hU.measurableSet
    _ ≤ (μ : Measure X) (interior (g ⁻¹' U) ∪ {x | ¬ ContinuousAt g x}) :=
      measure_mono (subset_interior_preimage_union_compl_continuousAt hU)
    _ ≤ (μ : Measure X) (interior (g ⁻¹' U)) + (μ : Measure X) {x | ¬ ContinuousAt g x} :=
      measure_union_le _ _
    _ = (μ : Measure X) (interior (g ⁻¹' U)) := by rw [hdisc, add_zero]
    _ ≤ L.liminf (fun i ↦ (μs i : Measure X) (interior (g ⁻¹' U))) :=
      le_liminf_measure_open_of_tendsto hlim isOpen_interior
    _ ≤ L.liminf (fun i ↦ ((μs i).map g : Measure Y) U) := by
      refine liminf_le_liminf (.of_forall fun i ↦ ?_)
      rw [(μs i).map_apply' (hgi i) hU.measurableSet]
      exact measure_mono interior_subset

/-- **Mann–Wald–Rubin continuous mapping theorem** for a measurable map `g : X → Y`: weak
convergence `μs → μ` along a countably generated filter `L` and `μ`-almost-everywhere continuity of
`g` imply weak convergence `(μs i).map g → μ.map g`. -/
theorem tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
    (hlim : Tendsto μs L (𝓝 μ)) (hg : Measurable g)
    (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt g x) :
    Tendsto (fun i ↦ (μs i).map g) L (𝓝 (μ.map g)) :=
  tendsto_map_of_tendsto_of_ae_continuousAt hlim (fun _ ↦ hg.aemeasurable) hg.aemeasurable hcont

end ContinuousMapping

end MeasureTheory.ProbabilityMeasure
