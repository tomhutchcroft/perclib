/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/FunctionalLimit/ContinuousMapping.lean at
642cfe616ff9cac7357068d0bb3f4043ef4a7be6, section SubseqCriterion.
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Weak convergence from tightness and subsequence uniqueness

## Main results

* `MeasureTheory.ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto`
  gives the criterion for first-countable weak probability-measure spaces.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto`
  gives the equivalence on Polish Borel spaces.
-/

public section

open Filter Set Topology

namespace MeasureTheory.ProbabilityMeasure

/-- **Prokhorov subsequence convergence criterion**: on a Hausdorff Borel space `E` whose weak
probability-measure topology is first-countable, a tight sequence `μs` of probability measures
converges weakly to `μ` provided every weakly convergent subsequence of `μs` has limit `μ`. -/
theorem tendsto_of_isTightMeasureSet_of_subseq_tendsto
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [FirstCountableTopology (ProbabilityMeasure E)]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure E)))
    (hsub : ∀ (φ : ℕ → ℕ) (ν : ProbabilityMeasure E),
      StrictMono φ → Tendsto (μs ∘ φ) atTop (𝓝 ν) → ν = μ) :
    Tendsto μs atTop (𝓝 μ) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hnot_ev⟩ := hnot
  have hfreq : ∃ᶠ n in atTop, μs n ∉ U := Filter.not_eventually.mp hnot_ev
  obtain ⟨ψ, hψ_mono, hψ_out⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hcomp : IsCompact (closure (Set.range μs)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine hTight.subset ?_
    rintro - ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ν, -, θ, hθ_mono, hlim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self (ψ k))
  have hν_eq : ν = μ := hsub (ψ ∘ θ) ν (hψ_mono.comp hθ_mono) hlim
  subst hν_eq
  obtain ⟨k, hk⟩ := (hlim.eventually hU_nhds).exists
  exact hψ_out (θ k) hk

/-- **Prokhorov subsequence characterization of weak convergence** on a Polish Borel space: a
sequence `μs` of probability measures converges weakly to `μ` if and only if `{μs n}` is tight and
every weakly convergent subsequence of `μs` converges to `μ`. -/
theorem tendsto_iff_isTightMeasureSet_and_subseq_tendsto
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E} :
    Tendsto μs atTop (𝓝 μ) ↔
      IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure E)) ∧
        ∀ (φ : ℕ → ℕ) (ν : ProbabilityMeasure E),
          StrictMono φ → Tendsto (μs ∘ φ) atTop (𝓝 ν) → ν = μ := by
  refine ⟨fun h ↦ ⟨TauCeti.isTightMeasureSet_range_of_tendsto h, fun φ ν hφ hν ↦ ?_⟩,
    fun ⟨hTight, hsub⟩ ↦ tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight hsub⟩
  exact tendsto_nhds_unique hν (h.comp hφ.tendsto_atTop)

end MeasureTheory.ProbabilityMeasure
