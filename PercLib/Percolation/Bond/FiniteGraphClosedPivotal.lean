/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.Pivotal
public import PercLib.Probability.DeterminedIndependence
public import PercLib.Probability.DeterministicModification
public import PercLib.Probability.RussoIntegral
public import PercLib.Probability.Superposition
public import PercLib.Probability.Tags.Russo

/-!
# Closed pivotal probabilities on a finite graph
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set PercLib.Probability

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- The Bernoulli law on the edge subtype extends by closed pairs outside the graph. -/
theorem finiteGraph_prodBernoulli_map_edgeSubtype (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (p : unitInterval) :
    (prodBernoulli (fun _ : G.edgeSet => p)).map (fun ω => Subtype.val '' ω) =
      law (fun e => if e ∈ G.edgeSet then p else 0) := by
  rw [← prodBernoulli_map_preimage_val (fun _ : Sym2 V => p) G.edgeSet,
    Measure.map_map (measurable_image_val G.edgeSet)
      (Measurable.of_mem fun e => (measurableSet_mem e.val).mem)]
  change (prodBernoulli (fun _ : Sym2 V => p)).map
    (fun ω => Subtype.val '' (Subtype.val ⁻¹' ω : Set G.edgeSet)) = _
  simp only [image_preimage_eq_inter_range, Subtype.range_coe]
  exact prodBernoulli_map_inter _ _

/-- The homogeneous profile of a simple graph, clipped outside the probability interval. -/
def finiteGraphProfile (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)]
    (t : ℝ) (e : Sym2 V) : unitInterval :=
  if e ∈ G.edgeSet then projIcc 0 1 zero_le_one t else 0

/-- The derivative of a fixed-terminal connection probability, multiplied by the
closed-edge factor, is the sum of the closed-pivotal probabilities over graph edges. -/
theorem finiteGraph_one_sub_mul_deriv_conn [Fintype V] (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] (x y : V) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (1 - t) * deriv (fun u => (law (finiteGraphProfile G u)).real (conn x y)) t =
      ∑ e ∈ Finset.univ.filter (· ∈ G.edgeSet),
        (law (finiteGraphProfile G t)).real
          {ω | (insert e ω ∈ conn x y ∧ ω \ {e} ∉ conn x y) ∧ e ∉ ω} := by
  classical
  let q (e : Sym2 V) (u : ℝ) := if e ∈ G.edgeSet then u else 0
  let dq (e : Sym2 V) : ℝ := if e ∈ G.edgeSet then 1 else 0
  have hq (e : Sym2 V) : HasDerivAt (q e) (dq e) t := by
    by_cases he : e ∈ G.edgeSet
    · simpa [q, dq, he] using hasDerivAt_id' t
    · simpa [q, dq, he] using hasDerivAt_const t (0 : ℝ)
  have hp (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (e : Sym2 V) :
      (finiteGraphProfile G u e : ℝ) = q e u := by
    by_cases he : e ∈ G.edgeSet
    · simp [finiteGraphProfile, q, he, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
    · simp [finiteGraphProfile, q, he]
  have hupper : IsUpperSet (conn x y) := fun _ _ h => conn_mono h
  have h := (FiniteProfile.russo_event_polynomial_and_probability q dq t hq
    (finiteGraphProfile G) (Ioo 0 1) (hp t ht) hp hupper).2
  simp only [law]
  rw [(h.hasDerivAt (isOpen_Ioo.mem_nhds ht)).deriv]
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ G.edgeSet
  · simp only [ite_eq_left he]
    have hf := prodBernoulli_real_closed_pivotal_of_measurableSet
      (finiteGraphProfile G t) (measurableSet_conn x y) e
    simpa [dq, q, he, hp t ht e] using hf.symm
  · simp [dq, he]

end PercLib.Percolation.Bond
