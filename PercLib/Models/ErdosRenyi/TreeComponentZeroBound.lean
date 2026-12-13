/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.ErdosRenyi.TreeComponentMoments
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# The probability of no selected tree component

At zero, the squared deviation of a count from its positive mean is the
square of that mean. A variance bound therefore controls the probability
of missing all selected tree-component sizes.

## Main results

* `measureReal_eq_zero_le_variance_div_sq` gives the general positive-mean bound.
* `erdosRenyi_tree_component_zero_bound` applies it to the tree-component count.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PercLib.Probability

/-- Chebyshev's inequality bounds the mass at zero of a square-integrable
random variable with positive mean. -/
theorem measureReal_eq_zero_le_variance_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (hm : 0 < ∫ ω, X ω ∂μ) :
    μ.real {ω | X ω = 0} ≤ variance X μ / (∫ ω, X ω ∂μ) ^ 2 := by
  let m := ∫ ω, X ω ∂μ
  have hsquare (ω : Ω) (hω : X ω = 0) : m ^ 2 ≤ (X ω - m) ^ 2 := by
    rw [hω, zero_sub, neg_sq]
  have hsub : {ω | X ω = 0} ⊆ {ω | m ≤ |X ω - m|} := by
    intro ω hω
    exact (sq_le_sq₀ hm.le (abs_nonneg _)).mp (by simpa only [sq_abs] using hsquare ω hω)
  calc
    μ.real {ω | X ω = 0} ≤ μ.real {ω | m ≤ |X ω - m|} := measureReal_mono hsub
    _ ≤ variance X μ / m ^ 2 := by
      have hnonneg : 0 ≤ variance X μ / m ^ 2 := div_nonneg (variance_nonneg X μ) (sq_nonneg _)
      simpa only [Measure.real, ENNReal.toReal_ofReal hnonneg] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX (c := m) hm)

end PercLib.Probability

namespace PercLib.Models

open SimpleGraph PercLib.Percolation.Bond

/-- A nonempty set of valid tree-component sizes gives a positive mean count.
At the variance threshold the probability that this count is zero is at most
the reciprocal of its mean. -/
theorem erdosRenyi_tree_component_zero_bound {N : ℕ} (hN : 2 ≤ N)
    (profile : Sym2 (Fin N) → unitInterval) (p : unitInterval)
    (hp : ∀ x y, x ≠ y → profile s(x, y) = p) (hp0 : 0 < (p : ℝ))
    (hthreshold : (p : ℝ) ≤ 1 / ((N : ℝ) + 1))
    (J : Finset ℕ) (hJne : J.Nonempty) (hJ : ∀ j ∈ J, 1 ≤ j ∧ j ≤ N) :
    let X (ω : Config (Fin N)) := ∑ j ∈ J, erdosRenyiTreeComponentCount j ω
    let m := ∫ ω, X ω ∂law profile
    0 < m ∧ (law profile).real {ω | X ω = 0} ≤ 1 / m := by
  classical
  intro X m
  let μ := law profile
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp1 : (p : ℝ) < 1 :=
    hthreshold.trans_lt ((div_lt_one₀ (by positivity : 0 < (N : ℝ) + 1)).2 (by linarith))
  have hcount_mean (j : ℕ) (hj : j ∈ J) :
      0 < ∫ ω, erdosRenyiTreeComponentCount j ω ∂μ := by
    obtain ⟨hj1, hjN⟩ := hJ j hj
    let v : Fin j := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hj1⟩
    have : Nonempty {T : SimpleGraph (Fin j) // T.IsTree} :=
      ⟨⟨starGraph v, isTree_starGraph v⟩⟩
    have htrees : (0 : ℝ) < (Nat.card {T : SimpleGraph (Fin j) // T.IsTree} : ℝ) := by
      exact_mod_cast (Nat.card_pos (α := {T : SimpleGraph (Fin j) // T.IsTree}))
    have hchoose : (0 : ℝ) < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjN
    unfold erdosRenyiTreeComponentCount erdosRenyiTreeComponentEvent
    dsimp only [μ]
    rw [erdosRenyi_integral_tree_component_count profile p hp j]
    exact mul_pos (mul_pos (mul_pos hchoose htrees) (pow_pos hp0 _))
      (pow_pos (sub_pos.mpr hp1) _)
  have hm : 0 < m := by
    change 0 < ∫ ω, ∑ j ∈ J, erdosRenyiTreeComponentCount j ω ∂μ
    rw [integral_finsetSum J (fun _ _ => Integrable.of_finite)]
    exact Finset.sum_pos hcount_mean hJne
  have hX : MemLp X 2 μ :=
    (memLp_two_iff_integrable_sq Integrable.of_finite.1).mpr Integrable.of_finite
  have hvar : variance X μ ≤ m :=
    erdosRenyi_variance_tree_component_count_le_mean profile p hp hp0 hthreshold J hJ
  refine ⟨hm, ?_⟩
  calc
    μ.real {ω | X ω = 0} ≤ variance X μ / m ^ 2 :=
      PercLib.Probability.measureReal_eq_zero_le_variance_div_sq hX hm
    _ ≤ m / m ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg m)
    _ = 1 / m := by field_simp [hm.ne']

end PercLib.Models
