/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Probability.PoissonBinomialApproximation

/-! # Uniform Poisson-binomial approximation along a filter

The finite eventwise bounds give a uniform approximation whenever the row means
converge and the sums of squared success probabilities tend to zero.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators NNReal Topology unitInterval

namespace PercLib.Probability

/-- The finite-row Poisson approximation is eventually uniform over all
count events along any filter for which the two scalar error terms vanish. -/
theorem eventually_abs_measureReal_sub_poissonBinomial_lt {α : Type*} {l : Filter α}
    {ι : α → Type*} [∀ a, Fintype (ι a)] (p : ∀ a, ι a → unitInterval) {r : ℝ≥0}
    (hmean : Tendsto (fun a => ∑ i, (p a i : ℝ)) l (𝓝 (r : ℝ)))
    (hsquare : Tendsto (fun a => ∑ i, (p a i : ℝ) ^ 2) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ a in l, ∀ C : Set ℕ,
      |(TauCeti.Probability.poissonBinomialMeasure (p a)).real C -
        (ProbabilityTheory.poissonMeasure r).real C| < ε := by
  let rate : α → ℝ≥0 := fun a => ∑ i, unitInterval.toNNReal (p a i)
  have hrate : Tendsto (fun a => (rate a : ℝ)) l (𝓝 (r : ℝ)) := by
    simpa [rate] using hmean
  have habs : Tendsto (fun a => |(rate a : ℝ) - (r : ℝ)|) l (𝓝 0) := by
    simpa using (hrate.sub_const (r : ℝ)).abs
  have herror : Tendsto (fun a => (∑ i, (p a i : ℝ) ^ 2) + |(rate a : ℝ) - (r : ℝ)|)
      l (𝓝 0) := by
    simpa using hsquare.add habs
  intro ε hε
  filter_upwards [herror.eventually (Iio_mem_nhds hε)] with a ha C
  have hbound :=
    add_le_add (abs_measureReal_sub_poissonBinomial_le (p a) C)
      (abs_measureReal_sub_poisson_le (rate a) r C)
  exact ((abs_sub_le _ ((ProbabilityTheory.poissonMeasure (rate a)).real C) _).trans
    hbound).trans_lt ha

end PercLib.Probability
