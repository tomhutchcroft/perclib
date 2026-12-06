/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Meta.Tag
public import PercLib.Percolation.Bond.CoalescentMomentEquations

/-!
# Single and mixed cluster-mass moment equations

## Main results

* `coalescent_moment_equations`
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped NNReal

namespace PercLib.Percolation.Bond

open Classical in
/-- For the finite edge-clock coalescent, the first power sum is constant.
The single and labelled mixed power sums have the given generator polynomials,
and their expectations have the corresponding derivatives on the closed
nonnegative time half-line for every independent initial partition law. -/
@[tag "22H8"]
theorem coalescent_moment_equations {V ι : Type*} [Fintype V] [Fintype ι] :
    let S := coalescentPowerSum (V := V)
    let single (P : Setoid V) (p : ℕ) :=
      (1 / 2 : ℝ) * ∑ k ∈ Ico 1 p, (p.choose k : ℝ) *
        (S P (k + 1) * S P (p - k + 1) - S P (p + 2))
    let mixed (P : Setoid V) (p : ι → ℕ) :=
      (1 / 2 : ℝ) * ∑ J ∈ (univ : Finset ι).powerset.erase ∅,
        (∏ i ∈ univ \ J, S P (p i)) *
          ∑ k ∈ Fintype.piFinset (fun i : J => Ico 1 (p i)),
            (∏ i : J, ((p i).choose (k i) : ℝ)) *
              (S P ((∑ i : J, k i) + 1) *
                S P ((∑ i : J, p i) - (∑ i : J, k i) + 1) -
                S P ((∑ i : J, p i) + 2))
    let F (p : ι → ℕ) (P : Setoid V) := ∏ i, S P (p i)
    (∀ P, S P 1 = Fintype.card V) ∧
    (∀ P p, 2 ≤ p → coalescentGenerator P (fun Q => S Q p) = single P p) ∧
    (∀ P p, (∀ i, 2 ≤ p i) → coalescentGenerator P (F p) = mixed P p) ∧
    (∀ [IsEmpty ι] P p, coalescentGenerator P (F p) = 0) ∧
    (∀ [MeasurableSpace (Setoid V)] [MeasurableSingletonClass (Setoid V)]
        (ν : Measure (Setoid V)) [IsProbabilityMeasure ν],
      let E (G : Setoid V → ℝ) (u : ℝ) :=
        ∫ x : Setoid V × Config V, G (x.1 ⊔ (openGraph x.2).reachableSetoid)
          ∂ν.prod (law (intensityProfile (fun _ => 1) u.toNNReal))
      ∀ t : ℝ≥0,
        (∀ p, 2 ≤ p → HasDerivWithinAt (E fun P => S P p) (E (single · p) t) (Set.Ici 0) t) ∧
        HasDerivWithinAt (E fun P => S P 2) (E (fun P => S P 2 ^ 2 - S P 4) t) (Set.Ici 0) t ∧
        HasDerivWithinAt (E fun P => S P 3) (E (fun P => 3 * (S P 2 * S P 3 - S P 5)) t)
          (Set.Ici 0) t ∧
        (∀ p, (∀ i, 2 ≤ p i) → HasDerivWithinAt (E (F p)) (E (mixed · p) t) (Set.Ici 0) t) ∧
        (∀ [IsEmpty ι] p, HasDerivWithinAt (E (F p)) 0 (Set.Ici 0) t)) := by
  intro S single mixed F
  refine ⟨coalescentPowerSum_one, fun P p hp => coalescentGenerator_powerSum P (by omega),
    coalescentGenerator_powerSum_product, ?_,
    ?_⟩
  · intro _ P p
    exact coalescentGenerator_powerSum_empty_product P p
  intro _ _ ν _ E t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simpa only [E, Real.toNNReal_coe] using edgeClock_hasDerivWithinAt_powerSum ν hp t
  · simpa only [E, Real.toNNReal_coe] using edgeClock_hasDerivWithinAt_powerSum_two ν t
  · simpa only [E, Real.toNNReal_coe] using edgeClock_hasDerivWithinAt_powerSum_three ν t
  · intro p hp
    have hmix : mixed = fun P p => coalescentMixedPowerSumDrift P p := rfl
    rw [hmix]
    simpa only [E, Real.toNNReal_coe] using edgeClock_hasDerivWithinAt_powerSum_product ν p hp t
  · intro _ p
    exact edgeClock_hasDerivWithinAt_powerSum_empty_product ν p t

end PercLib.Percolation.Bond
