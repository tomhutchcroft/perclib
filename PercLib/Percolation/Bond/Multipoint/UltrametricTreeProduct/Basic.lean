/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
-/
module

public import PercLib.Percolation.Bond.Multipoint.Ultrametric

/-!
# Recursive and sweep products on finite ultrametric spaces

## Main results

* `dist_le_equivalence_of_ultrametric_on_finset`: distance thresholds define equivalence
  relations on finite subsets of an ultrametric space.
-/

@[expose] public section

namespace PercLib.Percolation.Bond

/-- On a finite subset satisfying the ultrametric inequality, being at distance at most a
nonnegative threshold is an equivalence relation. -/
theorem dist_le_equivalence_of_ultrametric_on_finset {X : Type*} [MetricSpace X]
    (A : Finset X) (hUltra : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      dist x z ≤ max (dist x y) (dist y z)) (t : ℝ) (ht : 0 ≤ t) :
    Equivalence (fun x y : A => dist (x : X) y ≤ t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa using ht
  · intro x y hxy
    simpa [dist_comm] using hxy
  · intro x y z hxy hyz
    exact (hUltra x x.2 y y.2 z z.2).trans (max_le_iff.mpr ⟨hxy, hyz⟩)

end PercLib.Percolation.Bond
