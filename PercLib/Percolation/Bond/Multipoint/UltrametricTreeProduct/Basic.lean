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
* `pairwise_union_card_bound`: three pairwise-union counts dominate twice the total count.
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

/-- For three subsets covering a finite type, the sum of their three pairwise-union cardinalities
is at least twice the cardinality of the whole type. -/
theorem pairwise_union_card_bound {Q : Type*} [Fintype Q] [DecidableEq Q]
    (s₁ s₂ s₃ : Finset Q) (hcover : s₁ ∪ s₂ ∪ s₃ = Finset.univ) :
    2 * (Finset.univ : Finset Q).card ≤
      (s₁ ∪ s₂).card + (s₂ ∪ s₃).card + (s₃ ∪ s₁).card := by
  classical
  let p₁₂ := s₁ ∪ s₂
  let p₂₃ := s₂ ∪ s₃
  let p₃₁ := s₃ ∪ s₁
  have hmem : ∀ x : Q, x ∈ s₁ ∨ x ∈ s₂ ∨ x ∈ s₃ := by
    intro x
    have hx : x ∈ s₁ ∪ s₂ ∪ s₃ := by rw [hcover]; simp
    rcases (Finset.mem_union.mp hx) with hx | hx
    · rcases (Finset.mem_union.mp hx) with h₁ | h₂
      · exact Or.inl h₁
      · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr hx)
  have hcoverP : p₁₂ ∪ p₂₃ = Finset.univ := by
    ext x
    simp only [p₁₂, p₂₃, Finset.mem_union, Finset.mem_univ]
    have hx := hmem x
    tauto
  have hcoverI : (p₁₂ ∩ p₂₃) ∪ p₃₁ = Finset.univ := by
    ext x
    simp only [p₁₂, p₂₃, p₃₁, Finset.mem_union, Finset.mem_inter, Finset.mem_univ]
    have hx := hmem x
    tauto
  have hIE : p₁₂.card + p₂₃.card = (Finset.univ : Finset Q).card + (p₁₂ ∩ p₂₃).card := by
    calc
      p₁₂.card + p₂₃.card = (p₁₂ ∪ p₂₃).card + (p₁₂ ∩ p₂₃).card := by
        rw [Finset.card_union_add_card_inter]
      _ = (Finset.univ : Finset Q).card + (p₁₂ ∩ p₂₃).card := by rw [hcoverP]
  have hrest : (Finset.univ : Finset Q).card ≤ (p₁₂ ∩ p₂₃).card + p₃₁.card := by
    rw [← hcoverI]
    exact Finset.card_union_le _ _
  calc
    2 * (Finset.univ : Finset Q).card ≤
        ((Finset.univ : Finset Q).card + (p₁₂ ∩ p₂₃).card) + p₃₁.card := by omega
    _ = p₁₂.card + p₂₃.card + p₃₁.card := by rw [hIE]
    _ = (s₁ ∪ s₂).card + (s₂ ∪ s₃).card + (s₃ ∪ s₁).card := by rfl

end PercLib.Percolation.Bond
