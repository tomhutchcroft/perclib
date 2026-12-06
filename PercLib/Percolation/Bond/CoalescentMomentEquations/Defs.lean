/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Percolation.Bond.FiniteEdgeClockCoalescent

/-!
# Block power sums of a finite partition

The block containing a quotient point is measured by the finite fiber of the
quotient projection, as in the edge-clock generator.
-/

@[expose] public section

open Finset SimpleGraph

namespace PercLib.Percolation.Bond

open Classical in
/-- The real-valued size of the block represented by a point of the quotient. -/
noncomputable def coalescentBlockSize {V : Type*} [Fintype V] (P : Setoid V)
    (A : Quotient P) : ℝ :=
  ((univ.filter fun x => Quotient.mk P x = A).card : ℝ)

/-- The sum of the \(p\)-th powers of the block sizes. -/
noncomputable def coalescentPowerSum {V : Type*} [Fintype V] (P : Setoid V) (p : ℕ) : ℝ :=
  letI := Fintype.ofFinite (Quotient P)
  ∑ A : Quotient P, coalescentBlockSize P A ^ p

open Classical in
/-- The unordered block-pair generator of the finite edge-clock coalescent. -/
noncomputable def coalescentGenerator {V : Type*} [Fintype V] (P : Setoid V)
    (F : Setoid V → ℝ) : ℝ :=
  letI := Fintype.ofFinite (Quotient P)
  let d := coalescentBlockSize P
  let rate := Sym2.lift ⟨fun A B => d A * d B, fun A B => mul_comm (d A) (d B)⟩
  let representative := Sym2.map (fun A : Quotient P => A.out)
  ∑ AB ∈ univ.filter (fun AB : Sym2 (Quotient P) => ¬ AB.IsDiag),
    rate AB * (F (P ⊔ (openGraph {representative AB}).reachableSetoid) - F P)

open Classical in
/-- The drift polynomial for a product of power sums indexed by a finite label type.
The subset selects the factors changed by a merger, and the inner family selects
an internal binomial term from each of those factors. -/
noncomputable def coalescentMixedPowerSumDrift {V ι : Type*} [Fintype V] [Fintype ι]
    (P : Setoid V) (p : ι → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ J ∈ (univ : Finset ι).powerset.erase ∅,
    (∏ i ∈ univ \ J, coalescentPowerSum P (p i)) *
      ∑ k ∈ Fintype.piFinset (fun i : J => Ico 1 (p i)),
        (∏ i : J, ((p i).choose (k i) : ℝ)) *
          (coalescentPowerSum P ((∑ i : J, k i) + 1) *
            coalescentPowerSum P ((∑ i : J, p i) - (∑ i : J, k i) + 1) -
            coalescentPowerSum P ((∑ i : J, p i) + 2))

end PercLib.Percolation.Bond
