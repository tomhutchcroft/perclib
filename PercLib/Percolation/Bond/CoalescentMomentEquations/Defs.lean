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

open Finset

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

end PercLib.Percolation.Bond
