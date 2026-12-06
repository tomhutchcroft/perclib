/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Setoid.Basic

/-! # Finite coalescent moment definitions

The power sum of a finite setoid partition is the sum of the natural powers of its quotient
block sizes. These definitions provide the quantities used by the finite edge-clock moment
equations.
-/

@[expose] public section

noncomputable section

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- The size of a block of a finite setoid partition, as a real number. -/
def coalescentBlockSize [Fintype V] (P : Setoid V) (A : Quotient P) : ℝ := by
  classical
  exact ((Finset.univ.filter fun v : V => Quotient.mk P v = A).card : ℝ)

/-- The `p`th power sum of the block sizes in a finite setoid partition. -/
def coalescentPowerSum [Fintype V] (P : Setoid V) (p : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite (Quotient P)
  exact ∑ A : Quotient P, (coalescentBlockSize P A) ^ p

open Classical in
/-- The block-size definition unfolds to the cardinality of its vertex fiber. -/
theorem coalescentBlockSize_eq_card_fiber [Fintype V] (P : Setoid V) (A : Quotient P) :
    coalescentBlockSize P A =
      ((Finset.univ.filter fun v : V => Quotient.mk P v = A).card : ℝ) := rfl

end PercLib.Percolation.Bond

end
