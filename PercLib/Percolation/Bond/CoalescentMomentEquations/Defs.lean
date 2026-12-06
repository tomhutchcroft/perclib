/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Setoid.Basic
public import PercLib.Percolation.Bond.Basic

/-! # Finite coalescent moment definitions

The power sum of a finite setoid partition is the sum of the natural powers of its quotient
block sizes. These definitions provide the quantities used by the finite edge-clock moment
equations.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph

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

/-- The power sum unfolds to the sum of powers over the canonical quotient enumeration. -/
theorem coalescentPowerSum_eq_sum [Fintype V] (P : Setoid V) (p : ℕ) :
    coalescentPowerSum P p =
      letI := Fintype.ofFinite (Quotient P)
      ∑ A : Quotient P, coalescentBlockSize P A ^ p := rfl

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

end
