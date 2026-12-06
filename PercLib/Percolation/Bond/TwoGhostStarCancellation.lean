/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs

/-! # Split-edge cancellation on a three-vertex star

## Main results

* `star_ghost_witness_iff` enumerates the pairs of disjoint open paths to the marked vertices.
* `star_ghost_transition_probabilities` computes the four probabilities under uniform bits.
-/

@[expose] public section

namespace PercLib.Percolation.Bond

/-- The vertices `0, 1, 2` are the centre and the two leaves, and `u, v` say
which of them admit an open path to the respective field. The centre uses no edge.
The paths may both end at leaf `1` precisely when the first edge has been split
into distinct coordinates. The edge to leaf `2` is always shared. -/
theorem star_ghost_witness_iff (split : Bool) (u v : Fin 3 → Bool) :
    (∃ i j : Fin 3, u i = true ∧ v j = true ∧
      (i ≠ 2 ∨ j ≠ 2) ∧ (split = true ∨ i ≠ 1 ∨ j ≠ 1)) ↔
      ((u 0 && (v 0 || v 1 || v 2)) || ((u 1 || u 2) && v 0) ||
        (u 1 && v 2) || (u 2 && v 1) || (split && u 1 && v 1)) = true := by
  simp [Fin.exists_fin_succ]
  tauto

/-- Uniform counting on nine independent fair bits. Bits `0,1,2` are the
first and second copies of the first edge and the shared second edge. Bits
`3,4,5` and `6,7,8` are the vertex marks in the first and second fields.
An open simple path in the star is empty at the centre, or consists of the
unique edge to its marked leaf. The two constraints in `H` impose disjoint
coordinate use on those paths. -/
theorem star_ghost_transition_probabilities :
    let H := fun (split : Bool) (w : Fin 9 → Bool) =>
      let u := fun (i : Fin 3) =>
        w ⟨3 + i.val, by omega⟩ && (if i = 0 then true else if i = 1 then w 0 else w 2)
      let v := fun (j : Fin 3) =>
        w ⟨6 + j.val, by omega⟩ &&
          (if j = 0 then true else if j = 1 then w (if split then 1 else 0) else w 2)
      ∃ i j : Fin 3, u i = true ∧ v j = true ∧
        (i ≠ 2 ∨ j ≠ 2) ∧ (split = true ∨ i ≠ 1 ∨ j ≠ 1)
    let P := fun (A : (Fin 9 → Bool) → Prop) [DecidablePred A] =>
      ((Finset.univ.filter A).card : ℚ) / Fintype.card (Fin 9 → Bool)
    P (fun w => H true w ∧ ¬H false w ∧ w 0 = false ∧ w 1 = true) = 16 / 512 ∧
    P (fun w => H false w ∧ ¬H true w ∧ w 0 = true ∧ w 1 = false) = 15 / 512 ∧
    P (fun w => H true w ∧ ¬H false w ∧ w 0 = true ∧ w 1 = true) = 5 / 512 ∧
    P (H true) - P (H false) = 6 / 512 := by
  decide +kernel

end PercLib.Percolation.Bond
