/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Tactic.Abel

/-! # Root changes for translation-invariant tuple sums

Changing the root coordinate of a tuple is a bijective reindexing. Translation-invariant weights
therefore have the same possibly infinite sum over tuples rooted at either vertex.
-/

@[expose] public section

open scoped ENNReal

namespace PercLib.Analysis

variable {V G : Type*} [AddCommGroup G]

/-- Translation-invariant weights have equal sums over tuples rooted at either vertex.
The sum is an `ℝ≥0∞` sum, so no summability assumption is needed. -/
theorem tsum_rooted_tuple_eq (F : (V → G) → ℝ≥0∞)
    (hF : ∀ (x : V → G) (t : G), F (fun v => x v + t) = F x) (r s : V) :
    (∑' x : {x : V → G // x r = 0}, F x.1)
      = ∑' x : {x : V → G // x s = 0}, F x.1 := by
  let e : {x : V → G // x r = 0} ≃ {x : V → G // x s = 0} :=
    { toFun := fun x => ⟨fun v => x.1 v - x.1 s, by simp⟩
      invFun := fun y => ⟨fun v => y.1 v - y.1 r, by simp⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext v
        simp [x.2]
      right_inv := by
        intro y
        apply Subtype.ext
        funext v
        simp [y.2] }
  have hstep : ∀ x : {x : V → G // x r = 0}, F (e x).1 = F x.1 := by
    intro x
    have he : (e x).1 = fun v => x.1 v + (-x.1 s) := by
      funext v
      exact sub_eq_add_neg _ _
    rw [he, hF]
  calc
    (∑' x : {x : V → G // x r = 0}, F x.1)
      = ∑' x : {x : V → G // x r = 0}, F (e x).1 := (tsum_congr hstep).symm
    _ = ∑' x : {x : V → G // x s = 0}, F x.1 := Equiv.tsum_eq e (fun y => F y.1)

/-- Root change preserves every pairwise displacement. -/
theorem rootChange_preserves_displacement {r s : V} (x : {x : V → G // x r = 0}) (u v : V) :
    x.1 v - x.1 u = (fun w => x.1 w - x.1 s) v - (fun w => x.1 w - x.1 s) u := by
  dsimp
  abel

end PercLib.Analysis
