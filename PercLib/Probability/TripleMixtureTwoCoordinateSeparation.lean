/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.NormNum

/-!
# Two-coordinate separation for fair-bit triple mixtures

A choice of mixture component at each coordinate and a single choice for
the whole configuration give different probabilities for six ones.

## Main results

* `tripleMixture_twoCoordinate_allOnes` evaluates the two finite
  weighted sums and compares them strictly.
-/

@[expose] public section

open scoped BigOperators

namespace PercLib.Probability

/-- The all-ones mass is `9/64` for independent mixture choices at the two
coordinates and `11/64` for a single choice of component. -/
theorem tripleMixture_twoCoordinate_allOnes :
    let sharedMass : Bool × Bool × Bool → ℚ := fun w =>
      if w.1 = w.2.1 ∧ w.1 = w.2.2 then 1 / 2 else 0
    let independentMass : Bool × Bool × Bool → ℚ := fun _ => 1 / 8
    let mixedMass : Bool × Bool × Bool → ℚ := fun w =>
      (2 / 3) * sharedMass w + (1 / 3) * independentMass w
    let coordinatewise : (Bool × Bool × Bool) × (Bool × Bool × Bool) → ℚ := fun x =>
      mixedMass x.1 * mixedMass x.2
    let whole : (Bool × Bool × Bool) × (Bool × Bool × Bool) → ℚ := fun x =>
      (2 / 3) * (sharedMass x.1 * sharedMass x.2) +
        (1 / 3) * (independentMass x.1 * independentMass x.2)
    let allOnesMass : ((Bool × Bool × Bool) × (Bool × Bool × Bool) → ℚ) → ℚ :=
      fun mass => ∑ x, if x = ((true, true, true), (true, true, true)) then mass x else 0
    allOnesMass coordinatewise = 9 / 64 ∧ allOnesMass whole = 11 / 64 ∧
      allOnesMass coordinatewise < allOnesMass whole := by
  intro sharedMass independentMass mixedMass coordinatewise whole allOnesMass
  have hsingle (mass : (Bool × Bool × Bool) × (Bool × Bool × Bool) → ℚ) :
      allOnesMass mass = mass ((true, true, true), (true, true, true)) := by
    simp [allOnesMass]
  simp only [hsingle]
  norm_num [coordinatewise, whole, mixedMass, sharedMass, independentMass]

end PercLib.Probability
