/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.BoundarySusceptibility
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Exact connection loss for nested vertex deletions -/

@[expose] public section
noncomputable section

open MeasureTheory Set PercLib.Probability
open scoped ENNReal NNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

private theorem mem_localConn_iff_path_support {S : Set V} {v x : V} {ω : Config V} :
    ω ∈ localConn S v x ↔
      ∃ p : (openGraph ω).Walk v x, p.IsPath ∧ ∀ y ∈ p.support, y ∈ S := by
  classical
  constructor
  · rintro ⟨hv, hx, ⟨p⟩⟩
    let w : (openGraph ω).Walk v x := p.map (SimpleGraph.Embedding.induce S).toHom
    refine ⟨w.bypass, w.bypass_isPath, fun y hy => ?_⟩
    have hw := w.support_bypass_subset_support hy
    have hws : w.support = p.support.map Subtype.val :=
      SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce S).toHom p
    rw [hws] at hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    exact z.property
  · rintro ⟨p, _, hp⟩
    exact ⟨hp v p.start_mem_support, hp x p.end_mem_support, ⟨p.induce S hp⟩⟩

/-- Deleting every vertex in (A) can only remove connections present
after deleting a single vertex (u in A). -/
theorem localConn_nested_deletion_subset {A : Set V} {u : V}
    (hu : u ∈ A) (v x : V) :
    localConn Aᶜ v x ⊆ localConn ({u} : Set V)ᶜ v x :=
  localConn_mono_set (compl_subset_compl.mpr (singleton_subset_iff.mpr hu)) v x

/-- A connection lost under the larger deletion was present off (u),
and every open path avoiding (u) visits (A). This includes the
length-zero path when the endpoints coincide. -/
theorem localConn_nested_deletion_sdiff {A : Set V} {u : V}
    (hu : u ∈ A) (v x : V) :
    localConn ({u} : Set V)ᶜ v x \ localConn Aᶜ v x =
      {ω | ω ∈ localConn ({u} : Set V)ᶜ v x ∧
        ∀ p : (openGraph ω).Walk v x, p.IsPath →
          (∀ y ∈ p.support, y ≠ u) → ∃ y ∈ p.support, y ∈ A} := by
  classical
  ext ω
  constructor
  · rintro ⟨hconn, hnot⟩
    refine ⟨hconn, fun p hp _ => ?_⟩
    by_contra h
    apply hnot
    refine mem_localConn_iff_path_support.mpr ⟨p, hp, fun y hy hA => ?_⟩
    exact h ⟨y, hy, hA⟩
  · rintro ⟨hconn, hall⟩
    refine ⟨hconn, fun hA => ?_⟩
    obtain ⟨p, hp, hAvoid⟩ := mem_localConn_iff_path_support.mp hA
    have hAvoidU : ∀ y ∈ p.support, y ≠ u :=
      fun y hy h => hAvoid y hy (h.symm ▸ hu)
    obtain ⟨y, hy, hY⟩ := hall p hp hAvoidU
    exact hAvoid y hy hY

/-- The lost-connection event is measurable as the difference of
the two local connection events. -/
theorem measurableSet_localConn_nested_deletion_loss [Countable V]
    {A : Set V} {u : V} (hu : u ∈ A) (v x : V) :
    MeasurableSet {ω | ω ∈ localConn ({u} : Set V)ᶜ v x ∧
      ∀ p : (openGraph ω).Walk v x, p.IsPath →
        (∀ y ∈ p.support, y ≠ u) → ∃ y ∈ p.support, y ∈ A} := by
  rw [← localConn_nested_deletion_sdiff hu v x]
  exact (measurableSet_localConn _ _ _).diff (measurableSet_localConn _ _ _)

/-- A vertex outside the deleted set keeps its length-zero connection. -/
theorem localConn_nested_deletion_loss_self {A : Set V} {u v : V}
    (hu : u ∈ A) (hv : v ∉ A) :
    localConn ({u} : Set V)ᶜ v v \ localConn Aᶜ v v = ∅ := by
  have hv' : v ∈ ({u} : Set V)ᶜ :=
    (compl_subset_compl.mpr (singleton_subset_iff.mpr hu)) hv
  rw [localConn_self hv', localConn_self (show v ∈ Aᶜ from hv), sdiff_self]

/-- The exact loss identity under the common bond product law. -/
theorem law_localConn_nested_deletion [Countable V] (q : Sym2 V → unitInterval)
    {A : Set V} {u : V} (hu : u ∈ A) (v x : V) :
    law q (localConn Aᶜ v x) =
      law q (localConn ({u} : Set V)ᶜ v x) -
        law q {ω | ω ∈ localConn ({u} : Set V)ᶜ v x ∧
          ∀ p : (openGraph ω).Walk v x, p.IsPath →
            (∀ y ∈ p.support, y ≠ u) → ∃ y ∈ p.support, y ∈ A} := by
  rw [← localConn_nested_deletion_sdiff hu v x]
  have h := measure_add_sdiff (μ := law q)
    (measurableSet_localConn Aᶜ v x).nullMeasurableSet (localConn ({u} : Set V)ᶜ v x)
  rw [union_eq_self_of_subset_left (localConn_nested_deletion_subset hu v x)] at h
  exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) h

/-- A deleted set read from a fixed second configuration is a parameter
of the event. The probability is still the original law on the sampled
configuration. -/
theorem law_localConn_nested_deletion_fixed_configuration [Countable V] (q : Sym2 V → unitInterval)
    (D : Config V → Set V) (η : Config V) {u v x : V} (hu : u ∈ D η) :
    law q (localConn (D η)ᶜ v x) =
      law q (localConn ({u} : Set V)ᶜ v x) -
        law q {ω | ω ∈ localConn ({u} : Set V)ᶜ v x ∧
          ∀ p : (openGraph ω).Walk v x, p.IsPath →
            (∀ y ∈ p.support, y ≠ u) → ∃ y ∈ p.support, y ∈ D η} :=
  law_localConn_nested_deletion q hu v x

end PercLib.Percolation.Bond
