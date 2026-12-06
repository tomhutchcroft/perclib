/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PercLib.Percolation.Bond.Basic

/-!
# Tree component counts in a finite Erdős–Rényi graph

The component event records a tree on its support and no open boundary edges.
Counts sum this event over supports of the prescribed size.
-/

@[expose] public section

open PercLib.Percolation.Bond SimpleGraph

namespace PercLib.Models

/-- The event that the given support is exactly one component and its induced
open graph is a tree. -/
def erdosRenyiTreeComponentEvent {N : ℕ} (S : Finset (Fin N)) : Set (Config (Fin N)) :=
  {ω | ((openGraph ω).comap (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ Fin N)).IsTree ∧
    ∀ x ∈ S, ∀ y ∉ S, ¬ (openGraph ω).Adj x y}

/-- The number of size-`j` tree components, counted by their vertex supports
and viewed as a real-valued random variable. -/
noncomputable def erdosRenyiTreeComponentCount {N : ℕ} (j : ℕ) (ω : Config (Fin N)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
    (erdosRenyiTreeComponentEvent S).indicator 1 ω

namespace ErdosRenyiTreeComponentMoments

open Classical in
/-- The prescribed graph edges on a component support, viewed in the ambient graph. -/
noncomputable def erdosRenyiRequiredOpen {N : ℕ} (V : Finset (Fin N)) (G : SimpleGraph V) :
    Finset (Sym2 (Fin N)) :=
  (G.map (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N)).edgeFinset

open Classical in
/-- The remaining internal edges and all boundary edges of a component support. -/
noncomputable def erdosRenyiRequiredClosed {N : ℕ}
    (V : Finset (Fin N)) (G : SimpleGraph V) : Finset (Sym2 (Fin N)) :=
  ((⊤ : SimpleGraph V).map (⟨Subtype.val, Subtype.val_injective⟩ : V ↪ Fin N)).edgeFinset \
    erdosRenyiRequiredOpen V G ∪
    (V ×ˢ Vᶜ).image (fun a ↦ s(a.1, a.2))

/-- The count of ordered tree-component pairs with disjoint supports. -/
noncomputable def erdosRenyiDistinctTreeComponentPairs {N : ℕ} (j k : ℕ)
    (ω : Config (Fin N)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j, ∑ U ∈ Sᶜ.powersetCard k,
    (erdosRenyiTreeComponentEvent S ∩ erdosRenyiTreeComponentEvent U).indicator 1 ω

end ErdosRenyiTreeComponentMoments

end PercLib.Models
