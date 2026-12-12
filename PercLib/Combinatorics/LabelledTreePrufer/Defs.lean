/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Prüfer-code definitions

## Main definitions

* `SimpleGraph.IsPruferCodeList`: a list obtained by repeatedly recording the neighbor
  of the least remaining leaf until two labels remain.
-/

namespace SimpleGraph

public section

/-- `IsPruferCodeList G S code` means that `code` records the neighbors of the least
leaves deleted successively from the graph induced by the original-label set `S`,
stopping when two labels remain. -/
inductive IsPruferCodeList {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    Finset V → List V → Prop
  | stop {S : Finset V} (hcard : S.card = 2) : IsPruferCodeList G S []
  | step {S : Finset V} {v w : V} {code : List V}
      (hv : v ∈ S)
      (hleaf : ((G.induce (↑S : Set V)).neighborSet ⟨v, hv⟩).ncard = 1)
      (hleast : ∀ z : V, ∀ hz : z ∈ S,
        ((G.induce (↑S : Set V)).neighborSet ⟨z, hz⟩).ncard = 1 → v ≤ z)
      (hw : w ∈ S) (hadj : G.Adj v w)
      (huniq : ∀ z : V, z ∈ S → G.Adj v z → z = w)
      (rest : IsPruferCodeList G (S.erase v) code) :
      IsPruferCodeList G S (w :: code)

end

end SimpleGraph
