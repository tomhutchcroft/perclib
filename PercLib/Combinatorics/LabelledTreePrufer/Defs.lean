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
* `SimpleGraph.IsPruferDecodeGraph`: a graph obtained by the reverse construction,
  joining the final two labels and then adding each deleted-label edge.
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

/-- `IsPruferDecodeGraph S code G` means that `G` is constructed from `code` by the
Prüfer decoder on the original-label set `S`: join the final two labels, then at each
preceding state add the edge from the least label absent from the remaining code to its
head. -/
inductive IsPruferDecodeGraph {V : Type*} [LinearOrder V] :
    Finset V → List V → SimpleGraph V → Prop
  | stop {S : Finset V} {u v : V} (hne : u ≠ v) (hS : S = {u, v}) :
      IsPruferDecodeGraph S [] (edge u v)
  | step {S : Finset V} {v w : V} {code : List V} {H : SimpleGraph V}
      (hv : v ∈ S) (hvcode : v ∉ w :: code)
      (hleast : ∀ z : V, z ∈ S → z ∉ w :: code → v ≤ z)
      (hw : w ∈ S.erase v)
      (rest : IsPruferDecodeGraph (S.erase v) code H) :
      IsPruferDecodeGraph S (w :: code) (H ⊔ edge v w)

end

end SimpleGraph
