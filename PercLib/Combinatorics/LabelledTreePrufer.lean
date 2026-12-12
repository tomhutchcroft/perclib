/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Prüfer codes for labelled trees

## Main results

* `SimpleGraph.IsTree.induce_compl_singleton_of_degree_eq_one`: deleting a leaf from a
  tree leaves a tree on the remaining vertices.
-/

namespace SimpleGraph

public section

/-- Deleting a degree-one vertex from a tree leaves a tree on the remaining vertices. -/
theorem IsTree.induce_compl_singleton_of_degree_eq_one {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {v : V} [Fintype ↑(G.neighborSet v)] (hdeg : G.degree v = 1) :
    (G.induce {v}ᶜ).IsTree :=
  ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdeg, hG.isAcyclic.induce _⟩

end

end SimpleGraph
