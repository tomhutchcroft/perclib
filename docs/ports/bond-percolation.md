# Bond percolation and the product law

Decision: **keep** PercLib's law and its existing bridge to Mathlib. `PercLib/Probability/ProdBernoulli.lean` defines `PercLib.Probability.prodBernoulli` as the law on subsets obtained from the independent proposition-valued coordinates `bernoulliMeasure True False (p i)`. The graph in `PercLib/Percolation/Bond/Basic.lean` is `SimpleGraph.fromEdgeSet ω` for `ω : Set (Sym2 V)`.

At Tau Ceti revision `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (tag `v4.36.0`), the survey searched for a random edge set, a graph built from open edges, and the heterogeneous product law on subsets itself. `TauCeti/Probability/Distributions/Bernoulli/Basic.lean` uses Mathlib's single-coordinate `bernoulliMeasure`. `TauCeti/Probability/Distributions/PoissonBinomial/Count.lean` identifies a finite product's count of successes with a law on ℕ. The count discards which edges are open, so it cannot identify the laws on configurations. There is no corresponding Tau Ceti bond model to bridge.

The existing `prodBernoulli_indicator` and `prodBernoulli_const` identify the homogeneous specializations with Mathlib's `setBernoulli`. No Lean or tag changes.
