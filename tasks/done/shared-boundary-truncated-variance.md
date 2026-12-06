---
id: shared-boundary-truncated-variance
title: Shared-boundary variance bound for truncated cluster counts
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Shared-boundary variance bound for truncated cluster counts

## Goal

Prove **RD1J** for finite independent bond percolation with nonuniform
probabilities. This isolates the shared-boundary calculation used in
finite-cluster concentration.

## Target

Let `G` be a finite nonempty simple graph on `V`, with arbitrary
independent opening probabilities `p_e ∈ [0,1]` on its edges. Use zero
probability off the host. For `s : ℝ` with `s > 0`, write `Cₓ` for the
root cluster and `Zₛ = ∑ x, 1{|Cₓ| ≥ s}`. Set
`χ_<s(x) = E[|Cₓ| 1{|Cₓ| < s}]` and
`D = maxₓ ∑_{e ∋ x} p_e`. Prove all inequalities below.

```text
Var Zₛ
  ≤ ∑ x, χ_<s(x) +
    ∑ (u,v) with u ~ v, p_{u,v} ·
      E[|Cᵤ| |Cᵥ| 1{|Cᵤ| < s, |Cᵥ| < s, Cᵤ ≠ Cᵥ}]
  ≤ (1 + D*s) · ∑ x, χ_<s(x).
```

Sum over oriented edges. Deduce the constant-profile vertex-transitive
degree-`m` specialization `Var Zₛ ≤ (1 + m*p*s) * |V| * χ_<s(o)`
for any root `o`. Keep `s ≤ 1` and all endpoint probabilities.

For disjoint prescribed cluster atoms, prove that the product of their
separate probabilities is the joint probability times the closing
probability of their shared boundary. Use the form with multiplication
so deterministic edges cause no division by zero. Expand variance using
`Zₛ = |V| − Z_{<s}`, bound equal-cluster pairs by the first term, and
sum the distinct-cluster terms over oriented edges.

## Owned files

- New `PercLib/Percolation/Bond/SharedBoundaryVariance.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Percolation/Bond/ClusterLaw.lean` for finite atom
  factorization and `PercLib/Probability/Cylinder.lean` for finite
  independent boundary probabilities.
- Existing finite graph, variance and cluster API in PercLib and Mathlib.
  Search pinned Tau Ceti for variance and product-law results.
- `wiki/articles/finite-supercritical-clusters.md#tag-RD1J` and its proof.

## Stop condition

Both bounds and the transitive specialization build with
`lake build --wfail`. Leave tagging to a separate review. If the full
variance expansion blocks, hand off the independently proved disjoint
atom identity and report the exact missing lemma.

## Hand-off

Include the full Lean statements, orientation and endpoint conventions,
reuse searches, and exact-head gate results.
