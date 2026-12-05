---
id: conditional-separated-direct-edges
title: Conditional direct-edge probabilities between separated bulk sets
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Conditional direct-edge probabilities between separated bulk sets

## Goal

Prove **TKAS** from `displacement-kernels` as a standalone consequence
of the existing product bond law and explicit scalar intensity bounds.
This is an independent Apple fallback. Claim via a draft titled
`conditional-separated-direct-edges: …`.

## Target

On the integer lattice of dimension `d≥1` let `J` be symmetric and
nonnegative, with `c*‖z‖^(-d-α) ≤ J(z) ≤ C*‖z‖^(-d-α)` beyond a
fixed radius, for positive `c,C,α`. Fix `β>0` and use bond profile
`1-exp(-β*J(y-x))`. For each real `R≥1`, take disjoint deterministic
finite sets `U_R,V_R` with all cross distances in `[aR,bR]`,
`0<a≤b`. Let `F_R` reveal all coordinates except unordered cross
bonds. Let `A_R⊆U_R,B_R⊆V_R` be measurable for `F_R`.
Write `W_R = ∑_{x∈A_R,y∈B_R} J(y-x)` and let `N_R` count open
bonds between the selections. Prove almost surely
`P(N_R=0|F_R)=exp(-β*W_R)` and
`E[N_R|F_R]=∑_{x∈A_R,y∈B_R}(1-exp(-β*J(y-x)))`, including empties.

If `ρR^d ≤ |A_R|,|B_R| ≤ MR^d` almost surely for all large `R`,
where `0<ρ≤M` are fixed, use
`k₁=c*ρ²*b^(-d-α)` and `k₂=C*M²*a^(-d-α)`.
For all sufficiently large `R`, almost surely,
`k₁R^(d-α)≤W_R≤k₂R^(d-α)`, the conditional mean is between
`β*k₁*R^(d-α)/2` and `β*k₂*R^(d-α)`, and the conditional
no-edge probability is between `exp(-β*k₂*R^(d-α))` and
`exp(-β*k₁*R^(d-α))`. Deduce the three conditional and averaged
regimes for at least one edge: convergence uniformly to one when
`α<d`, separation from zero and one at equality, and order
`R^(d-α)` when `α>d`. Express uniformity by deterministic
almost-sure bounds for each large radius. The bulk lower bounds
are hypotheses and no claim about how the sets were generated is needed.

## Owned files

- New `PercLib/Percolation/Bond/ConditionalSeparatedDirectEdges.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Percolation/Bond/Wiring/BoundaryLaw.lean` for injected
  coordinate families and block independence, plus the product-law
  and transcript APIs.
- `wiki/articles/displacement-kernels.md#tag-TKAS` and its source record.
- Mathlib conditional expectations, finite sums and scalar exponential
  bounds. Search PercLib, Tau Ceti and Mathlib before adding helpers.

## Stop condition

The conditional identities, bounds and three regimes compile and pass
exact-head CI. Leave the correspondence tag for a separate PR. Post
`BLOCKED:` with the exact missing input if needed.

## Hand-off

Give main signatures and identify the conditional product-law step.
List reuse searches, constant dependencies and exact-head validation.
End with `Contributor: codex-pub-apple`.
