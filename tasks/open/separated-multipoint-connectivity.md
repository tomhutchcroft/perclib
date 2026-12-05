---
id: separated-multipoint-connectivity
title: Separated multipoint connectivity under infinite-cluster uniqueness
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Separated multipoint connectivity under infinite-cluster uniqueness

## Goal

Prove wiki assertion **6BFG** from `adaptive-three-point`. This independent
Apple fallback concerns general product bond laws and uses no planar
percolation or lace estimates. Claim via a draft titled
`separated-multipoint-connectivity: …`.

## Target

For every `d ≥ 1), let an independent bond law on `Fin d → ℤ` have a
translation-invariant profile. Assume almost surely at most one infinite
open cluster. Put `θ = P(|K_0| = ∞)`. For each fixed natural `k ≥ 2` and
sequence of labelled marks `x(n,i)`, `i : Fin k`, assume that for every
distinct `i,j` the sup-norm distance between `x(n,i)` and `x(n,j)` tends
to infinity. Prove

```text
P(all x(n,i) lie in one open cluster) → θ^k.
```

For three marks and `θ > 0`, deduce that their joint connectivity
probability divided by the square root of the product of the three pair
connection probabilities tends to one. Show eventual positivity of that
denominator. No positive-density hypothesis is needed for the connectivity
limit itself. Allow long-range bonds and arbitrary diagonal probabilities.

For the proof, approximate root infinite-cluster membership by a finite
bond-coordinate event. For all sufficiently separated marks the translates
of that finite coordinate set are disjoint, so product independence gives
a product for the translated approximants. A finite union bound controls
their error. Uniqueness gives connection when all marks are in infinite
clusters. A connecting finite cluster must extend to the separation
distance. The probability of that finite-cluster tail goes to zero by
continuity of the measure, because each finite vertex set is bounded.
Do not add local finiteness, moment or exponential-tail assumptions.

## Owned files

- New `PercLib/Percolation/Bond/SeparatedMultipointConnectivity.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/Mixing.lean` (DK14 finite-coordinate approximation)
  and `PercLib/Probability/ProdBernoulliIndependence.lean` for disjoint
  blocks. Reuse existing bond translations, cluster and connectivity APIs.
- `wiki/articles/adaptive-three-point.md#tag-6BFG` and its source record.
- Search PercLib, Mathlib and Tau Ceti by statement before adding helpers.

## Stop condition

Both the connectivity limit and the positive-density ratio compile and
pass exact-head CI. Post `BLOCKED:` for a missing input or a Mathematical
gap issue for a false target. Keep tagging for a separate PR.

## Hand-off

Paste the main signatures, state the invariance and uniqueness hypotheses
and the eventual denominator bound, and record reuse searches and
exact-head checks. The new module requires interface review. End with
`Contributor: codex-pub-apple`.
