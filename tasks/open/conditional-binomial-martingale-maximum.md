---
id: conditional-binomial-martingale-maximum
title: Conditional maximal bound for centered binomial martingale increments
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Conditional maximal bound for centered binomial martingale increments

## Goal

Prove **N9DF** from the finite supercritical clusters article, independently
of any particular random graph exploration.

## Target

On a probability space with a filtration `𝓕`, let a real martingale `M`
with `M₀ = 0` be given through time `N : ℕ`. For `1 ≤ i ≤ N`, assume the
law of `Mᵢ − Mᵢ₋₁` given `𝓕ᵢ₋₁` is the binomial law with parameters
`nᵢ : ℕ` and `pᵢ ∈ [0,1]`, centered by `nᵢ pᵢ`. The parameters can depend
on the past and satisfy `nᵢ pᵢ ≤ 2` almost surely. Use a conditional-law
interface that only requires testing this specified binomial kernel and
allows the endpoint probabilities. No independence across times or
uniform bound on the number of trials is assumed.

For deterministic `s : ℕ`, `h ≥ 1` with `s+h ≤ N`, and `u > 0`, prove

```text
P(max_{0 ≤ j ≤ h} |M_{s+j} − Mₛ| ≥ u | 𝓕ₛ)
  ≤ 2 * exp(−(1/8) * min (u²/h) u) almost surely.
```

Equivalently, for every event in `𝓕ₛ`, the probability of its intersection
with the displayed maximum event is at most the right-hand constant
times the probability of that event.

First show the conditional centered-binomial exponential-moment bound
`exp(2*θ²)` for `|θ| ≤ 1`. Use the associated nonnegative exponential
supermartingale or a bounded first-crossing argument for both signs.
For each sign take `θ = min (u/(4*h)) (1/2)`. Keep the term at `j = 0` in
the event and justify integrability when using real conditional
expectation.

## Owned files

- New `PercLib/Probability/ConditionalBinomialMaximum.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Probability/Concentration.lean`, Mathlib's binomial,
  conditional expectation and stopping-time APIs, and the pinned
  Tau Ceti concentration results. Search by statement before adding
  a general maximal inequality.
- `wiki/articles/finite-supercritical-clusters.md#tag-N9DF` and its proof.

## Stop condition

The conditional maximum bound builds with `lake build --wfail` at the
source constant. If the maximal step blocks, post its exact missing
statement and hand off the independent conditional exponential bound.
Leave tagging to a separate review.

## Hand-off

Provide the full Lean statement, the chosen conditional-law representation,
the reused stopping or maximal results, and the exact-head gate result.
