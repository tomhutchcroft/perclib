---
id: finite-edge-clock-moment-equations
title: Single and mixed power-sum equations for the finite edge-clock coalescent
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

## Goal

Prove wiki assertion **22H8** from the finite generator already in PercLib.
This supplies the moment identities used in the centered coalescent equations.

## Target

For each setoid partition P of a finite vertex type V, let S_p(P) be the
sum of |B|^p over its quotient blocks B. Establish S_1(P) = |V|.
Use the initial partition law and rate-one clock snapshot of
`edgeClock_expectation_derivative`, so that the initial law is arbitrary and
independent of the clocks.

For each integer p ≥ 2, show that the derivative of the expectation of S_p
is the expectation of

```text
(1/2) * Σ_{1 ≤ k < p} choose(p,k)
  * (S_{k+1} S_{p-k+1} - S_{p+2}).
```

Record the order-two and order-three corollaries with respective integrands
`S₂² − S₄` and `3 (S₂ S₃ − S₅)`. For a finite family of labelled factors
p_i ≥ 2, including repeated values, prove the generator formula for their
product. Write D_I = Σ_{i∈I} p_i. The integrand is exactly

```text
(1/2) * Σ_{∅ ≠ I} (Π_{i ∉ I} S_{p_i}) *
  Σ_{(k_i)_{i∈I}, 1 ≤ k_i < p_i} (Π_{i∈I} choose(p_i,k_i)) *
    (S_{1+Σ k_i} S_{1+D_I−Σ k_i} − S_{2+D_I}).
```

Give its expectation derivative on the nonnegative time half-line, including
the right derivative at zero. Include the empty product, whose generator
vanishes. Derivative statements use the same `Ici 0` convention as the existing
generator. The tagged theorem should restate the library results.

## Owned files

- `PercLib/Percolation/Bond/CoalescentMomentEquations/Defs.lean` (new)
- `PercLib/Percolation/Bond/CoalescentMomentEquations.lean` (new)
- `PercLib/Percolation/Bond/Tags/CoalescentMomentEquations.lean` (new)
- Their root imports and the verbatim task-card move.

## Allowed inputs

- `PercLib/Percolation/Bond/FiniteEdgeClockCoalescent.lean`, especially
  `edgeClock_expectation_derivative` and its quotient-block size convention.
- [Article statement](../../wiki/articles/multiplicative-coalescent.md#tag-22H8) and its source record.
- Pinned Mathlib finite sums, binomial expansion, unordered pairs and calculus.

## Stop condition

First prove the single-merger power-sum increment by identifying the two
merged blocks, then expand the product over labelled factors and remove the
ordered-pair diagonal. Finish when the generator and derivative identities
above build and the live tag is mapped. If the existing block merger or
generator disagrees with the source, report the exact mismatch before changing
any existing API.

## Hand-off

List the exact declarations and tag, the library reuse searches, the scoped
build and axiom audit, and how the right derivative at zero and the empty
product are covered.
