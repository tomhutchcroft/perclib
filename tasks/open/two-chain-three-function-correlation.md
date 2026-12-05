---
id: two-chain-three-function-correlation
title: Three-function correlation on two ordered coordinates
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Three-function correlation on two ordered coordinates

## Goal

Prove wiki assertion **LGXD**, the three-function Lieb–Sahi inequality
on the unit square and on products of two finite chains. This is an
independent Apple fallback. Claim via a draft titled
`two-chain-three-function-correlation: …`.

## Target

For the product of two uniform laws on `[0,1]`, let `f,g,h` be bounded
nonnegative measurable real functions which are coordinatewise monotone,
all in the same direction. Prove nonnegativity of PercLib's existing
three-function `higherCorrelation`. Establish the same result for the
product of any two finite totally ordered probability spaces with
arbitrary marginal weights, including zero masses.

The three-function expression is
```text
2 E[fgh] - E[fg] E[h] - E[fh] E[g] - E[gh] E[f] + E[f] E[g] E[h].
```
Use the library's existing expression and verify the explicit formula
if helpful. The wiki's route is finite-grid minimization for monotone
indicator sets, grid approximation on the square, layer cake for the
functions, and a monotone quantile map for arbitrary finite marginals.
An equivalent proof is welcome. Include both common monotonicity
directions, and do not assume the own-coordinate marginal weights
are equal or that the functions are rectangles.

## Owned files

- New `PercLib/Probability/TwoChainThreeFunctionCorrelation.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/HigherCorrelation.lean`,
  `ConditionalCorrelation.lean`, and the existing layer-cake and
  two-function product-correlation APIs.
- `wiki/articles/adaptive-three-point.md#tag-LGXD`, its source record,
  and Lieb–Sahi (2022), section 2.
- Search PercLib, Mathlib and Tau Ceti by statement before adding helpers.

## Stop condition

Both product-space results compile and pass exact-head CI. Post
`BLOCKED:` for missing inputs or a Mathematical gap issue for a false
target. Leave the correspondence tag for a separate PR.

## Hand-off

Paste the main Lean signatures, list reuse searches and describe the
finite-to-continuous transfer and arbitrary-weight specialization. Give
exact-head checks. The module requires interface review. End with
`Contributor: codex-pub-apple`.
