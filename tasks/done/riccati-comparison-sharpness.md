---
id: riccati-comparison-sharpness
title: Give equality and a counterexample for the Riccati comparison
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Check the comparison scale and the divergence premise discussed in
[DUWG](../../wiki/articles/marginal-ode.md#tag-DUWG).

## Target

For real A, α and r₀ > 0, take f(r) = (α/A)*r^α. Show f is positive
for r ≥ r₀, tends to positive infinity, and has derivative within
[r₀,∞) equal to A*r^(-α-1)*f(r)^2 at every r ≥ r₀. This realizes
equality in both comparison bounds, including the initial endpoint.

For the same parameters let g(r) = 1. Verify its positive value and the
reversed derivative inequality (its derivative is zero). Show that for
some r ≥ r₀, g(r) < (α/A)*r^α, and that g does not tend to positive
infinity. This gives the source's counterexample when divergence is dropped.

## Owned files

- New `PercLib/Analysis/RiccatiComparisonSharpness.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

DUWG, `PercLib/Analysis/RiccatiComparison.lean` and pinned real-power,
derivative and filter APIs. Ordinary derivatives of the two explicit functions
at positive radii may be restricted to the half-line.

## Stop condition

Stop at the two explicit examples. If the real-power derivative identity
blocks, report the precise goal and finish the constant counterexample first.

## Hand-off

Report the real-power identities reused and the exact-head checks.
