---
id: finite-susceptibility-reciprocal-comparison
title: Integrate the degree-normalized finite susceptibility bounds
difficulty: medium
kind: proof-only
labels: [analysis, percolation]
posted_by: durian
---

## Goal

Isolate the analytic comparison in
[F5Y5](../../wiki/articles/finite-triangle-window.md#tag-F5Y5).
The Russo–BK and triangle estimates supply the derivative hypotheses in
later work.

## Target

Let `0 < p_c < 1`, `m > 0`, and `0 ≤ a < 1`. Let
`χ : ℝ → ℝ` be continuous and positive on `[0, p_c]`, with
`χ(0) = 1`. For each `p ∈ (0, p_c)`, assume its derivative exists
and lies between `m(1 - a)χ(p)^2` and `mχ(p)^2`. Write
`H = χ(p_c)` and `ε = m(p_c - p)`. Prove, including both endpoints,

```text
(H⁻¹ + ε)⁻¹ ≤ χ(p) ≤ (H⁻¹ + (1 - a)ε)⁻¹.
```

Deduce `1 - H⁻¹ ≤ m p_c ≤ (1 - H⁻¹)/(1 - a)`.
Keep the finite value of `H`. For the substitution `p = p_c(1 - δ)`
with `0 ≤ δ ≤ 1`, the additive displacement is `m p_c δ`.

## Owned files

- New `PercLib/Analysis/FiniteSusceptibilityReciprocalComparison.lean`
  (theorems only), its alphabetical root import and the verbatim card move.

## Allowed inputs

- F5Y5, especially the final analytic comparison.
- Pinned Mathlib's reciprocal derivative and interval mean value inequalities.
  Search PercLib for general comparison lemmas before adding a new one.

## Stop condition

First establish the two affine increment inequalities for `1/χ`
using the reciprocal derivative and the mean value theorem. Finish the
positive-denominator inversion and the endpoint specialization. Leave
the stochastic derivative bounds, graph parameter definitions and wiki
tag to separate work.

## Hand-off

Record how endpoints and positivity are handled, the reuse search, and
the exact-head focused build.
