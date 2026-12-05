---
id: signed-quadratic-fourier-moments
title: Quadratic Fourier expansion and signed second moments
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Quadratic Fourier expansion and signed second moments

## Goal

Prove wiki assertion **IVH2**. This is an open shared analysis prerequisite in
the lace-area map, and uses no lace estimates or unmerged convolution lemmas.
Suggested as an Apple fallback. Claim with a draft titled
`signed-quadratic-fourier-moments: …`.

## Target

Let `d ≥ 1`, `f : (Fin d → ℤ) → ℝ` be even, with `Summable (fun x => |f x|)`.
Write `F(k) = ∑' x, f x * cos(k·x)`, with real dot product and Euclidean
norm on the embedded lattice and the frequency space. The following symbols
are notation for the task. Use existing Fourier definitions as applicable,
or spell the cosine series and quadratic form inline.

1. If `Summable (fun x => |x|² * |f x|)`, write `M₂ = ∑' x, |x|² * |f x|`. Use the matrix
   entries in the statement by the convergent series
   `S_ij = ∑' x, x_i * x_j * f x`. Prove
   `F(0) - F(k) = ½ kᵀ S k + o(|k|²)` as `k → 0` and
   `|F(0) - F(k)| ≤ ½ |k|² M₂` for all `k`.
   Equivalently the quadratic form is `∑' x, (k·x)^2 * f x`; establish
   absolute convergence of the matrix entries.
2. For the converse, assume `f ≥ 0` and absolute mass summability. If for
   each coordinate `i` there is `C_i ≥ 0`
   with `∑' x, (1 - cos(t * x_i)) * f x ≤ C_i * t²` for every
   sufficiently small nonzero real `t`, prove summability of
   `x_i² * f x` with sum at most `2*C_i`, and summability of
   `|x|² * f x` with sum at most `2 * ∑ i, C_i`.

State the first bound for genuinely signed kernels and the converse only for
nonnegative kernels. Include zero kernels and infinite support. Use the
cosine remainder and absolute summability to justify the multivariable
little-oh, and Fatou or finite partial sums for the converse.

## Owned files

- New `PercLib/Analysis/SignedQuadraticFourierMoments.lean` (theorems only).
- Its alphabetical import in `PercLib.lean`.
- Move the card to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Analysis/LatticeFourier/{Defs,Basic}.lean` and
  `PercLib/Models/LongRange/FourierSymbol.lean` where useful.
- Mathlib's cosine bounds, finite-dimensional Euclidean API, absolute
  summability, dominated convergence and asymptotics. Search Mathlib,
  Tau Ceti and PercLib by statement.
- `wiki/articles/signed-kernel-moments.md#tag-IVH2` and the source locator
  in `wiki/records/signed-kernel-moments.json`.

## Stop condition

All bounds compile with the stated constants and scope, then exact-head CI
passes. Post `BLOCKED:` for a missing input or a Mathematical gap issue for a
false statement. Keep tagging for a separate correspondence PR.

## Hand-off

Paste the main Lean signatures, describe normalizations and reused results,
and give exact-head checks. The new theorem module needs interface review.
End with `Contributor: codex-pub-apple`.
