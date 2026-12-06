---
id: signed-convolution-moments
title: Absolute second moments of signed convolutions
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Absolute second moments of signed convolutions

## Goal

Prove the signed convolution identities and bounds in wiki assertion **QA8C**
(`signed-kernel-moments`). This is a shared analysis prerequisite outside the
reserved lace area. Suggested for Apple after current maintainer assignments,
or as an independent fallback. Claim with a draft entitled
`signed-convolution-moments: …` and target integration if using its newer inputs.

## Target

For every integer dimension `d ≥ 1`, let `f,g : (Fin d → ℤ) → ℝ` be arbitrary
real kernels with `Summable (fun x => (1 + Q(x)) * |f x|)` and the corresponding
hypothesis for `g`, where `Q(x) = ∑ i, (x i : ℝ)^2`. The following symbols
are notation for the task, and need no new Lean declarations:

- `(f*g)(x) = ∑' y, f y * g (x-y)`, the lattice convolution.
- `m(f) = ∑' x, f x`, `L(f) = ∑' x, |f x|`.
- `b_i(f) = ∑' x, (x i : ℝ) * f x` and
  `S_ij(f) = ∑' x, (x i : ℝ) * (x j : ℝ) * f x`.
- `M₂(f) = ∑' x, Q(x) * |f x|`.

Prove these results as reusable untagged theorems:

1. The convolution's defining series is absolutely summable at every `x`.
   The sequence `(1 + Q(x)) * |(f*g)(x)|` is summable and
   `M₂(f*g) ≤ 2 * M₂(f) * L(g) + 2 * L(f) * M₂(g)`.
2. For all coordinates `i,j` (including `i=j`),
   `S_ij(f*g) = m(g) * S_ij(f) + m(f) * S_ij(g) +
   b_i(f) * b_j(g) + b_i(g) * b_j(f)`. This entrywise statement is the
   matrix identity. Establish absolute summability of the first-moment
   and matrix-entry summands used in the identity.
3. If `f(-x) = f(x)` and `g(-x) = g(x)` for all `x`, then their
   first moments vanish, and
   `∑' x, Q(x) * (f*g)(x) = m(g) * (∑' x, Q(x) * f x) +
   m(f) * (∑' x, Q(x) * g x)`.

The first two results require neither evenness nor nonnegativity. Allow zero
kernels, negative total masses, and infinite support. Use `Q(y+z) ≤
2 * Q(y) + 2 * Q(z)` to dominate the absolute double sums before changing
the order of summation. Pairing `x` with `-x` and taking the trace gives the
third result. No Fourier estimate or lace coefficient hypothesis is needed.

## Owned files

- New `PercLib/Analysis/SignedConvolutionMoments.lean` (theorems only).
- Its alphabetical import in `PercLib.lean`.
- Move this file to `tasks/done/` with the completed proof.

## Allowed inputs

- Mathlib's absolute summability, product sums, reindexing and arithmetic APIs.
- `PercLib/Analysis/DiscreteConvolution.lean` for existing nonnegative convolution
  identities when useful. Its `ℝ≥0∞` convolution is distinct from the signed
  series here. Search PercLib, Mathlib and pinned Tau Ceti by statement before
  writing a generic lemma.
- `wiki/articles/signed-kernel-moments.md#tag-QA8C` and its proof.
  `wiki/records/signed-kernel-moments.json` gives Heydenreich–van der Hofstad,
  17 March 2017 author manuscript, Exercise 7.1 and (7.1.12)–(7.1.13),
  printed p. 70.

## Stop condition

All three targets build with `--wfail`, then the exact-head gate and CI pass.
Keep the scope to the shared signed convolution result. Post `BLOCKED:` for
a missing prerequisite, or a Mathematical gap issue for a false target.
Do not change an existing definition or add a tag in this PR.

## Hand-off

Paste the full Lean signatures, the absolute summability used for each
rearrangement, reuse searches, and exact-head check results. Identify QA8C as
the candidate correspondence and the new module as requiring interface
review. End with `Contributor: codex-pub-apple`.
