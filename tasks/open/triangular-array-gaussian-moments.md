---
id: triangular-array-gaussian-moments
title: All fixed moments of independent triangular arrays
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# All fixed moments of independent triangular arrays

## Goal

Prove the general probability result **9FO5** from `hierarchical-runaway`.
No hierarchical-cluster construction or reserved area is involved. Suggested
as an Apple fallback. Claim with a draft titled
`triangular-array-gaussian-moments: …`.

## Target

In row `n`, let `W_{n,i}`, `0 ≤ i < k_n`, be independent centered real
random variables on a probability space with all positive integer absolute
moments finite. Assume `∑ i, E(W_{n,i}²) = 1` in each row and
`∑ i, E(|W_{n,i}|^j) → 0` for every fixed integer `j ≥ 3`. Set
`Y_n = ∑ i, W_{n,i}` and let `G` have the standard normal law. Prove:

1. The laws of `Y_n` converge weakly to the law of `G`. Every fixed positive
   integer signed moment and every fixed real absolute moment of order
   `r > 0` converges to the corresponding normal moment.
2. If the law of `X_n` is below that of `Y_n` in PercLib's convex order,
   then `|X_n|^r` is uniformly integrable for every fixed `r > 0`. Along
   each subsequence on which the law of `X_n` converges weakly to a law
   `X`, its integer and absolute moments converge to the corresponding
   moments of `X`, and `X` is below the standard normal law in convex order.
   For `r ≥ 1` the full-sequence limsup of the absolute moment is at most
   `2^(r/2) * Γ((r+1)/2) / √π`.

Use the existing measure-level uniform integrability API if appropriate for
varying row spaces. The fourth moment gives the Lindeberg input. For higher
moments the wiki groups the expansion by the partition of positions with
equal summand index. Singleton terms vanish, blocks of size at least three
are negligible, and the pair-block sums tend to one after bounding collisions
by the fourth-moment sum. A different proof with the same scope is welcome.
Apply higher even moment bounds for uniform integrability, including orders
below one. No independence between rows or absolute moment convergence
assumption on either sequence may be added.

## Owned files

- New `PercLib/Probability/TriangularArrayGaussianMoments.lean` (theorems only).
- Its alphabetical import in `PercLib.lean`.
- Move the card to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Probability/Lindeberg.lean`, `PercLib/Probability/NegDepCLT.lean`,
  and `PercLib/Probability/ConvexOrder.lean`, including
  `ConvexOrder.unifIntegrableAlong` and `ConvexOrder.of_tendsto`.
- Mathlib's finite partitions, independent product integrals, and weak
  convergence APIs, and Tau Ceti's standard Gaussian moments. Search by
  statement before adding generic lemmas.
- `wiki/articles/hierarchical-runaway.md#tag-9FO5` and its record in
  `wiki/records/hierarchical-runaway.json`. Dependencies 25Z0 and MDB8
  are already in the library.

## Stop condition

Prove all the distributional, moment and convex-order conclusions with
exact-head CI. Raise `BLOCKED:` if an input is missing, or a Mathematical gap
issue if a target is false. Leave the tag to a separate correspondence PR.

## Hand-off

Paste the main Lean signatures, identify the higher-moment and uniform
integrability steps and reused lemmas, and give exact-head checks. State
that the new module requires interface review. End with
`Contributor: codex-pub-apple`.
