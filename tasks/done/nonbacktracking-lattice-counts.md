---
id: nonbacktracking-lattice-counts
title: Non-backtracking lattice path recurrence and absolute series
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Non-backtracking lattice path recurrence and absolute series

## Goal

Prove **0MK8** from `nonbacktracking-walk`. This is a shared counting
prerequisite and does not touch the critical Fourier or lace results.
This is an Apple fallback. Claim via a draft titled
`nonbacktracking-lattice-counts: …`.

## Target

For `d ≥ 1), let the oriented steps on `Fin d → ℤ` be the `q=2d` signed
unit coordinate vectors, and let `P` be their indicator adjacency
kernel. Write `b_n(x)` for the number of oriented length-`n` words
starting at zero, ending at `x` and never immediately reversing. Count
the empty word at zero and allow longer returns and repeated vertices.
Use an existing walk representation or a finite count on direction
words with an inline endpoint sum. Prove

```text
b₀ = δ₀
b₁ = P
b₂ = P*P - q δ₀
b_n = P*b_(n-1) - (q-1) b_(n-2)   for n ≥ 3
∑' x, b_n(x) = q*(q-1)^(n-1)      for n ≥ 1.
```

Use an additive identity over natural counts or cast before subtracting.
For complex `z` with `|z| < 1/(q-1)`, prove absolute convergence in
`ℓ¹` of `∑_n z^n b_n` and the identity
`∑_(n,x) |z|^n b_n(x) = (1+|z|)/(1-(q-1)|z|)`.
Include `d=1` and `z=0`. The deletion of an initial reversal has `q`
possible first directions when the remaining word is empty, and
`q-1` when it has a first direction. The task stops at the count and
absolute series, before any Fourier resolvent.

## Owned files

- New `PercLib/Analysis/NonbacktrackingLatticeCounts.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/DiscreteConvolution.lean` and
  `PercLib/Analysis/LatticeFourier/Defs.lean` for convolution conventions.
- Mathlib finite counting, lattices, geometric series and absolute
  summability. Search PercLib, Mathlib and Tau Ceti by statement.
- `wiki/articles/nonbacktracking-walk.md#tag-0MK8` and its source record.

## Stop condition

The recurrence, total counts, and absolute series compile and pass
exact-head CI. Post `BLOCKED:` for a missing input or a Mathematical gap
issue for a false target. Keep the correspondence tag for a separate PR.

## Hand-off

Paste full main signatures and describe the direction-word bijection,
the order-two boundary and the summation domain. Record reuse searches and
exact-head checks. The new theorem module requires interface review.
End with `Contributor: codex-pub-apple`.
