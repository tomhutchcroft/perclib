---
id: lattice-tilted-convolution-powers
title: Transfer lattice convolution powers under an exponential tilt
difficulty: medium
kind: proof-only
labels: [analysis, probability, lattice]
posted_by: durian
---

## Goal

Prove the exact convolution identity used before the Gaussian spatial
bound in [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
This step can start independently of normalization and Fourier estimates.

## Target

For `p q : (Fin d → ℤ) → ℝ`, a tilt `λ : Fin d → ℝ`, and a real
`M > 0`, assume pointwise that
`q z = p z * Real.exp (∑ i, λ i * (z i : ℝ)) / M`.
Using the existing complex-valued `latticeConvolutionPow` with the
entrywise real-to-complex casts of p and q, prove for every natural n
and lattice point x that

```text
p^{*n}(x) = (exp(−λ · x) M^n) q^{*n}(x).
```

The real factor is cast into ℂ. Include n = 0, when the convolution
power is unit mass at the origin. Use the stated pointwise change
of weights and positive M directly, so consumers can apply the
theorem to the finite normalized tilt without depending on its API.
If absolute summability is needed for the proof, derive it from
finite support of p and the pointwise formula, or reuse existing
convolution-power summability as appropriate.

First expand one successor step. The dot products at y and x − y
add to the dot product at x, so the exponential factors combine
to a scalar independent of the summation variable. If the casts
block the induction, isolate that one-step identity locally and
report the exact remaining cast or infinite-sum lemma.

## Owned files

- New `PercLib/Analysis/LatticeTiltedConvolutionPowers.lean`.
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

- The displayed convolution identity in [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
- `PercLib/Analysis/LatticeFourier/Defs.lean` and the convolution-power
  lemmas in `PercLib/Analysis/LatticeFourier/Basic.lean`.
- Pinned Mathlib finite sums, `Real.exp_add`, and scalar multiplication
  of infinite sums.

## Stop condition

Compile the transfer identity and run the pinned gate. Leave the
normalizing mass and support results to their existing task, and
leave Fourier bounds and the Gaussian estimate to separate work.

## Hand-off

Report the exact signature, how it handles n = 0, the reuse search
and the exact-head validation.
