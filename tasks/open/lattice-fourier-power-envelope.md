---
id: lattice-fourier-power-envelope
title: Convert a lattice Fourier envelope to a uniform convolution bound
difficulty: medium
kind: proof-only
labels: [analysis, probability, lattice]
posted_by: durian
---

## Goal

Isolate the integration step of the uniform tilted local bound in
[02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
The same result applies to every tilt for which the two envelope
constants are uniform.

## Target

Let `f : (Fin d → ℤ) → ℂ` be absolutely summable and let
`F k = ‖latticeFourierRadians f k‖` on the radian box `B = [-π, π]^d`.
For every natural `n` and lattice point `x`, prove

```text
‖latticeConvolutionPow f n x‖ ≤ (2π)^(−d) ∫_{B} F(k)^n dk.
```

Assume additionally there is a measurable `U ⊆ B`, a constant `c > 0`
and `0 ≤ ρ < 1` with `F k ≤ exp(−c ∑ i, (k i)^2)` on U and
`F k ≤ ρ` on `B \ U`. For `n ≥ 1` prove

```text
‖latticeConvolutionPow f n x‖ ≤ (2π)^(−d) √(π/(c n))^d + ρ^n.
```

Use the same radian box measure in both statements. The first estimate
also includes `n = 0`. For the second estimate, majorize the near-origin
integral by the full Gaussian integral and the complement by `ρ^n`
times the box volume. Choosing U and establishing either envelope
hypothesis for a family of tilted kernels are separate work.

## Owned files

- New `PercLib/Analysis/LatticeFourier/PowerEnvelope.lean`.
- Its alphabetical root import and this card's verbatim move to `tasks/done/`.

## Allowed inputs

- The Fourier integral bound in [02EB](../../wiki/articles/branching-random-walk.md#tag-02EB).
- `latticeFourierRadians_inversion` and `latticeFourierRadians_convolutionPow`
  in `PercLib/Analysis/LatticeFourier/Basic.lean`.
- The box-kernel precedent `norm_boxStep_convolutionPow_le_symbol_integral`
  and `integral_exp_neg_mul_sum_sq` in
  `PercLib/Analysis/SpreadOutWalk/Green.lean`. Reuse the Gaussian integral.
- Pinned Mathlib's set integral and product-volume APIs.

## Stop condition

Compile the inversion bound and the Gaussian-plus-geometric envelope
bound and run the pinned gate. If splitting the integral blocks, finish
the first estimate and report the exact measure-theory goal. Leave
kernel-specific estimates, tilting, and the local-limit theorem to
separate work.

## Hand-off

Report the measure normalization, the exported signatures, the reuse
search, and the exact-head validation.
