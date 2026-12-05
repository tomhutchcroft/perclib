---
id: integrated-fourier-differences
title: Integrated Fourier differences at the absolute moment order
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Integrated Fourier differences at the absolute moment order

## Goal

Prove wiki assertion **2SC4** as a shared Fourier lemma, independent of
percolation and the reserved lace estimates. This is an Apple fallback.
Claim via a draft titled `integrated-fourier-differences: …`.

## Target

Let `a : (Fin d → ℤ) → ℂ`, choose a coordinate `j`, and let `m` be a natural
derivative order. Use the positive-sign lattice Fourier transform in radians,
with a periodic lift to real coordinates. Write `F = ∂_j^m â`. For
`ν = 1`, let `ω(t) = sup_k |F(k+t e_j)-F(k)|`. For `ν = 2`, let
`ω(t) = sup_k |F(k)-(F(k+t e_j)+F(k-t e_j))/2|`. For each `ν ∈ {1,2}`
and `0 < σ < ν`, assume absolute summability of
`(1 + |x_j|^(m+σ)) * |a(x)|`. Prove that the integrated modulus is finite and

```text
∫ t > 0, ω(t) / t^(1+σ) dt
  ≤ 2 * (1/σ + 1/(ν-σ)) * ∑' x, |x_j|^(m+σ) * |a(x)|.
```

Use the actual coordinate derivative or prove its equality to the
absolutely convergent differentiated series before applying the bound.
Include `m = 0`, zero coordinate frequencies and arbitrary complex
coefficients. Establish measurability of the modulus and finiteness of
the integral. An equivalent extended nonnegative integral bound is
acceptable if finiteness and the real comparison are explicit. The
elementary multiplier bound is `2 * min 1 ((t*|x_j|)^ν)`. Split the weight integral at `1/|x_j|`
for nonzero coordinates and use Tonelli. No higher moment is assumed.

## Owned files

- New `PercLib/Analysis/IntegratedFourierDifferences.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/LatticeFourier/{Basic,Defs}.lean` and existing
  Mathlib termwise differentiation, trigonometric and integration APIs.
- `wiki/articles/fractional-fourier-weights.md#tag-2SC4` and its source record.
- Search PercLib, Mathlib and Tau Ceti by statement before adding helpers.

## Stop condition

Both differences satisfy the exact bound, and exact-head CI passes.
Post `BLOCKED:` for missing inputs or a Mathematical gap issue for a
false target. Leave tagging to a separate correspondence PR.

## Hand-off

Paste the main Lean signatures, explain the Fourier normalization and
measurability, list reuse searches and give exact-head checks. The new
module requires interface review. End with `Contributor: codex-pub-apple`.
