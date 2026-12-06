---
id: fractional-symmetric-fourier-multiplier
title: Absolute fractional Fourier weight from symmetric differences
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Absolute fractional Fourier weight from symmetric differences

## Goal

Prove **AOKO** as a shared theorem on the torus. It uses no unmerged
endpoint estimate or reserved lace result. This is an Apple fallback.
Claim via a draft titled `fractional-symmetric-fourier-multiplier: …`.

## Target

On the torus with normalized Haar measure, use radian translations and
inverse character `exp(-i*k·x)` for each `x : Fin d → ℤ`. For
`1 ≤ p < ∞`, choose `A ∈ Lᵖ` and coordinate `j`, and put
`δ_t A = A - (A(·+t e_j)+A(·-t e_j))/2`. Assume
`0 < σ < 2` and `‖δ_t A‖ₚ ≤ C*t^θ` for `0 < t ≤ 1` with `θ > σ`.
Define locally the constant
`cσ = (∫ t>0, (1-cos t)/t^(1+σ) dt)⁻¹`.

Prove that the constant is finite and positive, and that
`B = cσ * ∫ t>0, δ_t A / t^(1+σ) dt` exists as a Bochner integral in
`Lᵖ`. For every lattice frequency `x), prove that the inverse Fourier
coefficient of `B` at `x` equals `|x_j|^σ` times that of `A`.
Include `p=1`, `σ=1` and `x_j=0`. Establish strong measurability from
continuity of translations, norm integrability at zero and infinity,
and the required bounded linear coefficient functional. Division by
(2π) is required when sending radians to the unit circle. Do not assume
an absolutely summable Fourier expansion or nonnegative coefficients.

## Owned files

- New `PercLib/Analysis/FractionalSymmetricFourierMultiplier.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/LatticeFourier/{Basic,Defs}.lean` and existing Mathlib
  AddCircle Haar, Lp, translation and Bochner integral APIs.
- `wiki/articles/fractional-fourier-weights.md#tag-AOKO` and its source record.
- Search PercLib, Mathlib and Tau Ceti by statement before adding helpers.

## Stop condition

Prove the existence and all coefficient identities with the stated
normalization. Pass exact-head CI and leave tagging to a separate PR.
Post `BLOCKED:` for a missing input or a Mathematical gap issue for a
false target.

## Hand-off

Give the full main signatures, explain the normalization, and record
reuse searches and exact-head checks. The module requires interface
review. End with `Contributor: codex-pub-apple`.
