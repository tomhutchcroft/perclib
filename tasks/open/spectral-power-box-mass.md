---
id: spectral-power-box-mass
title: Positive spectral singularity and lattice box mass
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Positive spectral singularity and lattice box mass

## Goal

Prove wiki assertion **44EA** as a shared Fourier estimate with an
explicit spectral-density premise. This is an independent Apple fallback.
Claim via a draft titled `spectral-power-box-mass: …`.

## Target

For `d ≥ 1` use the torus of radian period `2π` with normalized Haar
measure. Suppose `ρ ≥ 0` is integrable and its inverse Fourier coefficients
`a(x) = ∫ exp(-i*k·x) ρ(k) dk/(2π)^d` are real and nonnegative for every
`x : Fin d → ℤ`. Let `A(R) = ∑_{‖x‖∞≤R} a(x)` for real `R ≥ 1`.
For `0 < α < d` prove both implications:

1. If `ρ(k)` is bounded above and below almost everywhere by positive
   constants times `|k|^(-α)` near zero, then `A(R)` is bounded
   above and below by positive constants times `R^α` for large `R`.
2. If for every sufficiently small `ε>0`, the almost-everywhere bounds
   near zero have exponents `-α+ε` and `-α-ε`, allowing positive
   constants depending on `ε`, then `A(R)=R^(α+o(1))`. State the
   latter via two-sided eventual bounds for every positive exponent
   error, or the equivalent logarithmic limit with eventual positivity.

Use an actual coefficient identity, not a formal Fourier series. The wiki
route is the Gaussian smoothed spatial sum, its periodized Gaussian
Fourier representation, and a dyadic tail estimate transferring the
smooth estimate to boxes using `a ≥ 0`. Include the logarithmic case
with a growing cutoff, or give an equivalent proof.

## Owned files

- New `PercLib/Analysis/SpectralPowerBoxMass.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/LatticeFourier/{Basic,Defs}.lean`, existing lattice
  shell estimates and Mathlib or Tau Ceti Gaussian Fourier results.
- `wiki/articles/two-point-averages.md#tag-44EA` and its source record.
- Search PercLib, Mathlib and Tau Ceti before adding helpers.

## Stop condition

Both implications compile and pass exact-head CI. Post `BLOCKED:`
for missing inputs or a Mathematical gap issue for a false target.
Keep tagging for a separate PR.

## Hand-off

Give the Lean signatures, normalized torus conventions, reuse searches
and exact-head checks. The new module requires interface review.
End with `Contributor: codex-pub-apple`.
