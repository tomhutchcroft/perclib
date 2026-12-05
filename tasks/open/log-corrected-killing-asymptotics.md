---
id: log-corrected-killing-asymptotics
title: Killing asymptotics at logarithmic diagram boundaries
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Killing asymptotics at logarithmic diagram boundaries

## Goal

Prove **S4WN** for a fixed symmetric lattice walk, a shared Fourier
resolvent calculation independent of any critical lace result. This is an
Apple fallback. Claim via a draft titled
`log-corrected-killing-asymptotics: …`.

## Target

Let `p` be a symmetric probability mass function on `ℤ^d` whose support
generates the lattice, with radian symbol `p̂` and `q(k)=1-p̂(k)`.
Assume, uniformly as `k → 0` off zero,
`q(k) ∼ v*|k|^α*(log(1/|k|))^β` with `v>0), `0<α≤2`, `β:ℝ`.
Fix a positive natural `s` with `d=α*s`. For `0≤λ≤1` use
`G_λ=∑_{n≥0} λ^n p^{*n}`, `D_s(λ)=(G_λ^{*s})(0)`,
`γ=β*s`, `E=log(1/(1-λ))`, and
`A=|S^(d-1)|/((2π)^d*v^s)`, where sphere area may be given by
`2*π^(d/2)/Γ(d/2)`. As `λ` tends to one from below, prove:

- If `γ<1`, `D_s(λ) ∼ A*α^(γ-1)/(1-γ)*E^(1-γ)`.
- If `γ=1`, `D_s(λ) ∼ A*log E`.
- If `γ>1`, `D_s(1)-D_s(λ) ∼ A*α^(γ-1)/(γ-1)*E^(1-γ)`.

The critical diagram is finite exactly when `γ>1`. Use extended
nonnegative spatial sums at `λ=1` and real values for the finite
deficit. The finite-killing Fourier identity uses normalized Haar;
when passing to criticality, separate the negative-symbol set if
needed. The radial model can be truncated at the scale solving
`v*r^α*(log(1/r))^β = (1-λ)/λ`. Transfer the equivalent-symbol result
by comparison of the integrals or deficits. Include walks without
holding and do not require `p̂≥0`.

## Owned files

- New `PercLib/Analysis/LogCorrectedKillingAsymptotics.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/LatticeFourier/{Basic,Defs}.lean`,
  `DiscreteConvolution.lean`, and existing killed Fourier and radial
  integral tools. Search PercLib, Mathlib and Tau Ceti before adding helpers.
- `wiki/articles/branching-random-walk.md#tag-S4WN` and its source record.

## Stop condition

Prove the three exact leading constants and the finiteness criterion,
then pass exact-head CI. Post `BLOCKED:` for missing inputs or a
Mathematical gap issue for a false target. Keep tagging separate.

## Hand-off

Paste the main signatures, give the Fourier and sphere normalizations,
and record reuse searches and exact-head checks. The module requires
interface review. End with `Contributor: codex-pub-apple`.
