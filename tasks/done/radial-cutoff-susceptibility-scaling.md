---
id: radial-cutoff-susceptibility-scaling
title: Susceptibility scaling from radial exponential cutoff bounds
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Susceptibility scaling from radial exponential cutoff bounds

## Goal

Prove the lattice summation theorem **CAV9** from `cutoff-scaling`.
This is a standalone analysis task with explicit input bounds, and
an independent Apple fallback. Claim via a draft titled
`radial-cutoff-susceptibility-scaling: …`.

## Target

For `d≥1`, `2-d≤η<2`, and real `ξ≥2`, let the nonnegative kernel
`τ_ξ` on `Fin d → ℤ` have `τ_ξ(0)=1`. Use the supremum norm and
suppose fixed positive constants `c,C,b` give the following estimates
with `r=‖x‖∞`:

- `τ_ξ(x)≤C*r^(-d+2-η)*exp(-b*r/ξ)` for every nonzero `x`.
- `τ_ξ(x)≥c*r^(-d+2-η)` for `1≤r≤ξ`.

Prove that the nonnegative lattice sum is finite and bounded above
and below by positive multiples of `ξ^(2-η)`, uniformly in `ξ` and
in the kernel with those input constants. Derive the comparison with
`ε^(-(2-η)*ν)` if `ξ(ε) ≍ ε^(-ν)` and `ξ(ε)≥2` eventually
as positive `ε → 0`. Use real powers and a sum convention that
establishes convergence. The exact shell cardinality is
`(2*r+1)^d-(2*r-1)^d` for positive integer `r`; retain the root
term and handle `d=1`. Real cutoff radii need no integrality premise.

## Owned files

- New `PercLib/Analysis/RadialCutoffSusceptibility.lean` (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/cutoff-scaling.md#tag-CAV9` and its source record.
- Existing integer lattice box counting, and Mathlib real powers,
  power sums and exponential tails. Search PercLib, Tau Ceti and
  Mathlib first. No model-specific cutoff estimates are needed.

## Stop condition

The uniform comparison and the exponent corollary compile and pass
exact-head CI. Leave the correspondence tag for a separate PR.
Post `BLOCKED:` with an exact missing input if needed.

## Hand-off

Give the main signatures, uniform constant dependencies and the
argument for the tail sum. List reuse searches and exact-head
validation. End with `Contributor: codex-pub-apple`.
