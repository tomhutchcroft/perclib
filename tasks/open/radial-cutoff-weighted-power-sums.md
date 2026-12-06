---
id: radial-cutoff-weighted-power-sums
title: Bound the weighted power sums of a rapidly decaying lattice kernel
difficulty: medium
kind: proof-only
labels: [analysis, lattice, multipoint]
posted_by: durian
---

# Bound weighted power sums of a rapidly decaying lattice kernel

## Goal

Prove the radial shell estimates used in the proof of **1EWL**. This part
uses only the two-point bound and can be started before the multipoint
comparison is formalized.

## Target

Fix a positive integer dimension `d`, real numbers `0 < α ≤ d`, `0 < η ≤ 1`,
`C > 0`, and a nonincreasing function `h : ℝ → ℝ` on positive arguments
with `0 < h(s) ≤ 1` for `s > 0`. Assume that for each real `N > 0` there
exists a finite `B_N > 0` with `s^N h(s) ≤ B_N` for all `s ≥ 1`.
Use the maximum norm on `Fin d → ℤ`. For each real `r ≥ 1` and kernel
`τ : (Fin d → ℤ) → ℝ` with values in `[0,1]`, assume

`τ(x) ≤ C * ‖x‖^(-d+α) * h(‖x‖/r)` for `x ≠ 0`.

Put `β = d - η*(d-α)`. Prove that both real-valued functions
`x ↦ τ(x)^η` and `x ↦ ‖x‖^2 * τ(x)^η` are summable, and that their sums
are at most `C₀ * r^β` and `C₂ * r^(β+2)`, respectively. Choose positive
finite `C₀,C₂` after the fixed inputs and before `r` and `τ`. Include
`α = d`, `η = 1`, zero values of `τ`, and the origin. These are upper
bounds, so the value at the origin can be any number in `[0,1]`.

Start with exact lattice shells and bound the number of lattice points
at norm `n ≥ 1` by a dimension-dependent constant times `n^(d-1)`.
Separate the origin, the shells through `r`, and the shells beyond `r`.
For the last part choose `N > (β+2)/η` before summing. Establish
summability as well as the upper bounds so that the real infinite sums
cannot hide divergence.

## Owned files

New `PercLib/Analysis/RadialCutoffWeightedPowerSums.lean`, its alphabetical
aggregate import and the verbatim task-card move.

## Allowed inputs

[1EWL](../../wiki/articles/multipoint-trees.md#tag-1EWL),
`PercLib/Analysis/LatticePowerSums.lean`,
`PercLib/Analysis/RadialCutoffSusceptibility.lean`, pinned Mathlib and Tau Ceti.
Reuse the existing shell cardinality calculation and search the library
for shell and real-power summation bounds before adding helpers.

## Stop condition

Prove the two summability statements and uniform bounds and run the
module build with `--wfail`. Leave the three-part inequality and the
cluster-moment comparison to their own work. If the tail sum blocks,
name the exact missing lemma and complete the origin and inner-shell
bounds independently.

## Hand-off

Claim in a draft PR. Give the exported statements, the quantifier order,
the results of the reuse search and the exact-head pinned gate and axiom log.
