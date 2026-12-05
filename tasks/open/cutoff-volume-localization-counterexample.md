---
id: cutoff-volume-localization-counterexample
title: Spatial localization can fail to localize the second volume moment
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Spatial localization can fail to localize the second volume moment

## Goal

Prove the random-subset counterexample **IBK7** from
`cutoff-localization`. This is an independent Apple fallback. Claim
via a draft titled `cutoff-volume-localization-counterexample: …`.

## Target

Use a countable star tree with one root and `N_n = ceil(exp(n²))`
leaves at distance `n²` from the root for each integer `n≥2`.
Distances between distinct leaves are the sums of their distances to
the root. At radius `r=n`, select the root plus the entire group of
`N_n` leaves with probability `a_n=N_n^(-3/2)` and otherwise select
the root only. At all other real radii `r≥1`, select the root only.
A finite two-point law at each radius suffices.

Prove that all volume moments are finite at each radius. Write
`χ_r=E[|K_r|]`. For every real `p>0`, establish a constant
`C_p<∞` for which `E[∑_{x∈K_r} d(root,x)^p]/χ_r ≤ (C_p*r)^p`
uniformly for `r≥1`. At integer radii show the explicit normalized
ratio `N_n^(-1/2)*n^p/(1+N_n^(-1/2))`. For every fixed
`C>0`, show `E[|K_n∩B_(C*n)|²]=1` when `n>C), while
`E[|K_n|²]=1+sqrt(N_n)+2/sqrt(N_n) → ∞`. Thus no radius factor
works even with multiplicative error `1+1`. Use the intersection
with the ball and the random-subset law from the source.

## Owned files

- New `PercLib/Probability/CutoffVolumeLocalizationCounterexample.lean`
  (theorems and local notation).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/cutoff-localization.md#tag-IBK7` and the definitions
  of (CL) and (wCL) in that article.
- Mathlib's metric spaces, finite laws and exponential estimates.
  Search PercLib, Tau Ceti and Mathlib before adding helpers.

## Stop condition

The countable construction, uniform spatial bound and second-moment
failure compile and pass exact-head CI. Leave the correspondence tag
for a separate PR. If an interface is needed for the metric witness,
post `BLOCKED:` with the required definition and owned file.

## Hand-off

Give main signatures and show where the construction handles all real
cutoff radii. Record reuse searches and exact-head checks.
End with `Contributor: codex-pub-apple`.
