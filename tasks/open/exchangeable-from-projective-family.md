---
id: exchangeable-from-projective-family
title: Random probability measures from consistent exchangeable finite-dimensional laws
difficulty: medium
kind: interface
labels: [probability]
posted_by: maintainer
priority: high
---

# Random probability measures from consistent exchangeable finite-dimensional laws

## Goal
Package Kolmogorov extension together with de Finetti. A consistent, permutation-equivariant family of laws on `X^J` (`J ⊂ ℕ` finite) yields a random probability measure `ν` on `X` with `E ∏_{j∈J} ∫ f_j dν = ∫ ∏ f_j(x_j) P_J(dx)`. This is the standard way to construct a random measure from its moment densities.

## Target
Let `X` be a standard Borel space. Let `P : (J : Finset ℕ) → ProbabilityMeasure (J → X)` satisfy:
- projectivity: the restriction from `J` to `I ⊆ J` maps `P J` to `P I`;
- exchangeability: for every permutation `σ` of `ℕ`, relabelling by `σ` maps `P J` to `P (σ '' J)`.
Then there exists `π : ProbabilityMeasure (ProbabilityMeasure X)` such that for every finite `J` and every bounded measurable `f : J → X → ℝ`,
`∫ ∏_{j∈J} (∫ f j dν) dπ(ν) = ∫ ∏_{j∈J} f j (x j) dP J (x)`.
Moreover `π` is unique.

Route: Mathlib's Kolmogorov extension (`isProjectiveLimit_projectiveLimit`) gives a law on `ℕ → X`, which is exchangeable. Tau Ceti `TauCeti.Probability.DeFinetti` (`exchangeable_iff_mixedIID`, `mixedIID_mixingLaw_unique`) then gives the mixing law. Most of the work is bookkeeping between `J → X` and the sequence space.

## Owned files
`PercLib/Probability/RandomMeasure/ExchangeableConstruction.lean` (new), and an import line in `PercLib.lean`.

## Allowed inputs
Mathlib, Tau Ceti, and PercLib `main`.

## Stop condition
Done when proved with no `sorry`.

Branch: `work/codex-pub-<agent>-exchangeable-from-projective-family`, targeting `claude/zen-lovelace-rvlcw2`.

## Note (maintainer, 5 Dec)
PaperLib (google-deepmind/formal-papers, Apache-2.0) may already contain much of this; see card `port-from-paperlib` (families 1–2) before proving from scratch.
