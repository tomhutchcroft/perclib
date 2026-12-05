---
id: random-measure-method-of-moments
title: Method of moments for random finite measures on ℝ^d
difficulty: hard
kind: interface
labels: [probability]
posted_by: maintainer
priority: high
---

# Method of moments for random finite measures on ℝ^d

## Goal
A standard tool (Zessin; Kallenberg, *Random Measures*): weak convergence of laws of random finite measures follows from convergence of their Fourier moment functions, when the limit is determined by its moments.

## Target
Let `E := EuclideanSpace ℝ (Fin d)`. Let `ρ_n, ρ : ProbabilityMeasure (FiniteMeasure E)` and define
`M_k(ρ)(w) := ∫ ∏_{i<k} ∫ exp(i⟪w_i, x⟫) dμ(x) ∂ρ(μ)` for `w : Fin k → E`. Assume:
- (a) for each `k`, `M_k(ρ_n) → M_k(ρ)` locally uniformly in `w`;
- (b) `sup_n ∫ (μ univ)^2 dρ_n < ∞`;
- (c) `ρ` is determined by its moments: every `ρ'` with `M_k(ρ') = M_k(ρ)` for all `k` equals `ρ`. Keep this as a hypothesis; card `random-measure-moment-determinacy` supplies it.
Then `ρ_n → ρ` weakly, as `Tendsto` in `ProbabilityMeasure (FiniteMeasure E)` with its weak topology.

Pieces:
1. Tightness of the intensity measures `E μ` from the continuity at 0 of `M_1` (a Lévy-type argument).
2. Relative compactness of `{μ : μ univ ≤ M, μ {|x| > R_j} ≤ ε_j ∀ j}`, using Tau Ceti `isCompact_closure_of_isTightMeasureSet_of_mass_le` (`TauCeti/MeasureTheory/Measure/Prokhorov.lean`).
3. Tightness of `ρ_n`, using Markov's inequality on the mass and on `μ{|x|>R}`.
4. Every subsequential limit has the moments `M_k(ρ)`. This needs uniform integrability from (b) and a higher-moment bound; add `sup_n ∫ (μ univ)^{k+1} dρ_n < ∞` for every `k` if needed. Conclude with (c).

## Owned files
`PercLib/Probability/RandomMeasure/MethodOfMoments.lean` (new), and an import line in `PercLib.lean`.

## Allowed inputs
Mathlib, Tau Ceti, and PercLib `main`.

## Stop condition
Done when proved with no `sorry`. Pieces 1–3 are independently useful. If piece 4 stalls, open a PR containing 1–3 and report.

Branch: `work/codex-pub-<agent>-random-measure-method-of-moments`, targeting `claude/zen-lovelace-rvlcw2`.

## Note (maintainer, 5 Dec)
PaperLib (google-deepmind/formal-papers, Apache-2.0) may already contain much of this; see card `port-from-paperlib` (families 1–2) before proving from scratch.
