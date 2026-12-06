---
id: paperlib-characteristic-function-approximation
title: Transfer convergence in distribution through characteristic-function approximation
difficulty: medium
kind: interface
labels: [probability]
priority: high
posted_by: durian
---

# Two-limit convergence in distribution

## Goal

Port the reusable part of the PaperLib characteristic-function approximation toolkit for variables that can live on different probability spaces at different indices. This is the characteristic-function and mean-square form of the converging-together argument in Billingsley, *Convergence of Probability Measures*, Theorem 3.2.

## Target

Use a finite-dimensional real inner product space with its Borel σ-algebra. For each index `n`, let `Y n` and `X j n` be a.e. measurable random variables on the same probability space at `n`. Assume that for every fixed `j`, `X j n` converges in distribution to `Z j` along the inner filter, and that `Z j` converges in distribution to `Z₀` along the outer filter. The variables `Z j` may likewise be defined on different probability spaces, with all laws on the same inner product space. As in the pinned source, the inner filter is countably generated and the outer filter is nontrivial.

Prove convergence in distribution of `Y n` to `Z₀` under either of these two hypotheses, in separate theorems.

- For every frequency, the inner limsup of the norm of the difference of the characteristic functions of `Y n` and `X j n` tends to zero along the outer filter.
- Eventually along the outer filter, `Y n - X j n` eventually belongs to `L²` along the inner filter, the mean-square errors are eventually bounded above there, and their inner limsup tends to zero along the outer filter.

First isolate the characteristic-function result at a fixed frequency. For the mean-square variant, establish or reuse the Lipschitz estimate with error at most the frequency norm times the square root of the mean-square difference. Keep the order of the outer and inner limits as stated and handle the bottom inner filter.

## Owned files

- New `PercLib/Probability/CharFunApproximation.lean`.
- Alphabetical root import, this card's move to `tasks/done/` and one source entry in `NOTICE`.

## Allowed inputs

- `PaperLib/Probability/CharFunApproximation.lean` at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, especially `tendsto_charFun_of_doubleLimit`, `tendstoInDistribution_of_charFun_approx` and `tendstoInDistribution_of_integral_sq_doubleLimit`.
- Pinned Mathlib's Lévy continuity and convergence in distribution APIs. Search by statement first, and adapt only the missing helpers. Neither the Rademacher series nor the parametric Gaussian results are prerequisites.

## Stop condition

Stop with the two untagged convergence results and the full pinned gate. If the filter-general Lévy step blocks, record the exact missing lemma and finish the independent characteristic-function limit and perturbation estimates.

## Hand-off

Record exact signatures, reuse and upstream comparisons, transitive axiom checks, and the exact gate result. Add the pinned PaperLib attribution in the module header and NOTICE.
