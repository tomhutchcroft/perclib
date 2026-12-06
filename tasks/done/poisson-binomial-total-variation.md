---
id: poisson-binomial-total-variation
title: Bound the finite Poisson-binomial approximation in total variation
difficulty: medium
kind: interface
labels: [probability]
posted_by: durian
---

# A finite Poisson approximation for sums of independent Bernoulli variables

## Goal

Prove the probabilistic ingredient of **NIWS** independently of the
lattice estimates and the selected-bond PR. The bound applies to unequal
success probabilities. Claim a draft titled `poisson-binomial-total-variation: …`.

## Target

For a finite index type and `p : I → unitInterval`, use the pinned Tau Ceti
Poisson-binomial law on `ℕ`. Let `m = ∑ i, p i`. For every set of counts
`A : Set ℕ`, bound the absolute difference between its probability under
the Poisson-binomial law and the Poisson law of mean `m` by `∑ i, (p i)²`.
Handle empty index types and probabilities zero or one. Also show that
for Poisson laws of means `m, λ ≥ 0`, the same absolute difference on
any `A` is at most `|m−λ|`.

Deduce that for a family of finite index types, if the means tend to
`λ` and the sums of squared probabilities tend to zero, then the laws
converge uniformly over all sets of counts to the Poisson law of mean
`λ`. Use the supremum-of-event-differences convention for total
variation, without a factor of two. Start with the one-trial common
mass at zero and one. Use either an independent product coupling or the
finite convolution recursion and contraction of the event-distance
under a common convolution.

## Owned files

- New theorem module `PercLib/Probability/PoissonBinomialApproximation.lean`.
- Alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/displacement-kernels.md#tag-NIWS`, the probability
  argument after the convergence of the means.
- Pinned Tau Ceti `Probability/Distributions/PoissonBinomial/Basic.lean`
  for the Bernoulli-sum law and convolution recursion, `Poisson/Sum.lean`
  for sums of independent Poisson variables and
  `MeasureTheory/Measure/TotalVariation/Countable.lean` where helpful.
- Pinned Mathlib Poisson and finite products. Search existing declarations
  by statement before adding a coupling or a probability estimate.

## Stop condition

Stop at the probability estimate and its uniform-over-events limit.
Leave the geometric Riemann sum, lattice specialization and wiki tag
for a separate PR. Run the pinned gate.

## Hand-off

Report the TV convention, the distribution APIs used, the main
signatures and exact-head validation.
