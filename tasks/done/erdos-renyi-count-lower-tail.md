---
id: erdos-renyi-count-lower-tail
title: Bound the lower tail of a positive-mean count by Chebyshev
difficulty: easy
kind: proof-only
labels: [probability]
posted_by: durian
---

## Goal

Formalize the scalar Chebyshev step in the [left-tail argument for
CJ8R](../../wiki/articles/finite-subcritical-clusters.md#tag-CJ8R), where
a finite tree-component count Z has variance at most its mean.

## Target

Let X be a real square-integrable random variable on a probability space
with mean m. For each real r < m, show that the probability of X < r is at
most variance(X)/(m-r)^2. Use the event inclusion into the absolute-deviation
event at threshold m-r. When m > 0, variance(X) ≤ m and m ≥ 2*r, deduce
that the probability is at most 4/m. The result must allow equality in
m ≥ 2*r. This formalizes the estimate prior to the tree-count substitution.

## Owned files

- New `PercLib/Probability/CountLowerTailChebyshev.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The source left-tail calculation and pinned Chebyshev and real-valued
measure monotonicity lemmas. Search by statement before adding the general
inequality. The Erdős–Rényi zero-count PR is independent.

## Stop condition

Stop at the lower-tail inequalities. If the measure API blocks, report
the precise lemma and finish the real inequality
`m/(m-r)^2 ≤ 4/m` separately under the stated hypotheses.

## Hand-off

Identify the Chebyshev statement reused and report the exact-head checks.
