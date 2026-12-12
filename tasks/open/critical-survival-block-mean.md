---
id: critical-survival-block-mean
title: Compute the finite generation-block mean conditional on survival
difficulty: medium
kind: proof-only
labels: [probability]
posted_by: durian
---

## Goal

Prove the finite conditional-mean calculation in
[4AVL](../../wiki/articles/size-biased-laws.md#tag-4AVL) using the
first-moment and absorbing-extinction premises from its proof.

## Target

On a probability space, take integrable nonnegative real population
variables Zₙ with mean one for every natural n. For natural indices
r ≤ a ≤ b, suppose Zₙ vanishes almost everywhere on {Zᵣ = 0} for n ≥ r.
Write S = {Zᵣ > 0} and Q = μ.real S. Use measurable representatives for
the survival event, or assume its measurability explicitly.

Show Q > 0 and that the integral of the sum of Zₙ over the closed
integer interval a,…,b, restricted to S and divided by Q, is
`((b - a + 1 : ℕ) : ℝ) / Q`. Deduce the value r/Q on the block r+1,…,2r
for r ≥ 1. The single-generation case a=b is included.

## Owned files

- New `PercLib/Probability/CriticalSurvivalBlockMean.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

4AVL and pinned Mathlib finite sums, integrability, integrals on a measurable
set and real-valued probability. Establish the restricted integral identity
for one generation before summing. Search for an existing lemma by type.

## Stop condition

Stop at the untagged expectation formula. Construction of the branching
process and survival asymptotics are separate.

## Hand-off

Report the indicator or restricted-integral API reused, the positivity of
Q and the exact-head gate.
