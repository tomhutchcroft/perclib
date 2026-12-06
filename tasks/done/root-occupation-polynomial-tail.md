---
id: root-occupation-polynomial-tail
title: Polynomial tail transfer to root occupation
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Polynomial tail transfer to root occupation

## Goal

Prove wiki assertion **6UKZ** from `iic-random-walk`. This is a general
probability result, independent of the IIC construction and the reserved lace
and planar areas. Suggested as an Apple fallback after current assignments.
Claim by a draft PR titled `root-occupation-polynomial-tail: …`.

## Target

Let `μ` be a probability law on environments. Conditional on an environment,
let `Z` be a time-homogeneous Markov chain on a countable discrete measurable
state space, started at a fixed root `o`. Use a measurable family of path laws
with the finite-dimensional cylinder formula from `RootVisitTails.lean` almost
everywhere. For fixed `n ≥ 0`, let `u_k` be the conditional return probability
at time `k`, `U = ∑ k ∈ range (n+1), u_k`, and `ℓ` the number of root visits
at times `0, …, n`. For `α > 1` and deterministic `b_k ≥ 0`, assume
`μ {u_k > s} ≤ min 1 ((b_k/s)^α)` for every `s > 0` and `k ≤ n`.
Write `B = ∑ k ∈ range (n+1), b_k` and `K = α/(α-1)`. For every `t > 0`, prove

- `μ {U > t} ≤ min 1 ((K*B/t)^α)`.
- The probability of `ℓ > t` averaged over environments is at most
  `min 1 (2 * Real.Gamma (α+1) * (2*K*B/t)^α)`.

Use real probabilities and positive-real powers. Give the first bound as a
standalone finite-sum theorem for nonnegative measurable random variables
on a probability space. Include arbitrary dependence, zero scales, null
level events, noninteger `α`, and `n = 0`. For the second bound, derive
`U ≥ 1` almost surely from the initial root and use the existing fixed-chain
exponential-moment theorem at `θ = 1/2`. Averaging a measurable probability
kernel is sufficient. A separate reusable comparison lemma may assume the
conditional exponential tail, but the final result must derive it for the
chains above. Do not add recurrence, reversibility, or independence hypotheses.

## Owned files

- New `PercLib/Probability/RootOccupationPolynomialTail.lean` (theorems only).
- Its alphabetical import in `PercLib.lean`.
- Move this task file to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Probability/RootVisitTails.lean`, especially
  `integral_exp_visitCount_le` and `one_le_sum_measureReal`.
- `PercLib/Probability/LayerCake.lean` and Mathlib's layer-cake, Markov kernel,
  Gamma integral, and positive substitution APIs.
- `wiki/articles/iic-random-walk.md#tag-6UKZ`, and its proof-use entry in
  `wiki/records/iic-random-walk.json`. Reuse the existing Y2C3 theorems
  directly. Search PercLib, pinned Mathlib and Tau Ceti by statement.

## Stop condition

Both bounds compile with the stated constants and required exact-head CI.
Keep the analytical proof reusable. If an input is missing, post `BLOCKED:`;
if the target is false, open a Mathematical gap issue. Leave tagging to a
separate correspondence PR.

## Hand-off

Paste both full signatures, identify the reused fixed-chain theorem, list
searches, and give exact-head check results. State that the new theorem module
requires interface review. End with `Contributor: codex-pub-apple`.
