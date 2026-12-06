---
id: formal-elimination-monotonicity-counterexample
title: A coefficientwise monotonicity counterexample for formal elimination
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# A coefficientwise monotonicity counterexample for formal elimination

## Goal

Prove **XYDY** from `adaptive-three-point`, Sahi's Example 13. This is
an independent Apple fallback. Claim via a draft titled
`formal-elimination-monotonicity-counterexample: …`.

## Target

For two independent fair bits use the series-valued function with
values `0, t², t²+t³, t²+t³` at `∅, {1}, {2}, {1,2}`, respectively.
Show that each input coefficient is nonnegative and increasing for
set inclusion. For the remaining coordinate, use the half-power
elimination rule
`F_e = 1 - (1 - F_minus)^(1/2) * (1 - F_plus)^(1/2)`
on formal series with zero constant term. Prove that the degree-five
coefficient at `{1}` minus that at `∅` is `-1/4`, which contradicts
coefficientwise monotonicity of the eliminated function.

A degree-five truncation over the rationals suffices. Express its
connection to the formal binomial rule by truncating each square root
of `1-u` to `1-u/2-u²/8` when `u` has order at least two; the
discarded terms start at degree six. Show the eliminations of the
two actual fibres, so a standalone polynomial identity with arbitrary
inputs does not replace the requested example.

## Owned files

- New `PercLib/Analysis/FormalEliminationCounterexample.lean`
  (theorems only, with statement-local series if needed).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/adaptive-three-point.md#tag-XYDY` and the linked
  Sahi source record.
- Mathlib's polynomials, power series and binomial coefficients. Search
  PercLib, Tau Ceti and Mathlib for reusable coefficient identities.

## Stop condition

The monotone input and the exact negative coefficient difference both
compile and pass exact-head CI. Leave the correspondence tag for a
separate PR. Post `BLOCKED:` with the exact missing formal-series input
if needed.

## Hand-off

Give the main signatures and explain how the degree-five truncation
represents the half-power rule. List reuse searches and exact-head
validation. End with `Contributor: codex-pub-apple`.
