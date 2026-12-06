---
id: power-law-cutoff-volume-moments
title: Volume moments from uniform power-law cutoff tails
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Volume moments from uniform power-law cutoff tails

## Goal

Prove **QT3F** from `cutoff-scaling` for positive integer-valued
random variables with explicit uniform tail inputs. This is an
independent Apple fallback. Claim via a draft titled
`power-law-cutoff-volume-moments: …`.

## Target

Fix `0<a<1` and positive constants `c,C,b`. For real `z≥2`,
let `T_z≥1` be a measurable integer-valued random variable on a
probability space. Assume
`P(T_z≥n)≤C*n^(-a)*exp(-b*n/z)` for all integers `n≥1`, and
`c*n^(-a)≤P(T_z≥n)` for `1≤n≤z`.
For each fixed real `k>a`, prove integrability of `T_z^k` and
positive two-sided bounds of order `z^(k-a)`. The comparison
constants may depend on `a,k,c,C,b` and must be uniform in the
cutoff and the law. Include the consequences
`E[T_z] ≍ z^(1-a)` and `E[T_z²]/E[T_z] ≍ z`.

Prove the exact nonnegative tail-sum identity for `k>0` with
increment `n^k-(n-1)^k` and sum starting at `n=1`. Use a
nonnegative sum first to establish finiteness before rewriting as
a real expectation. The lower comparison may use a block inside
`[1,z]`, and dyadic summation or an integral bound controls the
exponentially decaying tail. Real cutoff radii need no integrality
premise.

## Owned files

- New `PercLib/Probability/PowerLawCutoffVolumeMoments.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/cutoff-scaling.md#tag-QT3F` and its source record.
- `PercLib/Probability/MomentRatioFromTail.lean` and existing tail
  integrals, Mathlib sum-integral interchange and power estimates.
  Search PercLib, Tau Ceti and Mathlib before adding helpers.

## Stop condition

The tail identity, uniform bounds and both consequences compile
and pass exact-head CI. Leave the correspondence tag for a separate
PR. Post `BLOCKED:` with an exact missing input if needed.

## Hand-off

Give the main signatures and constant dependencies. Record reuse
searches and exact-head validation. End with `Contributor: codex-pub-apple`.
