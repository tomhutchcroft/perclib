---
id: riccati-relative-correction-limit
title: Transfer a leading error coefficient through the Riccati denominator
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Extract a first-order scalar correction from the exact
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A) quotient.

## Target

For real functions z, q on the real radius and real L, assume
`z(r) → 0` and `q(r)*z(r) → L` at positive infinity. Show
`1-z(r) > 0` eventually and prove

```text
q(r) * (1/(1-z(r)) - 1) → L.
```

Then give the specialization where q(r) = r^δ for δ > 0 and
z(r) = k*r^(-δ) eventually for a real k, obtaining L = k. Include
k = 0 and negative k. In the source expression f/P is 1/(1-z), so
this is the first-order correction to the relative profile.

## Owned files

- New `PercLib/Analysis/RiccatiRelativeCorrectionLimit.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The K58A scalar denominator and pinned Mathlib ordered-field, filter
and real-power lemmas. This starts from the scalar assumptions and needs
neither the power-decay integral draft nor a differential equation.

## Stop condition

Stop at the two scalar limits. If the power specialization blocks,
post the missing identity and finish the general limit independently.

## Hand-off

Report the eventual quotient identity and limit lemmas reused and
exact-head checks.
