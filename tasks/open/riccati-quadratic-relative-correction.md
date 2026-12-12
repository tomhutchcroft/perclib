---
id: riccati-quadratic-relative-correction
title: Transfer the quadratic correction through the Riccati denominator
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Give the next scalar correction from the exact normalized quotient
in [K58A](../../wiki/articles/marginal-ode.md#tag-K58A).

## Target

For real functions z, q on the real radius and a real L, suppose
`z(r) → 0` and `q(r)*(z(r))^2 → L` at positive infinity.
Using the eventual identity

```text
1/(1-z(r)) - 1 - z(r) = (z(r))^2/(1-z(r)),
```

prove `q(r)*(1/(1-z(r))-1-z(r)) → L`. Then specialize
to q(r) = r^(2*δ) and eventual z(r) = k*r^(-δ), for δ > 0 and real k,
to obtain the limit k². Include k = 0 and negative k.
The source relative profile is 1/(1-z).

## Owned files

- New `PercLib/Analysis/RiccatiQuadraticRelativeCorrection.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

K58A and pinned Mathlib field, filter and power lemmas. The scalar
assumptions make this independent of the first-order draft and of the
integral calculations.

## Stop condition

Stop at the two scalar limits. If real-power normalization blocks,
report the exact missing identity and finish the general limit first.

## Hand-off

Report the exact remainder identity and the limit lemmas reused.
