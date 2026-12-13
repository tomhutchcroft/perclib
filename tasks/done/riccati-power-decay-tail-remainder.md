---
id: riccati-power-decay-tail-remainder
title: Evaluate the Riccati tail correction for a power-decaying error
difficulty: easy
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Evaluate the normalized tail integral in
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A) for an explicit
power-decaying error.

## Target

For real α, δ, r > 0 and real c, take `h(s) = c*s^(-δ)`. Show
that the weighted integrand is integrable on Ioi r and that

```text
α * r^α * (∫ s in Set.Ioi r, (c*s^(-δ))*s^(-α-1))
  = (α/(α+δ)) * c * r^(-δ).
```

Keeping α, δ and c fixed, deduce that the normalized integral tends to
zero as r tends to positive infinity. Include c = 0. The task ends at the
normalized tail and does not require a differential equation.

## Owned files

- New `PercLib/Analysis/RiccatiPowerDecayTailRemainder.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

K58A and the pinned Mathlib power-integral, real-power and filter APIs.
Check `PercLib/Analysis/RiccatiComparison.lean` for reuse. This calculation
is independent of the constant-tail and tail-order cards.

## Stop condition

Stop at the explicit integral and its limit. If the integral API blocks,
report the exact missing statement and finish the pointwise power
identity and the decay of the displayed scalar independently.

## Hand-off

Report the power integral and limit lemmas reused and exact-head checks.
