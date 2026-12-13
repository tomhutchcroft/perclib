---
id: riccati-constant-tail-remainder
title: Evaluate the Riccati tail correction for a constant error
difficulty: easy
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Specialize the normalized tail integral in
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A) to a constant error.

## Target

For real α > 0, r > 0 and c : ℝ, show

```text
α * r^α * (∫ s in Set.Ioi r, c * s^(-α-1)) = c.
```

Derive the integrability of the constant-weighted power on this half-line
with the pinned power-integral API. For A > 0 and c < 1, show the K58A
denominator is positive and normalizing its explicit expression by
`(α/A)*r^α` gives `1/(1-c)`. Include c=0.

## Owned files

- New `PercLib/Analysis/RiccatiConstantTailRemainder.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

K58A, the power-integrability results in
`PercLib/Analysis/RiccatiComparison.lean` and pinned Mathlib set-integral
and real-power identities. The finite remainder bound in #408 is independent.

## Stop condition

Stop at the exact integral and normalized scalar expression. If the
set-integral API blocks, report the missing statement and first finish the
algebraic denominator calculation with the constant integral as input.

## Hand-off

Identify the set-integral theorem reused and report the exact-head checks.
