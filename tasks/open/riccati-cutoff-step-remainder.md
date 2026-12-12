---
id: riccati-cutoff-step-remainder
title: Evaluate the Riccati tail remainder for a step error
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Evaluate the normalized weighted tail in
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A) when the error is zero
before a cutoff and constant beyond it.

## Target

For positive real α, r and R and any real c, take
`h(s) = if R < s then c else 0`. Prove that
`s ↦ h(s) * s^(-α-1)` is integrable on Ioi r and show

```text
α * r^α * (∫ s in Set.Ioi r, h(s) * s^(-α-1))
  = c * (r / max r R)^α.
```

In particular the remainder equals c for r ≥ R, and equals
`c * (r/R)^α` for r ≤ R. Include r = R and c = 0.

## Owned files

- New `PercLib/Analysis/RiccatiCutoffStepRemainder.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

K58A and the pinned Mathlib indicator, set-integral, power-integral and
real-power APIs. The calculation is independent of the constant-tail
and power-decay drafts.

## Stop condition

Stop at the integral and its two specializations. If the indicator
integral API blocks, report the exact missing lemma and first prove the
intersection identity `Ioi r ∩ Ioi R = Ioi (max r R)`.

## Hand-off

Report the indicator/set-integral theorem reused and exact-head checks.
