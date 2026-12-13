---
id: marginal-ode-single-log-power-transfer
title: Transfer a linear log-time limit to the marginal ODE profile
difficulty: easy
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the last reciprocal-power step in [09N5](../../wiki/articles/marginal-ode.md#tag-09N5), using the normalized linear asymptotic as input.

## Target

Let W : ℝ → ℝ and suppose W(t)/t tends to D > 0 as t tends to positive infinity. Show that W(log r) and D*log r are eventually positive as r tends to positive infinity. For γ > 0 and any real a, show that the ratio

```text
[r^a * W(log r)^(-1/γ)] / [r^a * (D*log r)^(-1/γ)]
```

tends to one. Use real powers. No positivity of W at finite times is assumed. In 09N5 the constant D is aγC.

## Owned files

- New `PercLib/Analysis/MarginalODESingleLogPowerTransfer.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

09N5, Mathlib logarithm and real-power continuity, and the existing log-log power transfer as a comparison. Look for a reusable ratio or power-limit lemma before adding a helper. No derivative, change of variables, or integrating-factor result is needed.

## Stop condition

Stop at eventual positivity and the ratio limit. If the power identity blocks, first show the ratio W(log r)/(D*log r) tends to one and report the exact missing power lemma.

## Hand-off

Report the ratio and real-power APIs reused and the exact-head local checks.
