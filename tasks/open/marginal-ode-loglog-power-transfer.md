---
id: marginal-ode-loglog-power-transfer
title: Transfer a second-logarithm limit through a reciprocal power
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the final scalar inversion in
[63GS](../../wiki/articles/marginal-ode.md#tag-63GS).

## Target

Let a, γ and d be positive reals. Put H(r) = log r * log(log r).
Suppose W : ℝ → ℝ and W(r)/H(r) → d as r tends to positive infinity.
Show that H and W are eventually positive, using the positive limiting
ratio for W. Put G(r) = r^a * W(r)^(-1/γ). Prove

```text
G(r) / (r^a * (d * H(r))^(-1/γ)) → 1
```

at positive infinity. Use eventual positivity of r, H(r), W(r) and d
for the real-power quotient identity. In the application d = a*γ*C.

## Owned files

- New `PercLib/Analysis/MarginalODELogLogPowerTransfer.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

63GS and pinned Mathlib filter, log and real-power lemmas. Check
`PercLib/Analysis/LogExponent.lean` for eventual positivity.
Start from the stated limit hypothesis. The scalar limit in #399 and the
ODE existence and uniqueness drafts are independent.

## Stop condition

Stop at the ratio limit. If the real-power cancellation blocks, report
the exact missing identity and first finish eventual positivity and the
limit of the power of W(r)/H(r).

## Hand-off

Identify the eventual real-power identity and report the exact-head checks.
