---
id: marginal-ode-explicit-leading-asymptotic
title: Normalize the large-radius scalar in the explicit marginal ODE
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the leading logarithmic factor in the discussion after
[SR9U](../../wiki/articles/marginal-ode.md#tag-SR9U).

## Target

For real a, γ, C, g₀ > 0 and r₀ > 1, put

```text
B(r) = r₀^(a*γ) * g₀^(-γ) + a*γ*C*log(r/r₀)
G(r) = r^a * B(r)^(-1/γ).
```

Along the reals as r tends to positive infinity, show
`B(r) / log r → a*γ*C`. Then prove

```text
G(r) * (log r)^(1/γ) / r^a → (a*γ*C)^(-1/γ).
```

Use eventual r ≥ r₀ for the real-power identities. Include the conclusion
at γ=2 with exponent 1/2 and limiting constant (2*a*C)^(-1/2).

## Owned files

- New `PercLib/Analysis/ExplicitMarginalODELeadingAsymptotic.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The displayed scalar formula and the pinned real log, rpow and filter APIs.
The explicit existence and uniqueness theorems are independent of this limit.

## Stop condition

Stop at the scalar limits. If the real-power normalization blocks, report
the exact missing identity and finish the bracket limit separately.

## Hand-off

Report the limit and real-power lemmas reused and the exact-head checks.
