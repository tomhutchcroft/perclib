---
id: alternating-fourier-moment-counterexample
title: An alternating Fourier defect with infinite absolute second moment
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# An alternating Fourier defect with infinite absolute second moment

## Goal

Prove wiki assertion **QKRD** from `signed-kernel-moments`. The example is
pure analysis and needs neither the unmerged signed-moment theorem nor a
lace result. This is an independent Apple fallback. Claim via a draft titled
`alternating-fourier-moment-counterexample: …`.

## Target

Use the explicit real kernel on `ℤ` given by `f(0) = 0` and
`f(n) = (-1)^|n| / |n|^3` for `n ≠ 0`, with natural exponent in the sign.
Write `F(k) = ∑' n, f(n) * cos(k*n)`, with real casts in the argument.

1. Prove evenness, absolute summability and
   `∑' n, ENNReal.ofReal (|n|² * |f(n)|) = ∞`.
2. Prove `F(0) - F(k) = -log(2)*k² + O(k⁴)` as real `k → 0`.
   Express the remainder with Mathlib asymptotics, including approaches
   from both sides. Record that adding any real point mass at zero
   leaves the defect and the divergent moment unchanged and permits an
   arbitrary specified total mass.

For the expansion, the wiki uses kernels damped by `r^|n|` for
`0 < r < 1`, the logarithm power series and
`F_r''(k) = 2*log |1 + r*exp(i*k)|`. On compact subintervals of
`(-π,π)` this second derivative converges uniformly to
`2*log(2*cos(k/2))`. Integrate twice and use the second-order bound
for this logarithm near zero, or use an equivalent rigorous argument.
Do not differentiate the undamped series termwise at a divergent series.

## Owned files

- New `PercLib/Analysis/AlternatingFourierMoment.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/signed-kernel-moments.md#tag-QKRD` and its source record.
- Mathlib's geometric and logarithmic series, dominated convergence,
  interval integration and asymptotics. Search Mathlib, Tau Ceti and
  PercLib by statement. Reuse existing Fourier conventions when useful.

## Stop condition

The absolute moment divergence, signed expansion and point-mass conclusions
compile and pass exact-head CI. Post `BLOCKED:` for missing inputs or a
Mathematical gap issue for a false target. Leave the tag to a separate PR.

## Hand-off

Paste the main signatures and explain how the limiting step avoids
termwise differentiation. List reuse searches and exact-head checks.
The new module requires interface review. End with
`Contributor: codex-pub-apple`.
