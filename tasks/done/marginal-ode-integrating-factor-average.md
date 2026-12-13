---
id: marginal-ode-integrating-factor-average
title: Cancel the limiting integrating factor from the averaged forcing
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the weighted average and cancellation in [09N5](../../wiki/articles/marginal-ode.md#tag-09N5), assuming that the integrating factor already has a positive limit.

## Target

Let H and E be real functions on real time, and let t₀, C, K, a and B be real constants. Assume H(t) tends to K > 0 and E(t) tends to zero at positive infinity. Assume s ↦ H(s)*(C+E(s)) is interval-integrable from t₀ to every t ≥ t₀. Show that (1/t) times its interval integral from t₀ to t tends to K*C. Deduce that

```text
(B + a * (∫ s in t₀..t, H(s)*(C+E(s)))) / (t * H(t))
```

tends to a*C. Include B arbitrary and a = 0. State the average and the cancellation as separate results.

## Owned files

- New `PercLib/Analysis/MarginalODEIntegratingFactorAverage.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

09N5, Mathlib interval integrals, Cesàro limits and quotient limits. Check `PercLib.Analysis.LinearODEAsymptotics` for reuse. H and its positive limit are inputs, so this is independent of the integrating-factor limit card and the uniqueness drafts.

## Stop condition

Stop at the two scalar limits. If the averaging lemma blocks, first isolate the tail limit H(s)*(C+E(s)) → K*C and report the missing average theorem.

## Hand-off

Report the averaging API reused and the exact-head local checks.
