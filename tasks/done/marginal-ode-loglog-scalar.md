---
id: marginal-ode-loglog-scalar
title: Normalize the transformed scalar with a second logarithm
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Formalize the scalar asymptotic in the proof of
[63GS](../../wiki/articles/marginal-ode.md#tag-63GS).

## Target

For real d, t₀, w₀ > 0 let
`W(t) = t * (w₀/t₀ + d * log(t/t₀))`.
Show W(t₀) = w₀ and W(t) > 0 for every t ≥ t₀.
Prove W(t)/(t*log t) → d as t tends to positive infinity.
Then compose with t = log r to obtain
`W(log r)/(log r * log(log r)) → d` as r tends to positive infinity.
Here d = a*γ*C in 63GS.

## Owned files

- New `PercLib/Analysis/MarginalODELogLogScalar.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The explicit scalar formula and pinned Mathlib logarithm and filter lemmas.
This task starts with that formula and needs neither an ODE theorem nor
the other marginal ODE drafts.

## Stop condition

Stop at the scalar limits. If the composition step blocks, report the
missing limit lemma and finish the large-t limit separately.

## Hand-off

Report the eventual identity used for W(t)/(t*log t) and the exact-head gate.
