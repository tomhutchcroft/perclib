---
id: riccati-normalized-remainder-bound
title: Bound the relative effect of the Riccati remainder
difficulty: easy
kind: proof-only
labels: [analysis]
posted_by: durian
---

## Goal

Give a finite quantitative form of the scalar rearrangement in
[K58A](../../wiki/articles/marginal-ode.md#tag-K58A). The source writes the
solution as its leading scale divided by one minus a normalized remainder.

## Target

Let P, z and ε be real with P > 0, 0 ≤ ε < 1 and |z| ≤ ε. Put
f = P/(1-z). Show 1-z > 0 and

```text
1/(1+ε) ≤ f/P
f/P ≤ 1/(1-ε)
|f/P - 1| ≤ ε/(1-ε).
```

For ε ≤ 1/2, deduce `|f/P - 1| ≤ 2*ε`. Preserve the case ε = 0.
In K58A, P = (α/A)*r^α and z is the normalized tail integral.

## Owned files

- New `PercLib/Analysis/RiccatiNormalizedRemainderBound.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

The scalar rearrangement in K58A and pinned Mathlib ordered-field lemmas.
Search by statement before proving reciprocal differences. The ODE and the
integral estimate are separate and are not prerequisites.

## Stop condition

Stop at the uniform finite inequalities. If the absolute-value estimate
blocks, finish the two-sided reciprocal inequalities and report the exact
remaining real inequality.

## Hand-off

Report the reciprocal identities reused and the exact-head checks.
