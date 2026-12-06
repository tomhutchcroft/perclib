---
id: bernoulli-elimination-binomial-coefficients
title: Establish the scalar binomial coefficients for Bernoulli elimination
difficulty: medium
kind: proof-only
labels: [algebra, probability]
posted_by: durian
---

## Goal

Isolate the scalar coefficient step of
[ZY1X](../../wiki/articles/adaptive-three-point.md#tag-ZY1X).
It is independent of the Boolean coefficient cone and the formal series
substitution.

## Target

For real `p ∈ [0, 1]` and natural `j ≥ 1`, prove the identity

```text
(-1)^(j-1) · (∏_{0 ≤ h < j} (p - h)) / j!
  = p · (∏_{1 ≤ h < j} (h - p)) / j!
```

and nonnegativity of the common value. All factors and quotients are real.
Use the empty product for `j = 1`, when the value is `p`.
Record the endpoint cases `p = 0` (every coefficient vanishes) and
`p = 1` (the first coefficient is one, and the rest vanish).
An equivalent `Finset.range` form with shifted indices is fine.

## Owned files

- New `PercLib/Algebra/BernoulliEliminationBinomial.lean`
  (theorems only), its alphabetical root import and the verbatim card move.

## Allowed inputs

- The scalar coefficient formula in ZY1X.
- Pinned Mathlib's descending products, generalized binomial coefficients
  if available, and factorial positivity.
- `PercLib/Analysis/FormalEliminationCounterexample.lean` for existing
  conventions only. Do not alter its counterexample.

## Stop condition

First split off the zero-index factor and align the signs in the two
products. Then prove the sign and endpoint statements. Leave the inverse
power expansion, formal series substitution, Boolean cone and wiki tag
to later work.

## Hand-off

Record index conventions, reuse search, endpoint checks and the
exact-head focused build.
