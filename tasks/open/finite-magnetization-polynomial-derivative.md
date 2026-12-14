---
id: finite-magnetization-polynomial-derivative
title: Differentiate finite magnetization from cluster-size weights
difficulty: medium
kind: proof-only
labels: [analysis, finite-graphs]
posted_by: durian
---

## Goal

Prove the finite-sum derivative identity used in [CHWM and 60X1](../../wiki/articles/finite-magnetization-deletion.md#tag-CHWM), independently of deriving the cluster-size law.

## Target

Let S be a finite set of positive natural sizes and let w : ℕ → ℝ be nonnegative on S with Σ_(s∈S) w(s)=1. For real γ write the two local expressions

```text
M(γ) = Σ_(s∈S) w(s) * (1 - (1 - γ)^s)
χγ = Σ_(s∈S) w(s) * s * (1 - γ)^s.
```

Show that M has ordinary real derivative Σ_(s∈S) w(s) * s * (1 - γ)^(s−1) at every real γ, with natural subtraction in the exponent. Deduce that (1−γ) times this derivative equals χγ. Also show M(0)=0 and M(1)=1. Include size one and the endpoints without dividing by 1−γ.

## Owned files

- New `PercLib/Analysis/FiniteMagnetizationPolynomialDerivative.lean`.
- Its alphabetical root import and this card's verbatim move.

## Allowed inputs

CHWM, 60X1 and Mathlib's derivative, natural-power and finite-sum APIs. The weights are numerical inputs. The field differential inequality and its integration are separate tasks.

## Stop condition

Stop at the derivative identity and endpoint values. If differentiating the finite sum blocks, first prove the one-term derivative for a positive natural size.

## Hand-off

Report the derivative and finite-sum APIs used and the exact-head local checks.
