---
id: higher-correlation-squarefree-polarization
title: Square-free exponential coefficients for higher correlations
difficulty: medium
kind: proof-only
labels: []
posted_by: durian
---

## Goal

Prove the coefficient step of [7ZU5](../../wiki/articles/adaptive-three-point.md#tag-7ZU5)
using a finite multivariate polynomial. This connects the existing partition
definition of higher correlation to the square-free coefficients needed
in the Boolean cumulation argument BXP2.

## Target

Let s be a nonempty finite set of variable indices and m assign a real
number to each subset of s. For a subset B, write X_B for the monomial
product of the variables in B. Form the zero-constant polynomial

```text
H = −Σ_{∅ ≠ B ⊆ s} (|B| − 1)! m(B) X_B.
```

Prove that the coefficient of X_s in the following finite polynomial is

```text
[X_s] (1 − Σ_{k = 0}^{|s|} H^k / k!)
  = Σ_{π a partition of s} (−1)^(|π| − 1)
      ∏_{B in π} (|B| − 1)! m(B).
```

Use real scalar multiplication by the reciprocal of the factorial for
polynomial division. Include the specialization to the existing
`higherCorrelation μ s f` with the block moment
`m(B) = ∫ ω, ∏ i ∈ B, f i ω ∂μ`. Keep the hypothesis s nonempty.
The identity is finite and algebraic, so the specialization requires no
analytic convergence hypothesis.

## Owned files

- `PercLib/Probability/HigherCorrelation/Polarization.lean` (new, theorems only).
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- [7ZU5](../../wiki/articles/adaptive-three-point.md#tag-7ZU5) and its source record.
- `PercLib/Probability/HigherCorrelation.lean` and
  `PercLib/Combinatorics/Finpartition/Defs.lean`.
- Pinned Mathlib multivariate polynomial coefficients and finite partition APIs.

## Stop condition

First expand the coefficient in H^k and identify contributing tuples
as orderings of the k blocks of a partition. The exponents are square-free
exactly when the blocks are disjoint, and the target monomial requires
their union to be s. Use the k! orderings to cancel the factorial, then
specialize to the block moments. Reuse the existing constant-argument
recursion where needed. Leave the full formal-log expansion, the Boolean
positivity argument and the wiki tag to separate work.

## Hand-off

Report the coefficient convention, the ordered-block counting lemma used,
the reuse searches and the exact-head validation.
