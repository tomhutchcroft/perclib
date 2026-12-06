---
id: marginal-cross-intensity-replacement
title: Uniform tail replacement for separated marginal cross intensities
difficulty: medium
kind: proof-only
labels: []
posted_by: durian
---

## Goal

Prove the deterministic kernel-replacement step of **NIWS** for separated
finite lattice families. The Poisson-binomial approximation is already in
PercLib. This estimate isolates the kernel tail error before proving the
geometric Riemann-sum limit.

## Target

Let d ≥ 1 and write |z| for the Euclidean norm of the real image of a
lattice displacement z in ℤ^d. Let J be a real displacement kernel and c a
real constant such that J(z)|z|^(2d) tends to c as |z| tends to infinity.
An equivalent threshold hypothesis is that for every η > 0 there is L
such that abs(J(z) * |z|^(2d) − c) ≤ η whenever |z| ≥ L, where the outer bars
denote absolute value.

For every real R > 0, let U_R and W_R be finite subsets of ℤ^d. Assume there
are fixed a > 0 and M ≥ 0 such that, for all sufficiently large R, every
cross pair satisfies |y − x| ≥ aR and there are at most M R^(2d) cross pairs.
Prove that as R tends to infinity,

```text
(Σ_{x ∈ U_R, y ∈ W_R} J(y − x))
  − c R^(−2d) (Σ_{x ∈ U_R, y ∈ W_R} |(y − x)/R|^(−2d)) → 0.
```

Give a named finite estimate: when R > 0, the separation and cardinality
bounds hold, and the tail error is at most η ≥ 0 on every cross pair, the
absolute difference above is at most M η / a^(2d). Use the same norm in
the tail and the sum, and allow either finset to be empty. The parametric
limit is a corollary of this estimate.

## Owned files

- `PercLib/Models/LongRange/MarginalCrossIntensity.lean` (new, theorems only).
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

- [The kernel replacement in NIWS](../../wiki/articles/displacement-kernels.md#tag-NIWS).
- `PercLib/Percolation/Bond/ConditionalSeparatedDirectEdges.lean` for existing
  cross-pair cardinality and scale estimates. Search those before adding helpers.
- Pinned Mathlib Euclidean norms, finite sums and limit lemmas.

## Stop condition

First derive the uniform per-pair error by dividing the given tail error
by |y − x|^(2d), then sum it. Complete the finite estimate and its limit
with the pinned gate. Leave lattice counting for the macroscopic sets, the
Riemann-sum limit, the probability argument and the NIWS tag to other work.

## Hand-off

Report the norm and cast convention, the finite estimate and limit
signatures, the reuse searches and exact-head validation.
