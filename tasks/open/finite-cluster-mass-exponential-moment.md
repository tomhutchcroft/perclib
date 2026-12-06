---
id: finite-cluster-mass-exponential-moment
title: Exponential moment for the square root of squared component mass
difficulty: medium
kind: interface
labels: [probability]
posted_by: durian
---

# Exponential moment for the square root of squared component mass

## Goal

Prove the factorial and exponential bounds in **81TZ** using the polynomial moment bound already in the library.

## Target

On a finite nonempty vertex type, let the independent-bond profile be arbitrary. Write $N$ for the vertex count, $T=\sum_C |C|^2$ for the total squared component mass, $M=\max_v \mathbb E|K_v|$, and $H=\max(NM,M^4)$. Use the same mass and susceptibility as `WindowMassMoments.lean`. Prove:

- For each integer $m\ge1$, $\mathbb E T^m\le(8H)^m(2m)!$.
- For $0\le\theta<1/\sqrt8$, $\mathbb E \exp(\theta\sqrt{T/H})\le2/(1-8\theta^2)$.
- For $u\ge0$, $\mathbb P(T\ge Hu^2)\le\min(1,4e^{-u/4})$.
- If $M\le KN^{1/3}$, put $\kappa=\max(K,K^4)$. For $0\le\theta<(8\kappa)^{-1/2}$, prove $\mathbb E\exp(\theta N^{-2/3}\sqrt T)\le2/(1-8\kappa\theta^2)$.

First isolate the finite partition sum: the sum of $\prod_{B\in\pi}(2|B|)!$ over partitions of an $m$-element set is at most $2^m(2m)!$. Then use the existing polynomial moment inequality and the nonnegative even-power series for the hyperbolic cosine.

## Owned files

- `PercLib/Percolation/Bond/WindowMassExponential.lean`
- Its alphabetical root import and this card's move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/finite-window-susceptibility.md#tag-81TZ`.
- `PercLib/Percolation/Bond/WindowMassMoments.lean`, especially `lintegral_sum_component_sq_pow_le`.
- `PercLib/Probability/HigherCorrelation.lean` for the first-block partition recursion, and Mathlib factorials, binomial coefficients and nonnegative series.

## Stop condition

Stop when the four bounds compile and the pinned gate passes. Keep this to untagged theorems. If the partition API blocks, record the exact missing statement and advance the independent exponential estimate for a supplied even-moment bound.

## Hand-off

List the reuse search, the partition bound, the theorem signatures and the exact gate result.
