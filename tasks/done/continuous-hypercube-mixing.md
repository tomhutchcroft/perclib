---
id: continuous-hypercube-mixing
title: Exact uniform mixing threshold for the continuous-time hypercube
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Exact uniform mixing threshold for the continuous-time hypercube

## Goal

Prove **2PEX** from the `hypercube-mixing` wiki article. This is an independent
Apple fallback for the finite product walk, outside the lace and planar areas.
Claim with a draft titled `continuous-hypercube-mixing: …`.

## Target

For `d ≥ 1`, consider the cube `Fin d → Bool` and continuous-time simple
random walk of total jump rate one, realized by independent Poisson flip
clocks of rate `1/d` in each coordinate. At time `t ≥ 0`, write `h` for
Hamming distance between `x` and `y` and `ρ = exp(-2*t/d)`. Prove the law

```text
S_t(x,y) = 2^(-d) * (1+ρ)^(d-h) * (1-ρ)^h .
```

It is enough to express the law at a fixed time by independent Poisson counts
of mean `t/d` and the parity flip map. Derive the even/odd probabilities from
the Poisson series. Include `t = 0` and `d = 1` and show the maximum is attained
at `x = y` and equals `2^(-d) * (1+ρ)^d`.

For `0 < ξ < 1`, prove the uniform upper-kernel condition
`∀ x y, S_t(x,y) ≤ (1+ξ)*2^(-d)` holds exactly for
`t ≥ -(d/2)*log((1+ξ)^(1/d)-1)`, using real division and real power where
needed. Deduce the infimum formula. Its ratio to `(d/2)*log d` tends to one
as natural `d → ∞), both for fixed `ξ` and for `ξ = 1/log d` eventually.
This target is the pointwise uniform upper threshold.

## Owned files

- New `PercLib/Probability/ContinuousHypercubeMixing.lean` (theorems only).
- Its alphabetical import in `PercLib.lean`.
- Move this card to `tasks/done/` on completion.

## Allowed inputs

- Mathlib's Poisson laws or their normalized mass formula, finite product
  probability, Hamming distance, exponential, logarithm and asymptotic APIs.
- `wiki/articles/hypercube-mixing.md#tag-2PEX` and its wiki source record.
  Search PercLib, Mathlib and Tau Ceti before adding generic lemmas.

## Stop condition

The kernel, maximum, exact threshold and both asymptotics compile with
exact-head CI. Use existing representations or inline expressions, and
leave tagging to a separate correspondence PR. Post `BLOCKED:` if an
input is missing or a Mathematical gap issue if a target is false.

## Hand-off

Paste full main signatures, state the jump-rate normalization and eventually
valid parameter range, and document reuse and exact-head checks.
End with `Contributor: codex-pub-apple`.
