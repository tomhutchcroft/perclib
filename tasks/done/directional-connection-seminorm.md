---
id: directional-connection-seminorm
title: Uniform lattice connection distance and its limiting seminorm
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Uniform lattice connection distance and its limiting seminorm

## Goal

Prove **Y8RX** for translation-invariant independent bond percolation.
This is a shared prerequisite for directional correlation length. Claim
with a draft against integration. The proof can start while the card PR
is in CI.

## Target

On `Fin d → ℤ` with `1 ≤ d`, assume the two-point function `τ` is
translation invariant and `τ(0,eᵢ) > 0` for each coordinate vector. Write
`D(x) = -log τ(0,x)` and `A = maxᵢ D(eᵢ)`. First show that all these
connection probabilities are positive and that `D` is symmetric and
subadditive, with `|D(x)-D(y)| ≤ A ‖x-y‖₁`.

Show that the directional limit `limₙ D(nv)/n` on lattice directions
extends uniquely to a continuous real seminorm `m` on `Fin d → ℝ`.
Prove `m(v) ≤ A ‖v‖₁` for every real vector. For each `ε > 0`, one
radius must work for all lattice vectors beyond it:

```text
0 ≤ D(x) − m(x) ≤ ε ‖x‖₁
exp(−m(x) − ε ‖x‖₁) ≤ τ(0,x) ≤ exp(−m(x)).
```

Use coordinate sums for the ℓ¹ norm. Include dimension one, zero coordinate
distance and a vanishing seminorm. The finite-net step can be proved first
for any nonnegative symmetric subadditive lattice function with a coordinate
Lipschitz bound. Choose a finite net of rational directions on the ℓ¹ unit
sphere, clear denominators, and apply the directional limits on that finite
set before taking the uniform radius. Do not require strict positivity of
the limiting seminorm.

## Owned files

- New `PercLib/Percolation/Bond/DirectionalConnectionSeminorm.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Percolation/Bond/CorrelationLength.lean` for the connection
  distance and directional limit, especially `neg_log_tau_le_add` and
  `tendsto_neg_log_tau_div`.
- Mathlib's seminorm, density, extension and compactness APIs. Search
  PercLib and Mathlib for the corresponding lattice approximation results.
- `wiki/articles/directional-correlation-length.md#tag-Y8RX` and its proof.

## Stop condition

The unique extension, uniform limit and probability bounds build with
`--wfail`, including the degenerate seminorm. Leave tagging to a separate
PR. Report the exact extension or finite-net lemma if blocked.

## Hand-off

Give the main signatures, specify the ℓ¹ normalization and how the uniform
radius depends on the tolerance, and record reuse searches and exact-head
gate results.
