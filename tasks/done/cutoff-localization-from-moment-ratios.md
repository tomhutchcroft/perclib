---
id: cutoff-localization-from-moment-ratios
title: Weak cutoff localization from spatial moments and moment ratios
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Weak cutoff localization from spatial moments and moment ratios

## Goal

Prove **39MV** from `cutoff-localization), building on the established
spatial-mass bound **32GP**. This is an independent Apple fallback.
Claim via a draft titled `cutoff-localization-from-moment-ratios: …`.

## Target

For a family of root-containing cutoff clusters `K_r`, real `r≥1`,
write `X_r=|K_r|`, `χ_r=E[X_r]`, `m_j(r)=E[X_r^j]`, and
`Y_(r,C)=|K_r∩B_(C*r)|`. Assume finite moments through order seven,
one uniform spatial bound `ξ_p(r)≤C_p*r` for fixed `p>0` in the
normalization of **32GP**, and uniform bounds
`m_(2q-1)(r)*χ_r/m_q(r)^2 ≤ A_q` for `q=2,3,4`. Put `A_1=1`.
For each `C>0` and `q=1,2,3,4`, prove

```text
0 ≤ (m_q(r) - E[Y_(r,C)^q]) / m_q(r)
  ≤ q * sqrt(A_q) * (C_p/C)^(p/2).
```

Then for every `ε>0`, choose one finite `C>0` before both `r` and
`q` so that `m_q(r) ≤ (1+ε)*E[Y_(r,C)^q]` holds simultaneously.
Show positivity of the denominator from root membership. The
variable `Y_(r,C)` counts the full cutoff cluster within the ball.
A reusable moment-loss lemma for `0≤Y≤X` may precede the cutoff
specialization. Its Cauchy–Schwarz estimate uses
`X^(q-1)*sqrt(X-Y)` and `sqrt(X-Y)`.

## Owned files

- New `PercLib/Percolation/Bond/SpatialMoments/MomentRatioLocalization.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Percolation/Bond/SpatialMoments/Localization.lean`,
  especially `lintegral_encard_diff_ball_le`.
- `wiki/articles/cutoff-localization.md#tag-39MV` and **32GP**.
- Mathlib's nonnegative integration and Cauchy–Schwarz. Search
  PercLib, Tau Ceti and Mathlib before adding helpers.

## Stop condition

The relative-loss bound and uniform-radius conclusion compile and
pass exact-head CI. Leave the correspondence tag for a separate PR.
Post `BLOCKED:` with an exact missing input if needed.

## Hand-off

Give the main signatures, the cutoffs over which one radius works,
and the spatial-to-moment loss step. List reuse searches and exact-head
validation. End with `Contributor: codex-pub-apple`.
