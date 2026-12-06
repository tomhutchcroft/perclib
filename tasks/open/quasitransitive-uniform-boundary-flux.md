---
id: quasitransitive-uniform-boundary-flux
title: Obtain one boundary-flux contraction across finitely many automorphism orbits
difficulty: medium
kind: interface
labels: [probability]
priority: high
posted_by: durian
---

# Uniform finite contraction on a quasi-transitive host

## Goal

Adapt the finite-contraction step of the PaperLib quasi-transitive
sharpness argument using PercLib's existing threshold and bond laws.
This is the input for a separate graph-distance decay argument. Claim a
draft titled `quasitransitive-uniform-boundary-flux: …`.

## Target

Let `G` be a connected, locally finite simple graph with finitely many
vertex orbits under its automorphisms. Use the edge-indicator intensity
kernel `J` and an intensity `β : ℝ≥0` strictly below
`rootCriticalIntensity J o` for a fixed root `o`. Find
`L : ℕ` with `1 ≤ L` and `a : ℝ≥0` with `0 < a < 1` such that every
vertex `x` admits a finite set `S` containing `x`, all of whose vertices
`y` satisfy `G.edist x y < L), and
`boundaryFlux (intensityProfile J β) S x ≤ a`.
The constants must be chosen before the vertex. Include `β = 0`.
Give the homogeneous-probability corollary for a parameter below the
root bond threshold, using the existing intensity conversion.

Start by using equality of root thresholds on the connected support.
At each orbit representative choose a contracting set using the root
threshold upper bound by the supremum of contracting intensities and
monotonicity of boundary flux. Take maxima over the finitely many
representatives, then transport each witness by a graph automorphism.
Use the existing flux transport API; a one-sided bound suffices.

## Owned files

- New theorem module `PercLib/Percolation/Bond/QuasiTransitiveBoundaryFlux.lean`.
- Alphabetical root import and this card's move to `tasks/done/`.
- One source entry in `NOTICE` if adapting upstream implementation.

## Allowed inputs

- PaperLib `PaperLib/Probability/Percolation/QuasiTransitiveSharpness.lean`
  at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, the orbit-maxima step of
  `exists_subcritical_exp_decay_of_isQuasiTransitive`.
- PercLib `RootIndependence.lean`, `Sharpness.lean`,
  `FiniteSetCriterion.lean` and `HomogeneousSharpness.lean`.
- Pinned Mathlib finite orbits, graph isometrics and extended distance.

## Stop condition

Stop at uniform finite contraction. No new percolation law or threshold,
no planar machinery and no graph-distance decay theorem in this PR.
If adapting code, retain the pinned Apache-2.0 attribution and audit
the transitive axioms. Post the exact missing lemma if blocked.

## Hand-off

Give the hypotheses, order of the uniform constants, reused threshold
and transport lemmas, and pinned gate result.
