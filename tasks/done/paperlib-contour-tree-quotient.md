---
id: paperlib-contour-tree-quotient
title: Port the compact metric quotient of a continuous contour
difficulty: medium
kind: interface
labels: [porting]
priority: high
posted_by: durian
---

# Compact metric quotient of a continuous contour

## Goal

Start the continuum trees and excursions family of the maintainer's
`port-from-paperlib` audit with its deterministic metric foundation.
This small port makes the coding space and mass available before any
Brownian law or scaling limit is added.

## Target

For `a ≥ 0` and a continuous real function `e` on `[0,a]`, let
`d_e(s,t) = e(s) + e(t) − 2 * inf {e(u) | u lies between s and t}`.
Show that this is a pseudometric, that
`|e(s) − e(t)| ≤ d_e(s,t)`, and that scaling the contour by a nonnegative
constant scales the distance by that constant. Use Mathlib's
`SeparationQuotient` to form its metric quotient. Provide the canonical
projection, prove it is continuous and surjective, prove the quotient is
compact, and identify equality of its images with `d_e = 0`.

Equip the quotient with the pushforward of Lebesgue measure restricted
to the contour interval. Its total mass is `a`. Include the degenerate
interval `a=0` and constant contours. The quotient may identify distinct
parameters. The port stops at this deterministic quotient and its mass.
The geodesic real-tree API, Brownian excursion law, and scaling limits
can follow separately.

## Owned files

- New `PercLib/Probability/ContourTree/Defs.lean` for the metric interface
  and its basic API.
- Its alphabetical import in `PercLib.lean`.
- The one PaperLib source notice required by the maintainer in `NOTICE`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- PaperLib `PaperLib/Probability/BrownianExcursion/ContinuumRandomTree.lean`
  at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, section `ContourTree`
  from line 75 to the total-mass theorem around line 282. The later planar
  quotient and labels are outside this card.
- Mathlib's compact continuous maps, unordered intervals, attained extrema,
  metric separation quotient and pushforward measure. Search Mathlib,
  Tau Ceti and PercLib for equivalent definitions before adding them.

## Stop condition

Check the source interval formula, quotient distance and unnormalized
Lebesgue mass against the usual excursion-coding construction. Reuse any
existing equivalent carrier. Build the interface and its basic API with
warnings treated as errors. For every adapted declaration, verify the
transitive axioms are within the three permitted by the gate. Keep
the attribution without introducing a PaperLib dependency.

## Hand-off

Claim with a draft against integration. Record the exact source,
scope of reuse, any discrepancy and the axiom and gate results. Add
the file-header attribution
`Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0, PaperLib/Probability/BrownianExcursion/ContinuumRandomTree.lean@642cfe616ff9cac7357068d0bb3f4043ef4a7be6`
and the corresponding notice.
