---
id: short-connector-long-cycle
title: A short connector between distant path vertices gives a long cycle
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# A short connector between distant path vertices gives a long cycle

## Goal

Prove **F067** as a reusable lemma about simple graphs. The result handles
connectors that meet the original path internally. Pear can claim it
independently with a draft titled `short-connector-long-cycle: …`.

## Target

Let `G : SimpleGraph V` and let `P = (v₀, …, vₘ)` be a simple path of length
`m` in `G`. For `a, b ≤ m` put `D = |a − b|`, the natural-valued index
distance. Let `ℓ ≥ 1` and let `Q` be a simple path from `vₐ` to `vᵦ` of
length at most `ℓ`. If `ℓ < D`, prove that a simple cycle `C` uses only
edges of `P` or `Q` and satisfies `D ≤ ℓ * C.length`. This product inequality
expresses the source length bound with exact division. The graph may be
infinite or disconnected. Allow either order of the indices and all internal
intersections between the paths.

Start by listing the intersections in their order along `Q` and recording
their indices along the simple path `P`. Their successive index differences
sum to at least `D`, with at most `ℓ` gaps. A gap of size at least `D/ℓ > 1`
gives two path segments with disjoint interiors. Reuse the existing walk
slicing and cycle APIs to join them.

## Owned files

- New `PercLib/Combinatorics/ShortConnectorCycle.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- Mathlib's `SimpleGraph.Walk` graph, walk, path and cycle API. Search by
  statement in Mathlib, PercLib and Tau Ceti before adding general helpers.
- `wiki/articles/finite-supercritical-clusters.md#tag-F067` and its proof.

## Stop condition

The theorem compiles with `lake build --wfail` in the scope above. Leave
tagging for a separate review. If a walk lemma is missing, post `BLOCKED:`
with its exact statement.

## Hand-off

Include the full Lean signature, the walk and cycle lemmas reused, and the
exact-head gate result.
