---
id: hypercube-frontier-collision-bound
title: Undiscovered common-neighbour counts in a hypercube frontier
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Undiscovered common-neighbour counts in a hypercube frontier

## Goal

Prove **N19V** from `hypercube-critical-parameter`, a finite
frontier exploration estimate. This is an independent Apple fallback.
Claim via a draft titled `hypercube-frontier-collision-bound: …`.

## Target

Use `Fin m → Bool` with adjacency given by one-coordinate difference,
independent bond parameter `p∈[0,1]`, and intrinsic balls and spheres
about a fixed root. At integer `k≥2), reveal all edges incident to
`B_(k-2)`. This history determines `B_(k-1)` and
`F=S_(k-1)`. For `v∉B_(k-1)` write `a_v=|N(v)∩F|`.
Conditional on each feasible history (or almost surely given the
history), prove that the expected next sphere size is
`∑_{v∉B_(k-1)} (1-(1-p)^a_v)`. Prove the lower bound

```text
m*p*|F| - p*∑_{x∈F}|N(x)∩B_(k-2)|
        - (p²/2)*∑_{x,y∈F, d_H(x,y)=2} c_F(x,y)
```

where the pair sum is ordered and
`c_F(x,y)=|(N(x)∩N(y)) \ B_(k-1)|`. A good pair has Hamming
distance two and a common open predecessor in `S_(k-2)`; a bad
pair has distance two and no such predecessor. Show that the
collision correction is at most `p²/2` times the number of good
ordered pairs plus `p²` times the number of bad ordered pairs.
Give the conditional argument using unrevealed independent
coordinates and the finite second-order union bound. Include empty
frontiers and endpoint parameters. The counting factor for a bad
pair must allow both common neighbours to remain undiscovered,
as in the source’s explicit four-dimensional example.

## Owned files

- New `PercLib/Percolation/Bond/HypercubeFrontierCollisions.lean`
  (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/hypercube-critical-parameter.md#tag-N19V` and its
  linked two-common-neighbours source entry.
- PercLib's intrinsic-ball, BFS and transcript/product-law APIs,
  plus Mathlib's finite graph and Boolean product APIs. Search
  PercLib, Tau Ceti and Mathlib before adding reusable lemmas.

## Stop condition

The conditional mean, lower bound and good/bad bound compile and
pass exact-head CI. Leave the correspondence tag for a separate PR.
Post `BLOCKED:` with an exact missing input if needed.

## Hand-off

Give the main signatures, describe the history law and justify the
ordered-pair factor. Record searches and exact-head validation.
End with `Contributor: codex-pub-apple`.
