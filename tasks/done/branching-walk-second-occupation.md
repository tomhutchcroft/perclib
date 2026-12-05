---
id: branching-walk-second-occupation
title: Second occupation moment of one critical branching walk
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Second occupation moment of one critical branching walk

## Goal

Prove **J1E9** from `branching-random-walk` on a countable discrete state
space, using the existing generation-configuration law. This is an
independent Apple fallback. Claim via a draft titled
`branching-walk-second-occupation: …`.

## Target

For a Markov kernel `P`, a critical offspring law with finite variance
`σ² ≥ 0`, and finite all-pairs Green values, let `G(u,v)` sum the
transition probabilities over times from zero and `H(u,v)` sum over
positive times. Show `H(u,v) = ∑' w, P(u,{w}) * G(w,v)`. For total
occupation counts `L_y,L_z` in the same process begun at `x`, show

```text
E_x[L_y L_z] = 1_{y=z} G(x,y) + G(x,y) H(y,z) + G(x,z) H(z,y)
               + σ² ∑' w, G(x,w) H(w,y) H(w,z).
```

Work in nonnegative extended values. Include coincident endpoints,
variance zero (the branching term vanishes), and possible divergence
of the last sum. Identify the second factorial offspring moment with
the variance at mean one. Use ordered pairs within a generation and
conditional first moments across generations, or an equivalent
decomposition into equal particles, strict ancestors and distinct
child subtrees. The distinct-child factors start after a single step.
State the final theorem for the existing `brwMeasure` and occupation
counts, so no additional coupling or independence hypothesis appears.

## Owned files

- New `PercLib/Probability/BranchingWalkSecondOccupation.lean`.
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Probability/BranchingRandomWalkMoment.lean` for the generation
  transition, configuration counts and occupation first moment.
- `wiki/articles/branching-random-walk.md#tag-J1E9` and its source record.
- Mathlib's Markov kernels, nonnegative integration and sum interchange.
  Search PercLib, Tau Ceti and Mathlib for existing second-moment lemmas.

## Stop condition

The Green identity and same-walk formula compile and pass exact-head CI.
Leave the correspondence tag for a separate review. Post `BLOCKED:`
with a precise missing input if needed, or a Mathematical gap issue if
the target needs a statement change.

## Hand-off

Give main signatures, the treatment of the zero-variance case and the
connection to the generation law. Record reuse searches and exact-head
validation. End with `Contributor: codex-pub-apple`.
