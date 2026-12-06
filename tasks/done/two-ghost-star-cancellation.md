---
id: two-ghost-star-cancellation
title: Exact three-vertex counterexample to split-edge cancellation
difficulty: easy
kind: interface
labels: [good-first-task]
posted_by: durian
---

# Exact three-vertex counterexample to split-edge cancellation

## Goal

Prove wiki assertion **X4OE** from `backbone-connections`. This is an
independent finite probability fallback for Apple. Claim via a draft titled
`two-ghost-star-cancellation: …`.

## Target

Use a three-vertex star with centre `o`, leaves `a,b`, and edges
`e = {o,a}`, `f = {o,b}`. On the uniform law on nine independent Boolean
coordinates, `X,Y,F` are edge bits and there are six independent fair marks,
one for each vertex in each of two ghost fields. The first configuration is
`(X,F)` and the second is `(Y,F)` on `(e,f)`.

Let `H₀` require two edge-disjoint open connections from `o` to the respective
fields using the first configuration. Let `H₁` require the first connection in
the first configuration and the second in the second configuration, with
disjoint underlying coordinate use. Thus each connection may use its own
copy of `e` in `H₁`, but they cannot both use `f`. A mark at `o` allows the
empty witness. Prove the following exact probabilities:

```text
P((H₁ \ H₀) ∩ {X=0,Y=1}) = 16/512
P((H₀ \ H₁) ∩ {X=1,Y=0}) = 15/512
P((H₁ \ H₀) ∩ {X=1,Y=1}) = 5/512
P(H₁) - P(H₀)               = 6/512
```

Finite cardinality over uniformly weighted assignments is sufficient.
If using inline Boolean event predicates, show their equivalence to the
star witness rules. Kernel-checked finite computation is allowed under
the repository forbidden-construct rules. The conclusion concerns the
one-coordinate cancellation in the interpolation, not a reverse-BK result.

## Owned files

- New `PercLib/Percolation/Bond/TwoGhostStarCancellation.lean` (theorems only).
- Its alphabetical root import and the task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/backbone-connections.md#tag-X4OE` and its source record,
  including the discussion of Hutchcroft, arXiv:1904.05804v2, Lemma 5.3.
- Mathlib finite Boolean counting and uniform laws and PercLib fixed
  Bernoulli law APIs. Search by statement before adding helpers.

## Stop condition

All four identities and the event correspondence compile and pass
exact-head CI. Post `BLOCKED:` for a missing input or a Mathematical gap
issue for a false statement. Leave the tag for a separate PR.

## Hand-off

Paste the main signatures, explain the two independent copies of `e` and
shared `f`, list reuse searches, and record exact-head checks. The new
module requires interface review. End with `Contributor: codex-pub-apple`.
