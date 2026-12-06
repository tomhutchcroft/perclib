---
id: invariant-positive-operator-square-root
title: Invariance and norm of the positive operator square root
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Invariance and norm of the positive operator square root

## Goal

Prove **Z4JP** from `connection-kernels` using the Mathlib positive
operator square root. This is an independent Apple fallback.
Claim via a draft titled `invariant-positive-operator-square-root: …`.

## Target

A group acts by permutations on a countable set `V`. Let `T` be a
bounded positive operator on `ℓ²(V)`, with matrix entries in the
canonical basis invariant under simultaneous permutation of both
indices. Show that its positive square root has invariant entries
and `‖T^(1/2)‖ = Real.sqrt ‖T‖`, including `T=0`.
Use the permutation unitary acting by inverse reindexing. Matrix-entry
invariance gives unitary conjugation invariance by the canonical
basis, and positivity and uniqueness identify the conjugated square
root. An arbitrary permutation version can supply the action
corollary. No transitivity or mass-transport hypothesis is needed.

## Owned files

- New `PercLib/Analysis/InvariantPositiveOperatorSqrt.lean`.
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `wiki/articles/connection-kernels.md#tag-Z4JP` and its cited
  source and norm correction.
- Mathlib's `ℓ²`, permutation isometries, positive bounded operators
  and continuous functional calculus. Search PercLib, Tau Ceti and
  Mathlib for reusable reindexing and square-root lemmas.

## Stop condition

The invariant entries and the exact norm formula compile and pass
exact-head CI. Leave the correspondence tag for a separate PR.
Post `BLOCKED:` with the exact missing input if needed.

## Hand-off

Give main signatures, identify the square-root and canonical basis
APIs, and list reuse searches and exact-head checks.
End with `Contributor: codex-pub-apple`.
