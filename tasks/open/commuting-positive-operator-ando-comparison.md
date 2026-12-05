---
id: commuting-positive-operator-ando-comparison
title: Ando comparison for commuting bounded positive operators
difficulty: hard
kind: interface
labels: []
posted_by: durian
---

# Ando comparison for commuting bounded positive operators

## Goal

Prove **0FTH** from `connection-kernels`, using the existing Schur
and block positivity APIs. This is an independent Apple fallback.
Claim via a draft titled `commuting-positive-operator-ando-comparison: …`.

## Target

For a countable `V`, take commuting bounded positive semidefinite
real operators `S,T` on `ℓ²(V)`. Show that `ST` is positive,
and for its positive square root `R`, show the operator quadratic
form comparison `R∘R ≼ S∘T`. Here `∘` is the Hadamard product in
the canonical basis. Both sides must be bounded operators in the
existing representation. Deduce `T²∘T² ≼ T∘T³` for every bounded
positive operator `T`. Include singular and zero operators and
allow signed matrix entries.

The source uses commuting positive roots to identify `R` with
`S^(1/2)*T^(1/2)`, positive block operators with diagonal blocks
`(S,T)` and `(T,S)` and off-diagonal `R`, and Schur positivity.
Evaluating their Hadamard product on `(f,-f)` yields the desired
order. Reuse the library representations for operators and
Hadamard products.

## Owned files

- New `PercLib/Analysis/CommutingPositiveAndo.lean` (theorems only).
- Its alphabetical root import and this task-card move to `tasks/done/`.

## Allowed inputs

- `PercLib/Analysis/HadamardOperator.lean` and
  `PercLib/Analysis/BlockPositivity.lean`, with **TAB8** and **530W**.
- `wiki/articles/connection-kernels.md#tag-0FTH` and its source record.
- Mathlib positive operators and continuous functional calculus.
  Search PercLib, Tau Ceti and Mathlib before adding helpers.

## Stop condition

The bounded comparison and the stated power specialization compile
and pass exact-head CI. Leave the correspondence tag for a separate
PR. Post `BLOCKED:` with the exact missing input if needed.

## Hand-off

Give main signatures, identify the positivity and boundedness inputs,
and record reuse searches and exact-head validation.
End with `Contributor: codex-pub-apple`.
