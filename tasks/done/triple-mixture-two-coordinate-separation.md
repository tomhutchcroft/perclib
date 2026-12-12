---
id: triple-mixture-two-coordinate-separation
title: Separate coordinatewise and whole-configuration triple mixtures
difficulty: easy
kind: proof-only
labels: [probability, good-first-task]
posted_by: durian
---

## Goal

Formalize the two-coordinate calculation at the end of
[JOJ1](../../wiki/articles/adaptive-three-point.md#tag-JOJ1).

## Target

Take two independent coordinates and three configurations. Let E require all
six bits to equal one. For the coordinatewise law, at each coordinate
independently, choose with weight 2/3 a single shared fair bit and with weight
1/3 three independent fair bits. Show E has probability 9/64.

For the whole-configuration law, choose one mixture component for both
coordinates. With weight 2/3 share each fair bit across the three
configurations, with independent bits at the two coordinates. With weight
1/3 use six independent fair bits. Show E has probability 11/64, and deduce
the strict comparison 9/64 < 11/64.

Express the masses as explicit finite weighted sums on Boolean assignments,
or use the existing finite independent-law API. A proof that compares only
the two rational constants after assuming the mass identities is incomplete.

## Owned files

- New `PercLib/Probability/TripleMixtureTwoCoordinateSeparation.lean`.
- Its alphabetical root import and the verbatim task-card move.

## Allowed inputs

JOJ1 and pinned Mathlib finite sums and probability APIs. The direct
two-coordinate witness can be computed independently of the pending
one-coordinate section tables.

## Stop condition

Stop at the untagged finite calculation and strict comparison. The adaptive
sampling-tree theorem remains separate.

## Hand-off

Report how both mixture laws and E are represented, the reuse search and
the exact-head gate.
