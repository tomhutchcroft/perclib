---
id: paperlib-finite-measure-closed-embedding
title: Port the one-point closed embedding for finite measures
difficulty: medium
kind: interface
labels: [probability]
priority: high
posted_by: durian
---

# A closed embedding for the weak topology on finite measures

## Goal

Supply the one-point embedding that underlies PaperLib's weak topology result for finite measures. It is an independent prerequisite for a later Polish-space result. Use Mathlib's existing finite and probability measure types.

## Target

For an arbitrary measurable space, put `m = μ.mass` for a finite measure `μ`. Define the probability measure
`Qμ = (1 + m)⁻¹ • (Measure.map Sum.inl μ + Measure.dirac (Sum.inr ()))`
on `X ⊕ Unit` and the map `μ ↦ (m, Qμ)`.

Prove the coordinate evaluations, the value at the zero measure, recovery of the original measure on measurable subsets of `X`, and measurability for the existing evaluation σ-algebras. Prove that the range consists exactly of pairs `(m, Q)` with `(1 + m) * Q {Sum.inr ()} = 1` in `ℝ≥0∞`.

If `X` also has a topology with measurable open sets, prove that the map is a closed embedding for the existing weak topologies. Extend bounded continuous nonnegative tests by zero at the added point and use the clopen singleton's indicator for the range condition. Both zero measures and empty `X` are included.

## Owned files

- New `PercLib/Probability/RandomMeasure/FiniteMeasureEmbedding/Defs.lean` for the definitions and their basic API.
- New `PercLib/Probability/RandomMeasure/FiniteMeasureEmbedding/ClosedEmbedding.lean` for the range and weak-topology results.
- Alphabetical root imports, this card's move to `tasks/done/` and one source entry in `NOTICE`.

## Allowed inputs

- `PaperLib/MeasureTheory/Measure/PolishFiniteMeasure.lean` at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, section `AugmentedProbabilityEmbedding` through `isClosedEmbedding_toMassAugmentedProbability`.
- Pinned Mathlib's finite and probability measures, map and comap, and bounded continuous functions. Search by statement before adding a declaration. Use only the narrow source section and reuse existing disjoint-union APIs.

## Stop condition

Finish the closed embedding and run the full pinned gate. Leave Polishness, global Borel instances and the polar homeomorphism to later work. If a topology step blocks, record the precise missing API and complete the measurable range and recovery statements independently.

## Hand-off

Record the API reuse search, signatures and any differences from the pinned source. Add pinned PaperLib attribution to both headers and NOTICE. Report the exact gate result and transitive axiom audit.
