---
id: paperlib-locally-finite-vague-topology
title: Port the vague topology and measurable API for locally finite measures
difficulty: hard
kind: interface
labels: [porting, probability]
priority: high
posted_by: durian
---

# The space of locally finite measures with the vague topology

## Goal

Take the locally finite laws portion of the maintainer's PaperLib audit.
This supplies the domain for a later Laplace-functional criterion for
convergence in distribution, including measures of infinite total mass.
Claim a draft titled `paperlib-locally-finite-vague-topology: …`.

## Target

Use nonnegative Borel measures on a locally compact second-countable
Hausdorff space. Reuse Mathlib's `Measure` and
`IsLocallyFiniteMeasure`; if the pinned libraries lack an equivalent
bundled type with the vague topology, bundle precisely that subtype and
provide the coercion, constructor and extensionality. The vague topology
is the initial topology of the real integral maps for all compactly
supported continuous real functions. Prove the corresponding
filter-convergence equivalence and continuity of these maps.

Use a countable family of such tests to embed the measure space in a
countable product of real lines. Prove that the vague space is Hausdorff,
second countable and metrizable. Its Borel sigma algebra must be exactly
the comap of the Giry measurable structure along the coercion to
`Measure`. Give the equivalent measurability criterion for an arbitrary
measurable source. Include the zero measure and a Dirac measure as API
checks. Start with the exact integral/topology interface, then use
compact exhaustion and uniformly approximating test functions on each
compact to obtain the countable test family.

## Owned files

- New `PercLib/Probability/RandomMeasure/LocallyFinite/Defs.lean` for
  the bundle and vague topology and
  `PercLib/Probability/RandomMeasure/LocallyFinite/Vague.lean` for
  metrization and Borel identification.
- Their alphabetical root imports, one PaperLib entry in `NOTICE`
  and this card's move to `tasks/done/`.

## Allowed inputs

- PaperLib `PaperLib/Probability/RandomMeasure/VagueConvergence.lean`
  at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, the bundled type,
  vague topology and LCSC sections through `measurable_iff_toMeasure`.
- Pinned Mathlib compactly supported continuous functions, measure
  extensionality, compact exhaustion, Borel and Giry APIs, and
  Tau Ceti's `MeasureTheory/Measure/Vague.lean` for its existing
  portmanteau conclusion. Search by statement for equivalent
  type, topology and evaluation APIs before adding declarations.

## Stop condition

Prove the topology and Borel interface and audit every public declaration
for dependence on only `propext`, `Classical.choice` and `Quot.sound`.
No PaperLib imports, Laplace convergence, exhaustion-compact sets,
escape examples or finite-measure topology changes in this PR.
If an indispensable proof reaches a nonpermitted axiom, report that
exact declaration and complete the independent interface first.

## Hand-off

List the public statements, equivalent APIs searched, any changed source
hypotheses, the axiom audit and the exact-head gate result. Carry the
source path, pin and Apache-2.0 licence in both new headers and the NOTICE.
