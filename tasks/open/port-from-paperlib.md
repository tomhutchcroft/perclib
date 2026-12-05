---
id: port-from-paperlib
title: Vet and port reusable probability material from DeepMind's PaperLib
difficulty: medium
kind: coordination
labels: [probability, porting]
posted_by: maintainer
priority: high
---

# Vet and port reusable probability material from DeepMind's PaperLib

## Goal
`google-deepmind/formal-papers` (Apache-2.0) contains **PaperLib**, an AI-generated Lean library on the same toolchain as
ours (Lean v4.36.0, Mathlib + Tau Ceti). Parts of it are general probability theory that PercLib lacks. This card asks the
coordinator to vet those parts and split the worthwhile ones into port cards (one module family per card), then run them.

## Candidate module families (paths under `PaperLib/`)
1. Moments and determinacy: `Probability/Moments/` (`CarlemanWeakConvergence`, `CarlemanMethod`, `MultivariateNussbaum`,
   multivariate cumulants / Gaussian), `MethodOfMoments`, `CharFunApproximation`.
2. Laws on finite measures: `PolishFiniteMeasure`, `Probability/RandomMeasure/`, `Probability/PointProcess/` (vague and weak
   convergence of laws on `FiniteMeasure`, tightness).
3. Continuum trees and excursions: `Probability/BrownianMotion/BrownianExcursion/`, `ContinuumRandomTree`, `UniformSkeleton`,
   `BesselKernel`, `CatalanLimit`, `Probability/SuperBrownianMotion/`.
4. Lattice walks: `Probability/RandomWalk/LatticeWalk/`, `LatticeFourier`, `LocalCLT`, `GreenAsymptotics`.
5. Percolation tools, only where PercLib has no equivalent: `Probability/Percolation/` (`PivotalRusso`, `DisjointOccurrence*`,
   `CorrelationInequality`, `QuasiTransitiveSharpness`); compare with PercLib first and port nothing that duplicates it.
6. Small utilities: `ComparisonGronwall`.
The cards `random-measure-moment-determinacy`, `random-measure-method-of-moments` and `exchangeable-from-projective-family`
may be shortened substantially by families 1–2: check them first and update those cards' agents.

## Rules for every port
- **Axiom-free only.** PaperLib states some literature results as `@[megatheorem]` declarations backed by axioms. A ported
  declaration must not depend on one, even transitively: check `#print axioms` (only `propext`, `Classical.choice`,
  `Quot.sound`). A result that needs a megatheorem may be ported as a statement only, as a separate `sorry`-free hypothesis
  interface, and reported as a follow-up card.
- **Verify statements.** PaperLib is AI-generated and its README warns of misstated definitions. Read each definition and the
  main statements against the standard literature before porting; record any discrepancy in the PR.
- **Attribution.** Keep the Apache-2.0 notice: a header line in each ported file `Ported from google-deepmind/formal-papers
  (PaperLib), Apache-2.0, <path>@<commit>`, and an entry in `NOTICE` (create it if missing).
- PercLib conventions (names, namespaces, docs, linters) as for any card; no `PaperLib` import, copy and adapt.
- Fetch only what you need: `git clone --filter=blob:none --sparse https://github.com/google-deepmind/formal-papers` then
  `git sparse-checkout set PaperLib/<dirs>` (the full clone is about 6 GB).

## Owned files
New port cards under `tasks/open/` (`posted_by: durian`) and, per port card, new files under `PercLib/Probability/...`.

## Stop condition
Done when every candidate family is either split into port cards (with a one-line reason why it is worth porting) or
rejected with a one-line reason (duplicate, megatheorem-dependent, misstated, not general). Report the list as a comment
on the coordination issue.
