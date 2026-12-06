---
id: paperlib-denjoy-carleman-sufficiency
title: Port the Denjoy–Carleman sufficiency theorem
difficulty: hard
kind: interface
labels: [analysis, probability]
priority: high
posted_by: durian
---

# Denjoy–Carleman sufficiency for real functions

## Goal

Supply the analytic prerequisite for PaperLib's moment-determinacy ports. This card has only Mathlib prerequisites and keeps the analytic result independent of representing-measure constructions.

## Target

For a sequence M of nonnegative real numbers with M(n+1)² ≤ M(n) M(n+2) for every natural n, suppose either M(k) = 0 for some k ≥ 1, or the series of M(k)^(−1/k) over k ≥ 1 is not summable. Use the pinned source's divergence predicate, which guards the zero case explicitly. Suppose f is smooth on ℝ and there are β, B > 0 such that |f⁽ⁿ⁾(x)| ≤ β Bⁿ M(n) for all natural n and all real x. Prove that if every derivative, including order zero, vanishes at one real point then f vanishes everywhere.

Use existing definitions for log-convexity and derivative control if their hypotheses and indexing match. Otherwise supply the source predicates with the basic unfolding and translation API. In the positive case, prove the source's equivalence of the reciprocal-root divergence test with divergence of the ratio series M(n)/M(n+1). Treat the zero term via vanishing of a derivative and the initial jet. Keep constants independent of degree and evaluation point.

## Owned files

- New `PercLib/Analysis/DenjoyCarleman/Defs.lean` for any required definitions.
- New `PercLib/Analysis/DenjoyCarleman/Sufficiency.lean`.
- Alphabetical root imports, this card's move to `tasks/done/` and one source entry in `NOTICE`.

## Allowed inputs

- `PaperLib/Probability/Moments/DenjoyCarleman.lean` at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, from the definitions through `isQuasianalyticCarleman_of_satisfiesCarlemanSeries`, together with the all-base-point API.
- Pinned Mathlib's iterated derivative, mean value, real-power and summability APIs. Search for equivalent notions and lemmas before adding declarations.

## Stop condition

Stop at sufficiency and run the full pinned gate. Leave the converse, polynomial moment positivity and measure representation to separate work. If the derivative-propagation step blocks, record the exact missing lemma and complete the ratio-series equivalence and zero-term case independently.

## Hand-off

Record definitions reused or added, exact statements and any source changes, and the pinned gate result. Retain pinned PaperLib attribution and report the transitive axiom audit.
