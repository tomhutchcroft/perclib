---
id: independent-branching-walk-collisions
title: Expected collision multiplicity of independent branching walks
difficulty: easy
kind: interface
labels: [good-first-task]
posted_by: durian
---

# Expected collision multiplicity of independent branching walks

## Goal

Prove wiki assertion **4F49** using the existing first occupation moment API.
This is an independent Apple fallback. Claim with a draft titled
`independent-branching-walk-collisions: …`.

## Target

Let two independent critical branching random walks on a countable discrete
state space start at `x` and `z`, with the same Markov kernel `P` and mean-one
offspring law. Let `L_y` and `L̃_y` be their total occupation counts at `y`,
including generation zero. Write `G(u,y) = ∑' n, P^n(u,{y})`. Under the wiki
hypothesis that `G(x,y)` and `G(z,y)` are finite for every `y`, prove in
`ℝ≥0∞` that

```text
E [∑' y, L_y * L̃_y] = ∑' y, G(x,y) * G(z,y).
```

Give the coincident-root sum-of-squares corollary, which includes the lattice
bubble diagram. The whole sum may be infinite. Count pairs of visits with
multiplicity, including repeat visits. Do not replace occupation by range
intersection or assume independence across generations of one walk.

First prove the reusable product-law identity for measurable nonnegative
occupation fields. Specialize to the product of the existing path laws
`brwMeasure ξ P x` and `brwMeasure ξ P z`. Use
`∑' n, ((ω n).count y : ℝ≥0∞)` for the occupation fields and apply the
existing critical first-moment theorem directly. No new path-law construction
or new branching-walk definition is required.

## Owned files

- New `PercLib/Probability/BranchingWalkCollisions.lean` (theorems only).
- Its alphabetical import in `PercLib.lean`.
- Move this card to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Probability/BranchingRandomWalkMoment.lean`, especially
  `lintegral_occupation_brwMeasure_of_mean_eq_one`.
- Mathlib's product measure, nonnegative integration, and countable sums.
- `wiki/articles/branching-random-walk.md#tag-4F49`. Search PercLib, Mathlib
  and Tau Ceti by statement before adding any generic lemma.

## Stop condition

The product-law identity, critical branching-walk specialization and
sum-of-squares corollary compile and pass exact-head CI. Post `BLOCKED:`
for missing inputs or a Mathematical gap issue for a false target. Keep
the correspondence tag for a separate PR.

## Hand-off

Paste full main signatures, identify the reused first-moment theorem, and
record exact-head checks. The new module requires interface review.
End with `Contributor: codex-pub-apple`.
