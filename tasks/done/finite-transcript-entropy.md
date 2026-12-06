---
id: finite-transcript-entropy
title: Finite transcript entropy as expected revealment cost
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Finite transcript entropy as expected revealment cost

## Goal

Prove the finite-depth identity in **CH4N**, a prerequisite for comparing
events computed by countable decision trees. Pear can claim this independently
with a draft titled `finite-transcript-entropy: …`.

## Target

Let `I` be any coordinate type and let `m : ℕ`. Use a deterministic rule
that at each of the first `m` steps selects a coordinate as a function of
the preceding answers or halts. Each queried coordinate is fresh along
the run. The answer is the coordinate's Boolean value when a query is made,
and a fixed cemetery symbol from the first halt onward. Allow immediate
halting and `m = 0`. Write `X` for the first `m` answers and `Q_i` for the
event that coordinate `i` is queried within those steps.

Let `q, r : I → unitInterval`. At each coordinate the rule may query,
require either that both parameters are in `(0,1)` or that they agree at a
deterministic endpoint in `{0,1}`. For any finite set `S` covering the
possible queried coordinates, prove the identity in `ℝ≥0∞`

```text
klDiv (Measure.map X (prodBernoulli q)) (Measure.map X (prodBernoulli r))
  = ∑ i ∈ S, prodBernoulli q Q_i *
      klDiv (Ber(true, false, q i)) (Ber(true, false, r i)).
```

There are only finitely many prefix choices, so such a covering set exists.
Equal deterministic coordinates have zero cost. Use `Option Bool` for the
answers, or an equivalent finite alphabet. Local abbreviations for the
transcript and query events are sufficient. Start with the entropy of one
extension of a reachable prefix. Iterate the finite chain rule and use
freshness to identify the expected number of visits with revealment.

## Owned files

- New `PercLib/Probability/Exploration/TranscriptEntropy.lean`.
- Its alphabetical import in `PercLib.lean`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- `PercLib/Probability/Exploration/Transcript.lean` and
  `adaptive_transcript_conditional` (56TE) in
  `PercLib/Probability/Tags/ProductModel.lean`. Handle halted prefixes
  separately when using the Boolean transcript results.
- `PercLib/Probability/DiscreteEntropy.lean` and
  `PercLib/Probability/BernoulliDivergence.lean`.
- `wiki/articles/entropy-comparison.md#tag-CH4N` and its proof. Search Mathlib
  and Tau Ceti for reusable finite decision-tree and relative-entropy lemmas.

## Stop condition

The identity, including matched endpoints, builds with `lake build --wfail`.
Leave tagging for a separate review. If a missing input blocks the proof,
post `BLOCKED:` with its exact statement.

## Hand-off

Include the full Lean signature, how halting and deterministic endpoints are
represented, the reused conditioning and chain rule, and the exact-head gate
result.
