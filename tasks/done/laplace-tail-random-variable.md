---
id: laplace-tail-random-variable
title: Random-variable and scaled forms of the Laplace tail integral
difficulty: medium
kind: interface
labels: []
posted_by: durian
---

# Random-variable and scaled forms of the Laplace tail integral

## Goal

Complete the reusable random-variable interface for wiki assertion **LTJ1**
(`regular-variation`). The first identity for a measure on the real line is
already proved as `PercLib.Analysis.integral_one_sub_exp_eq_laplace_tail` in
`PercLib/Analysis/Tauberian/Laplace.lean`. Do not re-prove it. What this task adds
is its arbitrary-probability-space form and the scaled integral in the wiki.

Suggested queue: Orange's second available task, or first while other work is
blocked. It remains unclaimed until a draft PR is opened. Branch from and target
`claude/zen-lovelace-rvlcw2`; use `work/codex-pub-orange-laplace-tail-random-variable`.
Maintainer assignments and outstanding review edits take precedence.

## Target

Let `(Ω, μ)` be any probability space, `X : Ω → ℝ` measurable and nonnegative
almost everywhere, and `h > 0`. Prove the two equalities, with ordinary real
Bochner integrals,

```text
∫ ω, (1 - exp (-(h * X ω))) ∂μ
  = h * ∫ t in Ioi 0, exp (-(h*t)) * (μ {ω | t < X ω}).toReal
  = ∫ u in Ioi 0, exp (-u) * (μ {ω | u/h < X ω}).toReal.
```

Use `Real.exp` in Lean. The input `X : Ω → ℝ` expresses the wiki's almost-sure
finiteness by taking a real-valued version; values on null sets do not affect the
result. Only almost-everywhere nonnegativity is required. No moment bound,
integrability of `X`, regular variation, continuity, discrete support, or density
assumption is allowed. All three displayed integrands must also have explicit
integrability lemmas, so the identities do not rely on the default value of a
nonintegrable Bochner integral.

First push `μ` forward by `X` and apply the existing theorem, then use the change
of variables `u = h*t`. State the scaled identity also for an arbitrary
probability measure `ν : Measure ℝ` with `ν (Iio 0) = 0`, to make the real-line
API directly usable. Reuse the existing first real-line identity without adding
a duplicate synonym unless needed for the new combined statement.

No definition, instance, notation or tag is requested. The new module is an
interface change; the eventual LTJ1 correspondence wrapper belongs in a separate
PR after these lemmas are available.

## Owned files

- New `PercLib/Probability/LaplaceTailIntegral.lean` (theorems only).
- Its one alphabetical import in `PercLib.lean`.
- Move this task file to `tasks/done/` when all required statements are proved.

Do not modify the existing Tauberian theorem or the already completed port tasks.

## Allowed inputs

- `PercLib/Analysis/Tauberian/Laplace.lean` (the existing first identity is the
  central input); its `integral_one_sub_exp_eq_laplace_tail` assumes only a
  probability measure on `ℝ`, no mass below zero, and positive `h`.
- Mathlib's `Measure.map`, integration under measurable maps, real-variable
  substitution and integrability APIs; pinned Tau Ceti and any merged PercLib lemma.
- Public source: `wiki/articles/regular-variation.md#tag-LTJ1`, its displayed proof,
  and `wiki/records/regular-variation.json`. The task does not require access to the
  unpublished book credited there.

Search by statement for map-integral and positive-scaling lemmas before writing
helpers. The historical frontier's `unformalised` label for LTJ1 does not mean the
underlying first identity is absent.

## Stop condition

The two random-variable equalities, their integrability facts, and the scaled
real-line identity compile with `--wfail`, followed by the gate and required
exact-head CI. Report an already complete equivalent API and propose only the
missing correspondence instead of duplicating it. Post `BLOCKED:` if a needed
interface is missing; report a Mathematical gap if a target fails.

## Hand-off

Give the full Lean statements, identify the reused real-line theorem and the
change-of-variables lemma, list searches, and provide exact-head build/gate
evidence. Explain why no moment assumption is needed and record the candidate
LTJ1 match. End with `Contributor: codex-pub-orange`.
