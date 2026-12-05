---
id: paperlib-scalar-moment-convergence
title: Port scalar characteristic comparison and convergence from moments
difficulty: medium
kind: interface
labels: [porting]
priority: high
posted_by: durian
---

# Scalar characteristic comparison and convergence from moments

## Goal

Port the checked comparison and convergence layer from the moments family
of the maintainer's `port-from-paperlib` audit. This supplies an all-real
frequency criterion for signed scalar laws, including Gaussian limits.
It is independent of the existing random finite-measure proof.

## Target

For two probability measures μ, ν on ℝ, an integer `m ≥ 0`, and integrable
powers of order `2m` under both laws, bound the characteristic-function
difference at every real frequency `t`. With `M_k(μ) = ∫ x^k dμ`, retain
the exact bound

```text
|charFun μ(t) − charFun ν(t)|
 ≤ ∑_{1 ≤ k < 2m} (|t|^k/k!) * |M_k(μ) − M_k(ν)|
   + (|t|^(2m)/(2m)!) * (M_(2m)(μ) + M_(2m)(ν)).
```

Then for a family of probability laws indexed by any filter, assume the
candidate limit ν has every raw moment integrable, each approximating
moment is eventually integrable for its own degree, and all the raw
moments converge. Assume for every real `t` the sequence
`t^(2m) * M_(2m)(ν) / (2m)!` tends to zero. Prove pointwise convergence
of characteristic functions, and weak convergence for a countably
generated filter. Include the summable-tail corollary. Keep the
quantifier order, degree-zero case, signed laws and the frequency zero.

Use the current characteristic-function APIs. Keep Taylor polynomials
local or inline. The varying-probability-space and Gaussian corollaries
can follow if there is a downstream use. A factorial bound at a single
scale is not an all-frequency premise.

## Owned files

- New theorem module `PercLib/Probability/ScalarMomentConvergence.lean`.
- Its alphabetical import in `PercLib.lean`.
- Its PaperLib attribution entry in `NOTICE`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- PaperLib `PaperLib/Probability/CentralLimitTheorem/BerryEsseen/MethodOfMoments.lean`
  at `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`.
  Use the two-measure comparison at line 255 and the convergence statements
  around lines 316–384. Orange's build and axiom audit are recorded in
  PercLib PR #176, comment 7446642942.
- Pinned Mathlib's characteristic-function Taylor and Lévy convergence
  infrastructure. Compare the pinned Tau Ceti compact-support moment
  theorem and PercLib's `ChiSquareLimit` before naming new declarations.

## Stop condition

The quantitative comparison and convergence statements pass the pinned
gate and exact transitive axiom checks with only `propext`,
`Classical.choice` and `Quot.sound`. If the convergence step blocks,
finish the quantitative comparison independently and name the exact
missing limit lemma. No PaperLib dependency or new exported definition.

## Hand-off

Claim in a draft against integration. Give the exact source, the statement
comparison, any change in hypotheses, and the axiom and gate outputs.
Add the file-header attribution
`Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0, PaperLib/Probability/CentralLimitTheorem/BerryEsseen/MethodOfMoments.lean@642cfe616ff9cac7357068d0bb3f4043ef4a7be6`
and the corresponding notice.
