---
id: paperlib-ac-variation-comparison
title: Port absolutely continuous inhomogeneous variation of constants
difficulty: medium
kind: interface
labels: [porting]
priority: high
posted_by: durian
---

# Absolutely continuous inhomogeneous variation of constants

## Goal

Take the small-utilities family from the maintainer's `port-from-paperlib`
card. Make the signed, inhomogeneous almost-everywhere comparison available
for later probability estimates involving absolutely continuous functions.
It generalizes the source project's homogeneous pointwise comparisons and
the special integrating factors already used in PercLib.

## Target

For reals `a ≤ b`, let `u : ℝ → ℝ` be absolutely continuous on `[a,b]`
and let `p,q : ℝ → ℝ` be interval-integrable there. If
`deriv u t ≤ p t * u t + q t` almost everywhere on `[a,b]` at
differentiability points, establish for every `s ∈ [a,b]` that

```text
u(s) ≤ exp(∫_a^s p(t) dt) * u(a)
       + ∫_a^s exp(∫_t^s p(r) dr) * q(t) dt.
```

Include the left endpoint, a degenerate interval, signed initial value and
signed coefficients. The source is the ordinary positive integrating-factor
argument with the fundamental theorem for absolutely continuous functions.
Port the main comparison only, plus any indispensable local helper. Check
the exact signature against the mathematical argument and the current
Mathlib/Tau Ceti APIs before adapting implementation.

## Owned files

- New theorem module `PercLib/Probability/ACVariationComparison.lean`.
- Its alphabetical import in `PercLib.lean`.
- The one PaperLib source notice required by the maintainer in `NOTICE`.
- Move this card verbatim to `tasks/done/` on completion.

## Allowed inputs

- PaperLib `PaperLib/Analysis/ODE/ComparisonGronwall.lean` at
  `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, theorem
  `ODE.le_variation_of_constants_of_ae_deriv_le`, starting at line 49.
- Pinned Mathlib and Tau Ceti. The nearby Tau Ceti results are
  `le_mul_exp_integral_of_deriv_le_mul`, which assumes a homogeneous
  pointwise derivative inequality, and `mul_exp_integral_le_of_mul_le_deriv`,
  which is a lower bound for a nonnegative monotone function.
- PercLib `Analysis/LogarithmicCorrections.lean`,
  `sub_le_integral_of_ae_deriv_le`, and `Analysis/SignedDrivenODE.lean`
  for existing special forms. Search for equivalent statements before
  adding helpers.

## Stop condition

Confirm the theorem fills the stated gap. If an equivalent pinned
declaration already exists, report the equivalence and stop the port.
Keep all three permitted axioms as the complete transitive axiom allowlist.
Check `#print axioms` on the adapted declaration, leave no local audit
commands in the contribution, and run the pinned gate. No PaperLib
dependency, exported definition, tag, or megatheorem dependency.

## Hand-off

Claim in a draft against integration. Give the exact source and declaration,
the reuse comparison, any source signature discrepancy, and the full
axiom and gate results. Add a file-header attribution
`Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0, PaperLib/Analysis/ODE/ComparisonGronwall.lean@642cfe616ff9cac7357068d0bb3f4043ef4a7be6`
and the corresponding notice.
