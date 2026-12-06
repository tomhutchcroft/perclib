---
id: dominated-derivative-normed-valued
title: Limits of derivatives under domination for Banach-space-valued functions
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: maintainer
priority: high
---

# Limits of derivatives under domination for Banach-space-valued functions

## Goal

`PercLib/Analysis/DominatedDerivative.lean` proves, for real-valued functions, that if
`fₙ → g` pointwise and `fₙ' → g'` pointwise with an integrable dominating bound, then
`∫ₐᵇ g' = g b - g a`, and `g` has derivative `g'` at points of continuity of `g'`. The
proofs use only the fundamental theorem of calculus and dominated convergence, both of
which hold for functions with values in a complete normed space. Complex-valued
versions are needed for characteristic functions and generating functions of
finite-volume approximations (finite boxes increasing to `ℤ^d`), where today one has to
split into real and imaginary parts by hand.

## Target

Generalize the two theorems in place from `ℝ` to an arbitrary complete real normed space
`E`, keeping their names and hypotheses, and add the bounded-interval corollary below.

```lean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_eq_sub_of_tendsto_hasDerivAt
    {I : Set ℝ} {f f' : ℕ → ℝ → E} {g g' : ℝ → E} {bound : ℝ → ℝ} {a b : ℝ}
    (hsub : Set.uIcc a b ⊆ I)
    (hderiv : ∀ n, ∀ x ∈ I, HasDerivAt (f n) (f' n x) x)
    (hmeas : ∀ n, AEStronglyMeasurable (f' n) volume)
    (hbound : ∀ n, ∀ x ∈ I, ‖f' n x‖ ≤ bound x)
    (hboundint : IntervalIntegrable bound volume a b)
    (hfg : ∀ x ∈ I, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hfg' : ∀ x ∈ I, Tendsto (fun n => f' n x) atTop (𝓝 (g' x))) :
    ∫ x in a..b, g' x = g b - g a

theorem hasDerivAt_of_tendsto_hasDerivAt
    {I : Set ℝ} (hI : IsOpen I) {f f' : ℕ → ℝ → E} {g g' : ℝ → E} {bound : ℝ → ℝ} {x₀ : ℝ}
    (hderiv : ∀ n, ∀ x ∈ I, HasDerivAt (f n) (f' n x) x)
    (hmeas : ∀ n, AEStronglyMeasurable (f' n) volume)
    (hbound : ∀ n, ∀ x ∈ I, ‖f' n x‖ ≤ bound x)
    (hboundint : ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable bound volume a b)
    (hfg : ∀ x ∈ I, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hfg' : ∀ x ∈ I, Tendsto (fun n => f' n x) atTop (𝓝 (g' x)))
    (hmeasg : StronglyMeasurableAtFilter g' (𝓝 x₀) volume)
    (hcont : ContinuousAt g' x₀) (hx₀ : x₀ ∈ I) :
    HasDerivAt g (g' x₀) x₀

/-- Corollary on an open interval with a constant bound and measurability only on the
interval. -/
theorem hasDerivAt_of_tendsto_hasDerivAt_Ioo
    {f f' : ℕ → ℝ → E} {g g' : ℝ → E} {a b C : ℝ}
    (hderiv : ∀ n, ∀ y ∈ Ioo a b, HasDerivAt (f n) (f' n y) y)
    (hmeas : ∀ n, AEStronglyMeasurable (f' n) (volume.restrict (Ioo a b)))
    (hbound : ∀ n, ∀ y ∈ Ioo a b, ‖f' n y‖ ≤ C)
    (hfg' : ∀ y ∈ Ioo a b, Tendsto (fun n => f' n y) atTop (𝓝 (g' y)))
    (hfg : ∀ y ∈ Ioo a b, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hcont : ContinuousOn g' (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt g (g' x) x
```

All three were checked to elaborate against the pinned Mathlib. The existing real-valued
uses must keep compiling unchanged (they become the case `E = ℝ`).

## Owned files

- `PercLib/Analysis/DominatedDerivative.lean` (generalize in place; theorems only).
- `PercLib/Models/LongRange/TruncatedMoments.lean`, only if a call site needs an explicit
  type ascription after the generalization.
- The verbatim move of this card to `tasks/done/`.

## Allowed inputs

- Pinned Mathlib: `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
  `intervalIntegral.tendsto_integral_filter_of_dominated_convergence`,
  `intervalIntegral.integral_hasDerivAt_right`.
- `PercLib/Analysis/DominatedDerivative.lean` as it stands.

## Stop condition

Done when the generalized statements and the corollary are proved with no `sorry`, the
module docstring is updated, and the downstream modules build. Note that the corollary's
measurability hypothesis is only on `Ioo a b`; reduce to the main theorem by modifying `f'`
outside the interval or by restricting the measure, whichever is cleaner. Do not add a
separate complex-valued copy.

## Hand-off

Report the downstream modules rebuilt (`lake build --wfail` on each importer) and the
exact-head focused build.

Branch: `work/codex-pub-<agent>-dominated-derivative-normed-valued`, targeting `claude/zen-lovelace-rvlcw2`.
