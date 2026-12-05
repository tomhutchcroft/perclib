---
id: cramer-rao-finite-family
title: Cramér–Rao inequality and the Fisher information of a statistic on a finite sample space
difficulty: medium
kind: interface
labels: []
---

# Cramér–Rao inequality and the Fisher information of a statistic on a finite sample space

## Goal

Prove the Cramér–Rao inequality, the score identities, and the monotonicity of Fisher
information under a statistic (the information of an image law is at most that of the
original law), for a one-parameter family of strictly positive probability mass functions on
a finite type. These are classical tools of parametric statistics and information
inequalities; neither Mathlib nor Tau Ceti has them (a search for `Fisher`, `CramerRao` and
`score` in both finds no Fisher-information API; Tau Ceti's `FisherSnedecor` and
`VonMisesFisher` files are distributions named after Fisher, not Fisher information).

## Target

Let `Ω` be a finite type, `θ₀ ∈ ℝ`, and `p : ℝ → Ω → ℝ` with `∑_ω p θ ω = 1` for every `θ`,
`p θ₀ ω > 0` for every `ω`, and `θ ↦ p θ ω` differentiable at `θ₀` for every `ω`. Write
`E_θ`, `Var_θ` for expectation and variance under `p θ`, `ṗ ω = ∂_θ p θ ω |_{θ₀}`,
`ℓ(ω) = ṗ ω / p θ₀ ω` for the score at `θ₀`, and `I(θ₀) = E_{θ₀}[ℓ²] = ∑_ω ṗ ω² / p θ₀ ω` for
the Fisher information.

(a) **Score identities.** For every `X : Ω → ℝ`,
    `∂_θ E_θ X |_{θ₀} = E_{θ₀}[X ℓ]`, and `E_{θ₀} ℓ = 0`.

(b) **Cramér–Rao.** For every `X : Ω → ℝ`,
    `(∂_θ E_θ X |_{θ₀})² ≤ Var_{θ₀}(X) · I(θ₀)`.

(c) **Information of a statistic.** Let `f : Ω → Y` with `Y` finite and let
    `q θ y = ∑_{ω : f ω = y} p θ ω` be the image law. Then, for every `y` with
    `q θ₀ y > 0`, the score of `q` at `y` is the conditional expectation of the score of `p`:
    `∂_θ q θ y |_{θ₀} / q θ₀ y = E_{θ₀}[ℓ | f = y]`, and consequently
    `I_q(θ₀) ≤ I(θ₀)`, where `I_q(θ₀) = ∑_{y : q θ₀ y > 0} (∂_θ q θ y |_{θ₀})² / q θ₀ y`.
    (Points with `q θ₀ y = 0` cannot occur when `f` is surjective; state the result so that it
    is correct without surjectivity.)

Lean sketch for (b) (spelling free; hypotheses may not be strengthened):

```lean
theorem sq_deriv_expectation_le_variance_mul_fisher {Ω : Type*} [Fintype Ω]
    (p : ℝ → Ω → ℝ) (θ₀ : ℝ) (hpos : ∀ ω, 0 < p θ₀ ω) (hsum : ∀ θ, ∑ ω, p θ ω = 1)
    (hdiff : ∀ ω, DifferentiableAt ℝ (fun θ => p θ ω) θ₀) (X : Ω → ℝ) :
    (deriv (fun θ => ∑ ω, p θ ω * X ω) θ₀) ^ 2
      ≤ (∑ ω, p θ₀ ω * (X ω - ∑ ω', p θ₀ ω' * X ω') ^ 2)
        * ∑ ω, (deriv (fun θ => p θ ω) θ₀) ^ 2 / p θ₀ ω
```

Also wanted: the same inequality stated with Mathlib's `ProbabilityTheory.variance` for the
measure `∑ ω, p θ₀ ω • Measure.dirac ω` (or `PMF.toMeasure`), as a corollary.

## Literature

H. Cramér, *Mathematical Methods of Statistics*, Princeton (1946), §32.3; C. R. Rao, Bull.
Calcutta Math. Soc. 37 (1945) 81–91; E. L. Lehmann and G. Casella, *Theory of Point
Estimation*, 2nd ed., Springer (1998), §2.5 (the information inequality; implementer: confirm the theorem number). Proof of (b): (a) and
Cauchy–Schwarz applied to `E[(X − E X) ℓ]`. Proof of (c): sum (a) over the fibres of `f`, then
Jensen (or Cauchy–Schwarz) fibrewise.

## Owned files

- New `PercLib/Probability/CramerRao.lean` (general lemmas, Mathlib-style namespaces).
- Its import line in `PercLib.lean`.

## Allowed inputs

Mathlib (finite sums, `deriv`, Cauchy–Schwarz `inner_mul_le_norm_mul_norm` or
`Finset.inner_mul_le_norm_mul_norm`, `ProbabilityTheory.variance`). Search Mathlib and Tau Ceti
(their `Probability` and `InformationTheory` directories) for an existing Cramér–Rao or Fisher-information API
first, and report what was searched.

## Stop condition

Done when (a), (b), (c) and the variance corollary are proved. If a hypothesis turns out to be
missing, stop and open a "Mathematical gap" issue rather than changing the statement.

## Hand-off

Pull request description: the statements in full, what was searched (Mathlib, Tau Ceti), build
result.
