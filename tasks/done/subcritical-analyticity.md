---
id: subcritical-analyticity
title: Real-analyticity of subcritical cluster moments in the intensity
difficulty: hard
kind: interface
labels: []
---

# Real-analyticity of subcritical cluster moments in the intensity

## Goal

Below the critical point the susceptibility and every moment of the cluster size are
real-analytic functions of the intensity. For nearest-neighbour percolation this goes back to
Kesten; for transitive graphs it follows from exponential decay of the cluster-size tail.
The library knows that these quantities are finite below the critical intensity
(`Sharpness.lean`, `TreeGraph/Moments.lean`) and that `χ` is locally Lipschitz
(`SusceptibilityDerivative.lean`); this task proves analyticity, and strict monotonicity of
the susceptibility, for general summable kernels.

## Target

Let `V` be countable and `J : Sym2 V → ℝ≥0` with `J s(x,x) = 0` and
`R := sup_x ∑'_y J s(x,y) < ∞`; `P_β = law (intensityProfile J β)`, `K_x` the cluster of `x`.
Fix `o ∈ V` and `0 < b` with `M := sup_x χ(intensityProfile J b, x) < ∞`.

(a) **Moments.** For every `p ∈ ℕ`, the function `β ↦ E_β |K_o|^p` (real valued) is
    real-analytic on the open interval `(0, b)`: `AnalyticOnNhd ℝ (fun β => E_β|K_o|^p) (Ioo 0 b)`.

(b) **Polynomially bounded functionals.** More generally, for `f : Set V → ℝ` with
    `|f(A)| ≤ C(1 + |A|)^m` on finite sets, `β ↦ E_β f(K_o)` is real-analytic on `(0, b)`.

(c) **Spatial moments under finite range.** If moreover `V` carries a function
    `ρ : V → V → ℝ≥0` with `ρ(x,z) ≤ ρ(x,y) + ρ(y,z)` and `J s(x,y) = 0` whenever
    `ρ(x,y) > r` (finite range for `ρ`), then for every `p ∈ ℕ`,
    `β ↦ ∑'_x ρ(o,x)^p · P_β(o ↔ x)` is real-analytic on `(0, b)`.

(d) **Transitive case.** If `J` is transitive with summable rows (the hypothesis of
    `Sharpness.lean`) and not identically zero, the hypothesis on `b` holds for every
    `b < rootCriticalIntensity J o`; hence (a)–(c) hold on `(0, β_c)`, and moreover
    `β ↦ χ(β)` is strictly increasing there with `χ'(β) > 0`.

Lean sketch for (a) (spelling free; hypotheses may not be strengthened, except for
measurability of `f` in (b)):

```lean
theorem analyticOnNhd_integral_clusterCard_pow [Countable V] {J : Sym2 V → ℝ≥0}
    (hdiag : ∀ x, J s(x, x) = 0) (hrow : ∃ R, ∀ x, ∑' y, (J s(x, y) : ℝ≥0∞) ≤ R)
    {b : ℝ≥0} (hM : ∃ M : ℝ≥0, ∀ x, chi (intensityProfile J b) x ≤ M) (o : V) (p : ℕ) :
    AnalyticOnNhd ℝ
      (fun β : ℝ => ∫ ω, ((cluster ω o).ncard : ℝ) ^ p ∂law (intensityProfile J β.toNNReal))
      (Set.Ioo 0 b)
```

## Literature

H. Kesten, J. Stat. Phys. 25 (1981) 717–756 (analyticity of the subcritical expected
cluster size); G. Grimmett, *Percolation*, 2nd ed., Springer (1999), Chapter 6 (subcritical
analyticity; implementer: confirm the theorem number); A. Georgakopoulos and C. Panagiotis, *Analyticity results in Bernoulli
percolation*, Mem. Amer. Math. Soc. (2023). Route: write
`E_β f(K_o) = ∑_{A ∋ o finite} f(A) P_β(K_o = A)`; each `P_β(K_o = A)` is the probability that
the internal pairs of `A` connect `A` times `exp(-β ∑_{a ∈ A, v ∉ A} J s(a,v))`, an entire
function of `β`; at complex `β + iγ` bound its modulus by the real-`β` expectation of
`(1 + C|γ|/β)^{N(A)}` on `{K_o = A}`, where `N(A)` is the number of open pairs inside `A`, and
sum using exponential moments of `|K_o|` (the tree-graph bound with `M < ∞` gives
`E_b|K_o|^p ≤ (2p-3)‼ M^{2p-1}`) together with a bound on `N` in terms of `|K_o|` (immediate
under finite range; in general this is where care is needed). Strict monotonicity in (d) from Russo's
formula: the derivative is at least `∑_y J s(o,y) P_β(o ↮ y) > 0`.

## Owned files

- New `PercLib/Percolation/Bond/SubcriticalAnalyticity.lean`.
- Its import line in `PercLib.lean`.

## Allowed inputs

Mathlib (`AnalyticOnNhd`, `DifferentiableOn.analyticOnNhd` for complex-differentiable
functions, uniform limits of analytic functions, `AnalyticAt.restrictScalars` / `ofReal`);
`PercLib/Percolation/Bond/Sharpness.lean`, `TreeGraph/Moments.lean`, `ClusterTails.lean`,
`OptimizedClusterTail.lean`, `ClusterLaw.lean` (law of the cluster as a product over internal
and boundary pairs), `SusceptibilityDerivative.lean`, `MomentDerivatives.lean`.

## Stop condition

Done when (a)–(d) are proved. If the finite-moment hypothesis is not enough for the complex
extension in the summable (infinite-range) case, stop, open a "Mathematical gap" issue saying
exactly where finite range or an exponential tail is used, and finish the remaining parts; do
not add hypotheses to the stated theorems.

## Hand-off

Pull request description: the statements in full, what was searched (Mathlib, Tau Ceti,
PercLib), build result.
