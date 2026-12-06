---
id: box-walk-green-function
title: Gaussian upper bound and Green function decay for the uniform box random walk
difficulty: hard
kind: interface
labels: []
---

# Gaussian upper bound and Green function decay for the uniform box random walk

## Goal

Prove an off-diagonal Gaussian upper bound for the random walk with uniform box steps, and deduce the standard pointwise decay of its Green function in
dimensions `d ≥ 3`, with constants independent of the box size. Together these give the usual
comparison of spread-out walks with Brownian motion at the level of upper bounds.

## Target

Use `boxStep d L` (uniform law on the punctured `ℓ^∞` box of radius `L` in `ℤ^d`,
`D_L = (2L+1)^d - 1`) and its convolution powers `D^{*n}`, and write `|x|` for the Euclidean
norm.

(a) **Gaussian upper bound.** For every `d ≥ 1` there are `0 < c_d, C_d < ∞` such that for all
    `L ≥ 1`, `n ≥ 1` and `x ∈ ℤ^d`,

        D^{*n}(x) ≤ C_d · D_L⁻¹ · n^{-d/2} · exp(-c_d |x|² / (n L²)).

(b) **Green function decay.** For every `d ≥ 3` the Green function
    `G(x) = ∑_{n ≥ 0} D^{*n}(x)` is finite, and there is `C_d < ∞` such that for all `L ≥ 1`
    and `x ∈ ℤ^d`,

        G(x) ≤ 1{x = 0} + C_d · L^{-2} · max(|x|, L)^{2-d}.

    The same bound holds for `G_μ = ∑_n μ^n D^{*n}`, `0 ≤ μ ≤ 1`, since `G_μ ≤ G`.

(c) **Sums over shells** (short consequence of (b)): for `d ≥ 3` and `R ≥ L`,
    `∑_{|x| ≤ R} G(x) ≤ C_d L^{-2} R²` (with `G(0)` included).

Lean sketch for (b) (spelling free; hypotheses and conclusions may not be weakened):

```lean
theorem boxStep_green_le (d : ℕ) (hd : 3 ≤ d) : ∃ C > 0, ∀ L : ℕ, 1 ≤ L → ∀ x : Fin d → ℤ,
    ∑' n, convPow (boxStep d L) n x ≤
      (if x = 0 then 1 else 0) +
        C * (L : ℝ) ^ (-2 : ℝ) * (max ‖(fun i => (x i : ℝ))‖₂ (L : ℝ)) ^ (2 - (d : ℝ))
```

(`‖·‖₂` = Euclidean norm, e.g. through `EuclideanSpace`; `convPow D n` is the `n`-fold
convolution power, `D^{*0} = 1{· = 0}`, `D^{*(n+1)} = D ⋆ D^{*n}`; a definition of it in the
owned file is allowed, with a lemma relating it to the convolution powers of
`PercLib/Analysis/DiscreteConvolution.lean`.) Constants must not depend on `L`.

## Literature

T. Hara, R. van der Hofstad and G. Slade, Ann. Probab. 31 (2003) 349–408 (spread-out Green function
bounds; implementer: confirm the proposition number); M. Heydenreich and R. van der Hofstad, *Progress in
High-Dimensional Percolation and Random Graphs*, Springer (2017), §5.2; G. F. Lawler and
V. Limic, *Random Walk: A Modern Introduction*, Cambridge (2010), Chapters 2 and 4.
Route for (a): Hoeffding's inequality per coordinate gives
`P(‖S_m‖_∞ ≥ r) ≤ 2d exp(-r²/(2mL²))`; split `D^{*n} = D^{*⌊n/2⌋} ⋆ D^{*⌈n/2⌉}`, one of the two
factors moves at least `|x|/2`, and the other is bounded by the on-diagonal local bound
`sup_x D^{*m}(x) ≤ C_d D_L⁻¹ m^{-d/2}` (the bound (a) without its exponential factor, needed as a step of
(a); prove it first, e.g. from Fourier inversion (task `integer-lattice-fourier`) and the symbol
bounds of task `box-walk-fourier-symbol`, treating the bipartite case `d = L = 1` separately). Route for (b): sum (a) over `n`, comparing with
`∫_0^∞ t^{-d/2} e^{-c|x|²/(tL²)} dt = C |x|^{2-d} L^{d-2}` and using `D_L ≍ L^d`; the terms with
`n ≤ |x|/L` vanish because a step has sup norm at most `L`.

## Owned files

- New `PercLib/Analysis/SpreadOutWalk/Green.lean`.
- Its import line in `PercLib.lean`.

## Allowed inputs

The new `PercLib/Analysis/SpreadOutWalk/*` and new `PercLib/Analysis/LatticeFourier/*` (tasks
`box-walk-fourier-symbol` and `integer-lattice-fourier`; if not yet on `main`, base on the
integration branch and say so);
`PercLib/Analysis/DiscreteConvolution.lean`; Hoeffding-type bounds already in Mathlib
(`ProbabilityTheory.measure_sum_ge_le_of_iIndepFun` or the sub-Gaussian API) or Tau Ceti
(the `TauCeti.Probability.Concentration` modules): search first.

## Stop condition

Done when (a)–(c) are proved with `L`-independent constants. If the stated form of (b) fails
near the origin for some small `L`, report it in a "Mathematical gap" issue instead of changing
the statement.

## Hand-off

Pull request description: the statements in full, what was searched (Mathlib, Tau Ceti), build
result.
