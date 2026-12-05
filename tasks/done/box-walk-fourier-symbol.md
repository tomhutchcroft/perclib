---
id: box-walk-fourier-symbol
title: Fourier symbol of the uniform box step distribution on Z^d, uniformly in the box size
difficulty: medium
kind: interface
labels: []
---

# Fourier symbol of the uniform box step distribution on ℤ^d, uniformly in the box size

## Goal

The uniform distribution on a large box is the standard example of a "spread-out" random-walk
step distribution on `ℤ^d`. This task defines it and proves the two-sided bounds on its
Fourier symbol that every Fourier-analytic estimate for the walk rests on, with constants
depending only on the dimension and not on the box size. The library has the analogous facts
only for lazy nearest-neighbour walk (`LazyWalkThresholds.lean`) and for power-law steps
(`Models/LongRange/FourierSymbol.lean`).

## Target

Fix an integer `d ≥ 1`. For an integer `L ≥ 1` put `D_L = (2L+1)^d - 1` and

    D(z) = D_L⁻¹ · 1{0 < ‖z‖_∞ ≤ L}      (z ∈ ℤ^d),

the uniform law on the punctured `ℓ^∞` box of radius `L`. Write
`D̂(k) = ∑_z D(z) cos(k·z)` for `k ∈ ℝ^d`, `|k|` for the Euclidean norm, and
`σ_L² = ∑_z |z|² D(z)`.

There are constants `0 < c_d ≤ C_d < ∞`, depending only on `d`, such that for every `L ≥ 1`
and every `k ∈ [-π, π]^d`:

(a) **Gap.** `c_d · min(L²|k|², 1) ≤ 1 - D̂(k) ≤ C_d · L²|k|²`.

(b) **Two-sided gap.** If `(d, L) ≠ (1, 1)`, then `|D̂(k)| ≤ 1 - c_d · min(L²|k|², 1)`.
    (For `d = L = 1` the walk is bipartite and `D̂(π) = -1`; record this as a remark.)

(c) **Second moment and Taylor expansion.** `σ_L² = d · L(L+1)(2L+1)^d / (3 D_L)`, and
    `|1 - D̂(k) - σ_L² |k|² / (2d)| ≤ C_d · L⁴|k|⁴`.

Also wanted, as definitions-level lemmas: `D ≥ 0`, `∑_z D(z) = 1`, `D(-z) = D(z)`, `D` is
invariant under coordinate permutations and sign changes, and the product formula
`D̂(k) = (∏_{i} S_L(k_i) - 1) / D_L` with `S_L(t) = ∑_{|n| ≤ L} cos(n t)`.

Lean sketch (spelling free; hypotheses and conclusions may not be weakened):

```lean
/-- uniform step law on the punctured sup-norm box of radius `L` in `ℤ^d` -/
noncomputable def boxStep (d L : ℕ) (z : Fin d → ℤ) : ℝ :=
  if z ≠ 0 ∧ ∀ i, |z i| ≤ L then (((2 * L + 1) ^ d - 1 : ℕ) : ℝ)⁻¹ else 0

theorem one_sub_boxStep_symbol_ge (d : ℕ) (hd : 1 ≤ d) : ∃ c > 0, ∀ L : ℕ, 1 ≤ L →
    ∀ k : Fin d → ℝ, (∀ i, |k i| ≤ π) →
      c * min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1
        ≤ 1 - ∑' z, boxStep d L z * Real.cos (∑ i, k i * z i)

theorem abs_boxStep_symbol_le (d : ℕ) (hd : 1 ≤ d) : ∃ c > 0, ∀ L : ℕ, 1 ≤ L → (d ≠ 1 ∨ L ≠ 1) →
    ∀ k : Fin d → ℝ, (∀ i, |k i| ≤ π) →
      |∑' z, boxStep d L z * Real.cos (∑ i, k i * z i)|
        ≤ 1 - c * min ((L : ℝ) ^ 2 * ∑ i, k i ^ 2) 1
```

The constants must not depend on `L`; every `d ≥ 1` is wanted, not one fixed dimension.

## Literature

T. Hara and G. Slade, Comm. Math. Phys. 128 (1990) 333–391 (spread-out models);
G. Slade, *The Lace Expansion and its Applications*, Springer LNM 1879 (2006), Chapter 5; M. Heydenreich and R. van der Hofstad, *Progress in High-Dimensional Percolation
and Random Graphs*, Springer (2017), §5.2 (implementer: confirm the exact numbers). Route:
the product formula; `S_L(t) = sin((2L+1)t/2) / sin(t/2)`; the Dirichlet kernel is
`≥ (2L+1)(1 - c L²t²)` for `L|t| ≤ 1`, and `|S_L(t)| ≤ (1 - c)(2L+1)` for
`1 ≤ L|t|`, `|t| ≤ π`.

## Owned files

- New `PercLib/Analysis/SpreadOutWalk/Defs.lean` (the definition `boxStep` only).
- New `PercLib/Analysis/SpreadOutWalk/Symbol.lean`.
- Their import lines in `PercLib.lean`.

## Allowed inputs

Mathlib (`Real.cos`, trigonometric sums, `Finset.prod`); `PercLib/Analysis/LazyWalkThresholds.lean`
(style, `sq_norm_le_sum_sq`), `PercLib/Models/LongRange/FourierSymbol.lean` (series of symbols),
`PercLib/Analysis/DiscreteConvolution.lean`.

## Stop condition

Done when the definition, its basic lemmas, and (a)–(c) are proved for every `d ≥ 1` with
`L`-independent constants. If a bound fails for some small `L` or `d`, report the
counterexample in a "Mathematical gap" issue instead of weakening the statement.

## Hand-off

Pull request description: the statements in full, the constants obtained, what was searched
(Mathlib, Tau Ceti), build result.
