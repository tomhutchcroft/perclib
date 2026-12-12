---
id: lattice-cosine-transform-taylor
title: Fourth-order Taylor bounds for cosine transforms of symmetric weights on ℤ^d
difficulty: medium
kind: proof-only
labels: [analysis]
posted_by: maintainer
priority: high
---

# Fourth-order Taylor bounds for cosine transforms of symmetric weights on ℤ^d

## Goal

For a nonnegative weight `w` on `ℤ^d` (a step distribution, a two-point function, a
connection kernel) the cosine transform `ŵ(k) = ∑ₓ w(x) cos(k·x)` is expanded near `k = 0`
as `ŵ(0) - ½ ∑ₓ w(x)(k·x)² + O(|k|⁴ ∑ₓ w(x)|x|⁴)`. Under the symmetries of the lattice
(coordinate reflections and permutations) the quadratic term is isotropic,
`∑ₓ w(x)(k·x)² = |k|²/d · ∑ₓ w(x)|x|²`. These are the standard small-frequency estimates
for characteristic functions of lattice random walks; this card proves them with explicit
constants for summable weights.

Reference: G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*, Section 2.3;
F. Spitzer, *Principles of Random Walk*, Section 7.

## Target

Write `k·x = ∑ i, k i * x i` for `k : Fin d → ℝ`, `x : Fin d → ℤ`, and `|x|² = ∑ i, x i ^ 2`.

1. For every real `t`, `|cos t - (1 - t²/2)| ≤ t⁴/24` (no smallness condition; Mathlib's
   `Real.cos_bound` needs `|t| ≤ 1` and has a worse constant).
2. If `w ≥ 0`, `w` is summable and `w(x)|x|⁴` is summable, then for every `k`
   ```text
   |∑ₓ w(x)(1 - cos(k·x)) - ½ ∑ₓ w(x)(k·x)²| ≤ (1/24) ∑ₓ w(x)(k·x)⁴.
   ```
3. If `w ≥ 0`, `w(x)|x|²` is summable, and `w` is invariant under each coordinate reflection
   `x ↦ update x j (-x j)` and under each permutation of coordinates, then
   `∑ₓ w(x)(k·x)² = (∑ i, k i²)/d · ∑ₓ w(x)|x|²`.
4. If `w ≥ 0` and `w(x)|x|⁴` is summable, then
   `∑ₓ w(x)(k·x)⁴ ≤ (∑ i, k i²)² · ∑ₓ w(x)|x|⁴`.

Lean sketch (checked to elaborate against the pinned Mathlib):

```lean
theorem abs_cos_sub_one_sub_sq_div_two_le (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24

theorem abs_tsum_one_sub_cos_sub_half_tsum_sq_le {d : ℕ} (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hsum : Summable w)
    (h4 : Summable fun x => w x * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2) (k : Fin d → ℝ) :
    |(∑' x, w x * (1 - Real.cos (∑ i, k i * (x i : ℝ)))) -
        (1 / 2) * ∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 2| ≤
      (1 / 24) * ∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 4

theorem tsum_mul_dot_sq_of_symmetric {d : ℕ} (w : (Fin d → ℤ) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h2 : Summable fun x => w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2)
    (hrefl : ∀ (j : Fin d) (x : Fin d → ℤ), w (Function.update x j (-x j)) = w x)
    (hperm : ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ), w (x ∘ σ) = w x)
    (k : Fin d → ℝ) :
    (∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 2) =
      (∑ i, k i ^ 2) / d * ∑' x, w x * ∑ i, ((x i : ℤ) : ℝ) ^ 2

theorem tsum_mul_dot_pow_four_le {d : ℕ} (w : (Fin d → ℤ) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h4 : Summable fun x => w x * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2) (k : Fin d → ℝ) :
    (∑' x, w x * (∑ i, k i * (x i : ℝ)) ^ 4) ≤
      (∑ i, k i ^ 2) ^ 2 * ∑' x, w x * (∑ i, ((x i : ℤ) : ℝ) ^ 2) ^ 2
```

The case `d = 0` of item 3 holds with Lean's `x / 0 = 0` convention, so no `0 < d`
hypothesis is needed; add one only if the proof genuinely needs it and say so.

## Owned files

- New `PercLib/Analysis/LatticeCosineTaylor.lean` (theorems only), its alphabetical import
  line in `PercLib.lean`, and the verbatim move of this card to `tasks/done/`.

## Allowed inputs

- Pinned Mathlib: `Real.one_sub_sq_div_two_le_cos`, Taylor's theorem with Lagrange
  remainder (`taylor_mean_remainder_lagrange`), `Summable.of_nonneg_of_le`, `Summable.tsum_le_tsum`,
  `Equiv.tsum_eq`, Cauchy–Schwarz for finite sums (`inner_mul_le_norm_mul_norm` or
  `Finset.sum_mul_sq_le_sq_mul_sq`).
- `PercLib/Analysis/LatticeStepCovariance.lean` and
  `PercLib/Analysis/LatticeTiltFourierNearZero.lean` for existing conventions on lattice
  Fourier sums; reuse any lemma there that already gives part of this.

## Stop condition

Done when the four statements are proved with no `sorry`. For item 1 prove the two-sided
bound `1 - t²/2 ≤ cos t ≤ 1 - t²/2 + t⁴/24` (for example by integrating
`sin s ≤ s` and `s - s³/6 ≤ sin s` from `0`). For item 3 expand the square: off-diagonal
moments vanish by the reflection in one coordinate, which is a bijection of `ℤ^d`, and
diagonal moments agree by transpositions.

## Hand-off

Record the summability bookkeeping (which bounds give summability of each series), the
reuse search, and the exact-head focused build.

Branch: `work/codex-pub-<agent>-lattice-cosine-transform-taylor`, targeting `claude/zen-lovelace-rvlcw2`.
