/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Proves the affine generating-function normalization for the binomial extinction tilt.
Source: wiki/articles/regular-tree-percolation.md, “Extinction conditioning and root amplitudes”
at integration revision 9442573359f1f69b38847d1da9f786eddeffd491.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Binomial extinction tilt

## Main results

The forward and root generating functions share one affine normalization.
The normalizers are positive, and the tilted parameter lies in [0, 1], with
value zero at p = 0. Strict subcriticality is proved separately.
-/

@[expose] public section

namespace PercLib
namespace Probability

private theorem binomialExtinctionTilt_affine {p q w pStar s : ℝ}
    (hw_def : w = 1 - p + p * q)
    (hpStar_def : pStar = p * q / w)
    (hw : 0 < w) :
    1 - p + p * q * s = w * (1 - pStar + pStar * s) := by
  rw [hw_def, hpStar_def, hw_def]
  have hpoly : 0 < 1 - p + p * q := by
    rw [← hw_def]
    exact hw
  field_simp [ne_of_gt hpoly]
  ring

/-- The extinction tilt has a positive normalizer, a parameter in [0, 1],
and the corresponding normalized closed-edge weight. -/
theorem binomialExtinctionTilt_parameters (n : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q)
    (hq : q = (1 - p + p * q) ^ n) :
    0 < 1 - p + p * q ∧
      0 < q ∧
      1 - p * q / (1 - p + p * q) = (1 - p) / (1 - p + p * q) ∧
      0 ≤ p * q / (1 - p + p * q) ∧
      p * q / (1 - p + p * q) ≤ 1 := by
  have hw : 0 < 1 - p + p * q := by
    have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
    linarith
  have hq_pos : 0 < q := by
    rw [hq]
    exact pow_pos hw n
  refine ⟨hw, hq_pos, ?_, ?_, ?_⟩
  · have hw_ne : 1 - p + p * q ≠ 0 := ne_of_gt hw
    field_simp [hw_ne]
    ring
  · exact div_nonneg (mul_nonneg hp0 hq0) hw.le
  · rw [div_le_iff₀ hw]
    nlinarith

/-- At p = 0 the extinction tilt is zero. -/
theorem binomialExtinctionTilt_eq_zero_of_p_eq_zero {p q : ℝ} (hp : p = 0) :
    p * q / (1 - p + p * q) = 0 := by
  simp [hp]

/-- The forward binomial generating function is normalized by the
extinction tilt. -/
theorem binomialExtinctionTilt_forward_pgf (n : ℕ) {p q s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q)
    (hq : q = (1 - p + p * q) ^ n) :
    (1 - p + p * q * s) ^ n / q =
      (1 - p * q / (1 - p + p * q) +
        (p * q / (1 - p + p * q)) * s) ^ n := by
  have hw : 0 < 1 - p + p * q := by
    have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
    linarith
  have hq_pos : 0 < q := by
    rw [hq]
    exact pow_pos hw n
  let w : ℝ := 1 - p + p * q
  let pStar : ℝ := p * q / w
  let a : ℝ := 1 - pStar + pStar * s
  have hw_def : w = 1 - p + p * q := rfl
  have hpStar_def : pStar = p * q / w := rfl
  have h_affine : 1 - p + p * q * s = w * a := by
    dsimp [a]
    exact binomialExtinctionTilt_affine hw_def hpStar_def (by simpa [w] using hw)
  have hq_w : q = w ^ n := by simpa [w] using hq
  have hw_ne : w ≠ 0 := ne_of_gt (by simpa [w] using hw)
  calc
    (1 - p + p * q * s) ^ n / q = (w * a) ^ n / q := by rw [h_affine]
    _ = (w ^ n * a ^ n) / q := by rw [mul_pow]
    _ = a ^ n := by
      rw [hq_w, ← mul_pow, ← div_pow]
      congr 1
      field_simp [hw_ne]

/-- The forward generating-function identity includes p = 0. -/
theorem binomialExtinctionTilt_forward_pgf_at_zero (n : ℕ) (s : ℝ) :
    (1 - (0 : ℝ) + 0 * 1 * s) ^ n / (1 : ℝ) =
      (1 - 0 * 1 / (1 - (0 : ℝ) + 0 * 1) +
        (0 * 1 / (1 - (0 : ℝ) + 0 * 1)) * s) ^ n := by
  exact
    binomialExtinctionTilt_forward_pgf (n := n) (p := 0) (q := 1) (s := s)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The root binomial generating function has the same extinction tilt,
with the root degree exponent and normalizer. -/
theorem binomialExtinctionTilt_root_pgf (n : ℕ) {p q s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q) :
    (1 - p + p * q * s) ^ (n + 1) /
        (1 - p + p * q) ^ (n + 1) =
      (1 - p * q / (1 - p + p * q) +
        (p * q / (1 - p + p * q)) * s) ^ (n + 1) := by
  have hw : 0 < 1 - p + p * q := by
    have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
    linarith
  let w : ℝ := 1 - p + p * q
  let pStar : ℝ := p * q / w
  let a : ℝ := 1 - pStar + pStar * s
  have hw_def : w = 1 - p + p * q := rfl
  have hpStar_def : pStar = p * q / w := rfl
  have h_affine : 1 - p + p * q * s = w * a := by
    dsimp [a]
    exact binomialExtinctionTilt_affine hw_def hpStar_def (by simpa [w] using hw)
  have hw_ne : w ≠ 0 := ne_of_gt (by simpa [w] using hw)
  calc
    (1 - p + p * q * s) ^ (n + 1) /
        (1 - p + p * q) ^ (n + 1) =
        (w * a) ^ (n + 1) / w ^ (n + 1) := by rw [h_affine]
    _ = (w ^ (n + 1) * a ^ (n + 1)) / w ^ (n + 1) := by rw [mul_pow]
    _ = a ^ (n + 1) := by
      rw [← mul_pow, ← div_pow]
      congr 1
      field_simp [hw_ne]

/-- The root generating-function identity includes p = 0. -/
theorem binomialExtinctionTilt_root_pgf_at_zero (n : ℕ) (s : ℝ) :
    (1 - (0 : ℝ) + 0 * 1 * s) ^ (n + 1) /
        (1 - (0 : ℝ) + 0 * 1) ^ (n + 1) =
      (1 - 0 * 1 / (1 - (0 : ℝ) + 0 * 1) +
        (0 * 1 / (1 - (0 : ℝ) + 0 * 1)) * s) ^ (n + 1) := by
  exact
    binomialExtinctionTilt_root_pgf (n := n) (p := 0) (q := 1) (s := s)
      (by norm_num) (by norm_num) (by norm_num)

end Probability
end PercLib
