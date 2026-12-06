import Mathlib

/-!
# Binomial extinction tilt

## Main results

The extinction fixed point of a binomial generating function determines a
subcritical tilted parameter. This file records the scalar normalization
identities used in the regular-tree root law.
-/

namespace PercLib
namespace Probability

/-- The extinction tilt has positive normalizer and parameter, and its
complement is the correspondingly normalized closed-edge weight. -/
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
  have h_affine :
      1 - p + p * q * s = w * (1 - pStar + pStar * s) := by
    dsimp [w, pStar]
    have hw_ne : 1 - p + p * q ≠ 0 := ne_of_gt hw
    field_simp [hw_ne]
    ring
  calc
    (1 - p + p * q * s) ^ n / q =
        (w * (1 - pStar + pStar * s)) ^ n / q := by rw [h_affine]
    _ = (w ^ n * (1 - pStar + pStar * s) ^ n) / q := by rw [mul_pow]
    _ = (1 - pStar + pStar * s) ^ n := by
      rw [hq]
      field_simp [pow_ne_zero n (ne_of_gt hw)]
      ring

/-- The root binomial generating function has the same extinction tilt,
with the root degree exponent and normalizer. -/
theorem binomialExtinctionTilt_root_pgf (n : ℕ) {p q s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q)
    (hq : q = (1 - p + p * q) ^ n) :
    (1 - p + p * q * s) ^ (n + 1) /
        (1 - p + p * q) ^ (n + 1) =
      (1 - p * q / (1 - p + p * q) +
        (p * q / (1 - p + p * q)) * s) ^ (n + 1) := by
  have hw : 0 < 1 - p + p * q := by
    have hpq : 0 ≤ p * q := mul_nonneg hp0 hq0
    linarith
  let w : ℝ := 1 - p + p * q
  let pStar : ℝ := p * q / w
  have h_affine :
      1 - p + p * q * s = w * (1 - pStar + pStar * s) := by
    dsimp [w, pStar]
    have hw_ne : 1 - p + p * q ≠ 0 := ne_of_gt hw
    field_simp [hw_ne]
    ring
  calc
    (1 - p + p * q * s) ^ (n + 1) /
        (1 - p + p * q) ^ (n + 1) =
        (w * (1 - pStar + pStar * s)) ^ (n + 1) /
          w ^ (n + 1) := by rw [h_affine]
    _ = (w ^ (n + 1) * (1 - pStar + pStar * s) ^ (n + 1)) /
        w ^ (n + 1) := by rw [mul_pow]
    _ = (1 - pStar + pStar * s) ^ (n + 1) := by
      field_simp [pow_ne_zero (n + 1) (ne_of_gt hw)]
      ring

end Probability
end PercLib
