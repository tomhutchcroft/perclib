/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-05. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Theorem 24 and Section 4.6.
-/
module

public import PercLib.Models.Planar.Arms.HalfExtendability
public import PercLib.Models.Planar.Arms.HalfPlaneInnerRadius

/-!
# Half-plane arm exponents across half-annuli

For bond percolation on `ℤ²` at `p = 1/2`, the half-plane arm events `halfArmEvent σ z r R`
across the half-annulus between `B_r(z)` and `B_R(z)` have probability of order `(r / R)^k`, with
`k = 1` for two arms, open and dual, and `k = 2` for three arms, dual–open–dual or
open–dual–open, for `r₀ ≤ r < R` above a fixed inner radius `r₀` and at every centre. The lower
bounds are those of `HalfPlaneAnnuli.lean`; this file proves the upper bounds.

* **Upper bounds from the point.** Let `ρ ≥ 1` be above the threshold of the lower half of
  quasi-multiplicativity (`exists_law_halfArmEvent_mul_law_halfArmEvent_le`, with the crossing
  bounds at every scale of `exists_crossingBounds_half`). For `ρ < r < R`,
  `P(A⁺_σ(ρ, r)) P(A⁺_σ(r, R)) ≤ C₁ P(A⁺_σ(ρ, R))`; the comparison with the point
  (`exists_law_halfArmEvent_two_le_mul_law_halfArmEvent_zero` and its three-arm forms) gives
  `P(A⁺_σ(ρ, R)) ≤ C₂ P(A⁺_σ(0, R))`, the point bound gives `P(A⁺_σ(0, R)) ≤ C₃ / R^k`, and the
  lower bound across half-annuli gives `c (ρ / r)^k ≤ P(A⁺_σ(ρ, r))`. Dividing,
  `P(A⁺_σ(r, R)) ≤ (C₁ C₂ C₃ / (c ρ^k)) (r / R)^k`.

## Main results

* `exists_law_halfArmEvent_le_mul_div_pow`: for colours without two consecutive arms of one
  colour, a point upper bound of order `R^{-k}`, a lower bound of order `(r / R)^k` across
  half-annuli and the comparison with the point give an upper bound of order `(r / R)^k` across
  half-annuli.
* `exists_law_halfArmEvent_two_le_mul_div`: two arms, open and dual, across a half-annulus, with
  probability at most `C r / R`.
* `exists_law_halfArmEvent_three_le_mul_div_sq`,
  `exists_law_halfArmEvent_three_open_le_mul_div_sq`: three arms, dual–open–dual and
  open–dual–open, across a half-annulus, with probability at most `C (r / R)²`.
* `exists_halfArmEvent_two_mul_div_bounds`, `exists_halfArmEvent_three_mul_div_sq_bounds`,
  `exists_halfArmEvent_three_open_mul_div_sq_bounds`: the two-sided bounds.

## Implementation notes

* The thresholds `r₀` are not explicit: they come from quasi-multiplicativity.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site PercLib.Probability
open scoped ENNReal

namespace PercLib.Models.Planar

/-! ### Upper bounds across half-annuli -/

/-- **From the point to half-annuli, upper bound.** At `1/2`, for colours `σ` without two
consecutive arms of one colour, an upper bound `C / R^k` on the probability of the half-plane event
from the point `0` to distance `R`, a lower bound `c (r / R)^k` across half-annuli for `1 ≤ r < R`,
and, for every `r₀`, a comparison of the event from `B_{r₀}(z)` with the event from `z` give an
upper bound `C' (r / R)^k` across half-annuli for `r₀ ≤ r < R`, above a threshold `r₀` and at every
centre: by the lower half of quasi-multiplicativity at a fixed radius `ρ`,
`P(A⁺_σ(ρ, r)) P(A⁺_σ(r, R)) ≤ C₁ P(A⁺_σ(ρ, R))`. -/
theorem exists_law_halfArmEvent_le_mul_div_pow {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i l : Fin j, i.val + 1 = l.val → σ i ≠ σ l) {k : ℕ}
    (hup : ∃ C : ℝ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ R : ℕ, 1 ≤ R →
        (law q).real (halfArmEvent σ 0 0 R) ≤ C / R ^ k)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ (z : LatticeSite 2) (r R : ℕ), 1 ≤ r → r < R →
        c * ((r : ℝ) / R) ^ k ≤ (law q).real (halfArmEvent σ z r R))
    (hcomp : ∀ r₀ : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), r₀ < R →
        law q (halfArmEvent σ z r₀ R) ≤ C * law q (halfArmEvent σ z 0 R)) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (r R : ℕ),
        r₀ ≤ r → r < R →
        (law q).real (halfArmEvent σ z r R) ≤ C * ((r : ℝ) / R) ^ k := by
  obtain ⟨C₃, hC₃⟩ := hup
  obtain ⟨c, hc, hlow⟩ := hlow
  obtain ⟨cb, hcb⟩ := exists_crossingBounds_half
  obtain ⟨C₁, hC₁, r₁, hqm⟩ := exists_law_halfArmEvent_mul_law_halfArmEvent_le σ hσ cb
  obtain ⟨ρ, hρ1, hρr₁⟩ : ∃ ρ : ℕ, 1 ≤ ρ ∧ r₁ ≤ ρ := ⟨max r₁ 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C₂, hC₂, hcomp⟩ := hcomp ρ
  set X : ℝ := C₁.toReal * C₂.toReal * C₃ / (c * (ρ : ℝ) ^ k) with hX
  refine ⟨max X 1, lt_max_of_lt_right one_pos, ρ + 1, fun q hq z r R hr hrR => ?_⟩
  have h1 : (law q).real (halfArmEvent σ z ρ r) * (law q).real (halfArmEvent σ z r R) ≤
      C₁.toReal * (law q).real (halfArmEvent σ z ρ R) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC₁ (measure_ne_top _ _))
      (hqm q ⊤ (hcb q hq) z ρ r R hρr₁ (by omega) hrR.le le_top)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have h2 : (law q).real (halfArmEvent σ z ρ R) ≤
      C₂.toReal * (law q).real (halfArmEvent σ z 0 R) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC₂ (measure_ne_top _ _))
      (hcomp q hq z R (by omega))
    rwa [ENNReal.toReal_mul] at h
  have h3 : (law q).real (halfArmEvent σ z 0 R) ≤ C₃ / R ^ k := by
    rw [measureReal_def, law_halfArmEvent_eq_law_halfArmEvent_zero hq]
    exact hC₃ q hq R (by omega)
  have h4 : c * ((ρ : ℝ) / r) ^ k ≤ (law q).real (halfArmEvent σ z ρ r) :=
    hlow q hq z ρ r hρ1 (by omega)
  have hP : 0 ≤ (law q).real (halfArmEvent σ z r R) := measureReal_nonneg
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have key : (law q).real (halfArmEvent σ z r R) * (c * ((ρ : ℝ) / r) ^ k) ≤
      C₁.toReal * C₂.toReal * C₃ / R ^ k :=
    calc (law q).real (halfArmEvent σ z r R) * (c * ((ρ : ℝ) / r) ^ k)
        ≤ (law q).real (halfArmEvent σ z r R) * (law q).real (halfArmEvent σ z ρ r) :=
          mul_le_mul_of_nonneg_left h4 hP
      _ ≤ C₁.toReal * (law q).real (halfArmEvent σ z ρ R) := by rw [mul_comm]; exact h1
      _ ≤ C₁.toReal * (C₂.toReal * (C₃ / R ^ k)) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg)
      _ = C₁.toReal * C₂.toReal * C₃ / R ^ k := by ring
  calc (law q).real (halfArmEvent σ z r R)
      ≤ C₁.toReal * C₂.toReal * C₃ / R ^ k / (c * ((ρ : ℝ) / r) ^ k) := by
        rw [le_div_iff₀ (by positivity)]
        exact key
    _ = X * ((r : ℝ) / R) ^ k := by
        rw [hX, div_pow, div_pow]
        field_simp
    _ ≤ max X 1 * ((r : ℝ) / R) ^ k := by gcongr; exact le_max_left _ _

/-- **Two arms across a half-annulus, upper bound** (Nolin, Theorem 24(1) and Section 4.6). At
`1/2`, there is `r₀` such that for `r₀ ≤ r < R`, the probability that there are an open arm and,
counterclockwise after it, a dual arm in the upper half-plane through `z` from `B_r(z)` to the
boundary of `B_R(z)` is at most `C r / R`. -/
theorem exists_law_halfArmEvent_two_le_mul_div :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (r R : ℕ),
        r₀ ≤ r → r < R →
        (law q).real (halfArmEvent ![true, false] z r R) ≤ C * ((r : ℝ) / R) := by
  obtain ⟨_, C, _, _, h⟩ := exists_halfArmEvent_two_bounds
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_div_le_law_halfArmEvent_two
  obtain ⟨C', hC', r₀, h'⟩ := exists_law_halfArmEvent_le_mul_div_pow ![true, false] (by decide)
    (k := 1) ⟨C, fun q hq R hR => by rw [pow_one]; exact (h q hq R hR).2⟩
    ⟨c, hc, fun q hq z r R hr hrR => by rw [pow_one]; exact hlow q hq z r R hr hrR⟩
    exists_law_halfArmEvent_two_le_mul_law_halfArmEvent_zero
  exact ⟨C', hC', r₀, fun q hq z r R hr hrR => by
    simpa only [pow_one] using h' q hq z r R hr hrR⟩

/-- **Three arms across a half-annulus, dual–open–dual, upper bound** (Nolin, Theorem 24(2) and
Section 4.6). At `1/2`, there is `r₀` such that for `r₀ ≤ r < R`, the probability that there are a
dual arm, counterclockwise after it an open arm, and after that a dual arm in the upper half-plane
through `z` from `B_r(z)` to the boundary of `B_R(z)` is at most `C (r / R)²`. -/
theorem exists_law_halfArmEvent_three_le_mul_div_sq :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (r R : ℕ),
        r₀ ≤ r → r < R →
        (law q).real (halfArmEvent ![false, true, false] z r R) ≤ C * ((r : ℝ) / R) ^ 2 := by
  obtain ⟨_, C, _, _, h⟩ := exists_halfArmEvent_three_bounds
  exact exists_law_halfArmEvent_le_mul_div_pow _ (by decide)
    ⟨C, fun q hq R hR => (h q hq R hR).2⟩ exists_pos_mul_div_sq_le_law_halfArmEvent_three
    exists_law_halfArmEvent_three_le_mul_law_halfArmEvent_zero

/-- **Three arms across a half-annulus, open–dual–open, upper bound** (Nolin, Theorem 24(2) and
Section 4.6). At `1/2`, there is `r₀` such that for `r₀ ≤ r < R`, the probability that there are an
open arm, counterclockwise after it a dual arm, and after that an open arm in the upper half-plane
through `z` from `B_r(z)` to the boundary of `B_R(z)` is at most `C (r / R)²`. -/
theorem exists_law_halfArmEvent_three_open_le_mul_div_sq :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (r R : ℕ),
        r₀ ≤ r → r < R →
        (law q).real (halfArmEvent ![true, false, true] z r R) ≤ C * ((r : ℝ) / R) ^ 2 := by
  obtain ⟨_, C, _, _, h⟩ := exists_halfArmEvent_open_dual_open_bounds
  exact exists_law_halfArmEvent_le_mul_div_pow _ (by decide)
    ⟨C, fun q hq R hR => (h q hq R hR).2⟩ exists_pos_mul_div_sq_le_law_halfArmEvent_three_open
    exists_law_halfArmEvent_three_open_le_mul_law_halfArmEvent_zero

/-! ### Two-sided bounds -/

/-- **Two arms across a half-annulus, two-sided bounds** (Nolin, Theorem 24(1)). At `1/2`, there
is `r₀` such that for `r₀ ≤ r < R` and every centre `z`, the probability that there are an open arm
and, counterclockwise after it, a dual arm in the upper half-plane through `z` from `B_r(z)` to the
boundary of `B_R(z)` is between `c r / R` and `C r / R`. -/
theorem exists_halfArmEvent_two_mul_div_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (r R : ℕ),
        r₀ ≤ r → r < R →
        c * ((r : ℝ) / R) ≤ (law q).real (halfArmEvent ![true, false] z r R) ∧
          (law q).real (halfArmEvent ![true, false] z r R) ≤ C * ((r : ℝ) / R) := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_div_le_law_halfArmEvent_two
  obtain ⟨C, hC, r₀, hup⟩ := exists_law_halfArmEvent_two_le_mul_div
  exact ⟨c, C, hc, hC, max r₀ 1, fun q hq z r R hr hrR =>
    ⟨hlow q hq z r R (le_of_max_le_right hr) hrR, hup q hq z r R (le_of_max_le_left hr) hrR⟩⟩

/-- **Three arms across a half-annulus, dual–open–dual, two-sided bounds** (Nolin,
Theorem 24(2)). At `1/2`, there is `r₀` such that for `r₀ ≤ r < R` and every centre `z`, the
probability that there are a dual arm, counterclockwise after it an open arm, and after that a dual
arm in the upper half-plane through `z` from `B_r(z)` to the boundary of `B_R(z)` is between
`c (r / R)²` and `C (r / R)²`. -/
theorem exists_halfArmEvent_three_mul_div_sq_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (r R : ℕ),
        r₀ ≤ r → r < R →
        c * ((r : ℝ) / R) ^ 2 ≤ (law q).real (halfArmEvent ![false, true, false] z r R) ∧
          (law q).real (halfArmEvent ![false, true, false] z r R) ≤ C * ((r : ℝ) / R) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_div_sq_le_law_halfArmEvent_three
  obtain ⟨C, hC, r₀, hup⟩ := exists_law_halfArmEvent_three_le_mul_div_sq
  exact ⟨c, C, hc, hC, max r₀ 1, fun q hq z r R hr hrR =>
    ⟨hlow q hq z r R (le_of_max_le_right hr) hrR, hup q hq z r R (le_of_max_le_left hr) hrR⟩⟩

/-- **Three arms across a half-annulus, open–dual–open, two-sided bounds** (Nolin,
Theorem 24(2)). At `1/2`, there is `r₀` such that for `r₀ ≤ r < R` and every centre `z`, the
probability that there are an open arm, counterclockwise after it a dual arm, and after that an open
arm in the upper half-plane through `z` from `B_r(z)` to the boundary of `B_R(z)` is between
`c (r / R)²` and `C (r / R)²`. -/
theorem exists_halfArmEvent_three_open_mul_div_sq_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ r₀ : ℕ, ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (r R : ℕ),
        r₀ ≤ r → r < R →
        c * ((r : ℝ) / R) ^ 2 ≤ (law q).real (halfArmEvent ![true, false, true] z r R) ∧
          (law q).real (halfArmEvent ![true, false, true] z r R) ≤ C * ((r : ℝ) / R) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_div_sq_le_law_halfArmEvent_three_open
  obtain ⟨C, hC, r₀, hup⟩ := exists_law_halfArmEvent_three_open_le_mul_div_sq
  exact ⟨c, C, hc, hC, max r₀ 1, fun q hq z r R hr hrR =>
    ⟨hlow q hq z r R (le_of_max_le_right hr) hrR, hup q hq z r R (le_of_max_le_left hr) hrR⟩⟩

end PercLib.Models.Planar
