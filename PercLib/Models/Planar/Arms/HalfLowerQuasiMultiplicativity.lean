/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Section 4.5 (quasi-multiplicativity, Proposition 17) and
Section 4.6 (the half-plane versions).
-/
module

public import PercLib.Models.Planar.Arms.HalfMotionPlan
public import PercLib.Models.Planar.Arms.HalfOuterArmSeparation
public import PercLib.Models.Planar.Arms.HalfTwoSidedGluing
public import PercLib.Models.Planar.Arms.LowerQuasiMultiplicativity

/-!
# The lower half of quasi-multiplicativity in the half-plane: step S

Nolin's quasi-multiplicativity, lower half, for the arms of the half-plane `{v | z₁ ≤ v₁}`:
`π⁺(r₁, r₂) π⁺(r₂, r₃) ≤ C π⁺(r₁, r₃)` for colour sequences without two consecutive arms of one
colour, uniformly under crossing bounds. This file proves its main step, as
`LowerQuasiMultiplicativity.lean` does in the plane: a family of arms of the half-plane separated
at the outer boundary of `B_{⌊ρ/5⌋}(z)` (Theorem 11's outer half in the half-plane) and the far
family of arms of the half-plane separated at the inner boundary of `B_ρ(z)` glue into arms of
the half-plane from `B_r(z)` to `∂B_{R₃}(z)` at a constant cost.

The proof is the plane's, with three changes.

* **No rotation of the indices.** The arms of the half-plane land in increasing order, so their
  inner positions increase too (`strictMono_innerPos_of_half`), which is the linear order of the
  motion plan; two arms of one colour are twice as far apart by `two_mul_le_abs_sub_half`.
* **No start on the bottom side.** A start of an arm of the half-plane is in the half-plane, so it
  is not on the bottom side of `B_ρ(z)`; the lifted sides of the motion plan are then in `[1, 3]`.
* **Margins from the line.** The far family asks the starts on the two half-sides to be at least
  `N + 1` above the line, which gives the windows on the half-sides the margins from the line that
  the motion plan in the half-plane and the two-sided gluing in the half-plane ask for.

The arithmetic of the scales (`step_scales`, `step_scales_outer`, `step_bound_S`,
`step_bounds_core`, `step_bounds_budget`, `step_bounds_bins`), the bins (`exists_bin_assignment`)
and the side facts (`exists_side_data`, `side_facts_single`, `side_facts_pair`) are those of the
plane: the motion plan in the half-plane runs `12 j` rounds of turns, so its budget is the plane's
term by term.

## Main results

* `exists_pos_mul_le_law_of_plan_two_sided_half`: the motion plan in the half-plane carries a
  family separated at the outer boundary of `B_{R₀}(z)` into windows aligned with the starts of a
  family separated at the inner boundary of `B_ρ(z)`, and the two-sided gluing in the half-plane
  joins them.
* `exists_pos_mul_le_law_of_far_bins_half`: the same for a far inner family with starts in given
  bins.
* `exists_law_mul_law_far_le_inner_half`: step S for a first family with inner positions in
  windows `J`.
* `exists_law_mul_law_far_le_half`: **step S in the half-plane**,
  `π⁺(r, ⌊ρ / 5⌋) P(far inner family at ρ) ≤ C π⁺(r, R₃)`.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site
open scoped ENNReal

namespace PercLib.Models.Planar

section Core

variable {j : ℕ}

/-- **The motion plan into aligned windows followed by the two-sided gluing, in the half-plane.**
For a colour sequence `σ` without two consecutive arms of one colour and integers `Ap`, `At`, `n`
there is `c₀ > 0` such that for every law with crossing bounds `c` up to scale `L` the following
holds. A family of arms of the half-plane separated at the outer boundary of `B_{R₀}(z)`
(separation `s₀` from each other, the corners and the line, fences `(2u, u)`, inner positions in
`J`) is carried by the motion plan in the half-plane (`exists_pos_le_law_half_target_windows`,
`12 j` rounds of turns, unit `u`, jog bound `D`, rooms `Sp`, `Gp`, `Q`) to `∂B_R(z)`, ending in
the windows `[x i, x i + B]` on the sides `t i` (in the linear order from the right side encoded
by `lamT ∈ [1, 3]`) with fences `(M₁, K₁)`; there it is glued
(`exists_pos_le_law_two_sided_of_colour_half`, corridors `[x i, x i + W]`, `ρ ≤ R + At W`) to a
family of arms of the half-plane separated at the inner boundary of `B_ρ(z)` (separation `s'`,
fences `(m', k')`) with starts in the windows `[x i, x i + bw]`:
`c₀ P(first) P(second) ≤ P(arms of the half-plane from B_r(z) to ∂B_{R₃}(z) with inner positions
in J)`. The hypotheses are those of the plane's `exists_pos_mul_le_law_of_plan_two_sided`, with
`lamT ≥ 1` and the margins of the windows off the top side from the line (`Sp + Q + 2u + M₁ + u + 1`
for the plan, `2S` for the gluing); they are passed through (the reason for their number) and the
arithmetic is done by the callers. -/
theorem exists_pos_mul_le_law_of_plan_two_sided_half (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) (Ap At n : ℕ) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2)
      (r R₀ R ρ R₃ u D Sp Gp Q B M₁ K₁ W S m' k' bw : ℕ) (s₀ s' : ℝ) (J : Fin j → Set ℤ)
      (t : Fin j → Fin 4) (lamT x : Fin j → ℤ),
      1 ≤ u → 2 ≤ M₁ → u + K₁ ≤ M₁ → u + 2 * u ≤ Ap * (2 * u - 1) →
      u + 2 * K₁ ≤ Ap * (M₁ - 1) → u + 2 * D + 2 * (2 * u) + 2 * u + 3 ≤ Sp →
      Sp + 2 * (12 * j) * u ≤ Gp → u + 2 * (2 * u) + 2 * K₁ + 3 ≤ Q →
      ((2 * Gp + 4 * u + 2 : ℕ) : ℝ) ≤ s₀ → r + 2 * u + 1 < R₀ →
      R₀ + 12 * j * (Gp + 2 * u + u + 1) + n * (2 * (2 * u) + u + 1) + (2 * u + M₁ + u + 1) ≤ R →
      2 * R + 2 ≤ Ap * u → (R₃ : ℕ∞) ≤ L → 2 * R + 2 * n + n * u ≤ n * D →
      n + (2 * (12 * j) + 2 * n + 3) * u ≤ B →
      (∀ i, 1 ≤ lamT i ∧ lamT i ≤ 3 ∧ (lamT i + ((t i : ℕ) : ℤ)) % 4 = 2) →
      (∀ i l, i ≤ l → lamT i ≤ lamT l) →
      (∀ i, (if t i = 0 ∨ t i = 2 then z 0 else z 1) - R + (Sp + Q + 2 * u + M₁ + u + 1) ≤ x i ∧
        x i + B + (Sp + Q + 2 * u + M₁ + u + 1) ≤ (if t i = 0 ∨ t i = 2 then z 0 else z 1) + R) →
      (∀ i, t i ≠ 0 → z 1 + (Sp + Q + 2 * u + M₁ + u + 1) ≤ x i) →
      (∀ i l, i < l → t i = t l → (t i = 1 ∨ t i = 2 → x i + B + Sp + Q ≤ x l) ∧
        (t i = 0 ∨ t i = 3 → x l + B + Sp + Q ≤ x i)) →
      1 ≤ W → W ≤ K₁ → W ≤ k' → k' ≤ m' → M₁ + K₁ + m' + k' + 2 ≤ S → M₁ + 1 ≤ Q →
      2 * (m' : ℝ) + 2 ≤ s' → r + M₁ + 1 < R → R + M₁ + K₁ + 1 + m' + k' + 1 < ρ →
      ρ + m' + 1 < R₃ → ρ ≤ R + At * W → B ≤ K₁ → bw ≤ k' →
      (∀ i, (if t i = 0 ∨ t i = 2 then z 0 else z 1) - R + 2 * S ≤ x i ∧
        x i + W + 2 * S ≤ (if t i = 0 ∨ t i = 2 then z 0 else z 1) + R) →
      (∀ i, t i ≠ 0 → z 1 + 2 * S ≤ x i) →
      (∀ i k, i ≠ k → σ i = σ k → t i = t k → x i + W + 2 * S < x k ∨ x k + W + 2 * S < x i) →
      (∀ i k, i ≠ k → t i = t k → x i + W + (M₁ + K₁ + m' + k' + 2) < x k ∨
        x k + W + (M₁ + K₁ + m' + k' + 2) < x i) →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
        (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z r (z - R₀) (z + R₀) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₀) (z + R₀) (σ i) (γ i)) ∧
        ArmsOuterSeparated ω σ z R₀ s₀ (2 * u) u γ ∧
        (∀ i, 6 * (R₀ : ℝ) + s₀ ≤ landingPos (z - R₀) (z + R₀) (σ i) (γ i) ∧
          (landingPos (z - R₀) (z + R₀) (σ i) (γ i) : ℝ) + s₀ ≤ 14 * R₀) ∧
        ∀ i, innerPos z r (σ i) (γ i) ∈ J i} *
      law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
        (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z ρ (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
        ArmsInnerSeparated ω σ z ρ s' m' k' γ ∧ ∀ i, a i ∈ {a : LatticeSite 2 |
          (t i = 0 ∧ a 1 = z 1 + ρ ∧ x i ≤ a 0 ∧ a 0 ≤ x i + bw) ∨
          (t i = 1 ∧ a 0 = z 0 + ρ ∧ x i ≤ a 1 ∧ a 1 ≤ x i + bw) ∨
          (t i = 2 ∧ a 1 = z 1 - ρ - cond (σ i) 0 1 ∧ x i ≤ a 0 ∧ a 0 ≤ x i + bw) ∨
          (t i = 3 ∧ a 0 = z 0 - ρ - cond (σ i) 0 1 ∧ x i ≤ a 1 ∧ a 1 ≤ x i + bw)}} ≤
      law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
  obtain ⟨c₁, hc₁, hplan⟩ :=
    exists_pos_le_law_half_target_windows σ hσ c Ap n (12 * j) (by omega)
  obtain ⟨c₂, hc₂, hglue⟩ := exists_pos_le_law_two_sided_of_colour_half σ hσ c At
  refine ⟨c₂ * c₁, ENNReal.mul_pos hc₂.ne' hc₁.ne', ?_⟩
  intro q L hCB z r R₀ R ρ R₃ u D Sp Gp Q B M₁ K₁ W S m' k' bw s₀ s' J t lamT x hu hM₁ huK
    hAp1 hAp2 hSp hGp hQ hs₀ hrR₀ hR₀R hApR hL hD hB hlamT hlamT2 hcor hline hgap hW hWK hWk hkm
    hS hMQ hs' hrR hRρ hρR₃ hAt hBK hbk hcor2 hline2 hgap2 hgap3
  have hRR₃ : R ≤ R₃ := by omega
  have hRL : (R : ℕ∞) ≤ L := le_trans (by exact_mod_cast hRR₃) hL
  have hWL : (W : ℕ∞) ≤ L := le_trans (by exact_mod_cast (show W ≤ R₃ by omega)) hL
  -- no window on the bottom side: the lifted sides are in `[1, 3]`
  have hbot : ∀ i, t i ≠ 2 := fun i h => by
    rcases side_of_lift_half (hlamT i).2.2 ⟨(hlamT i).1, (hlamT i).2.1⟩ with
      ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [h] at e <;> exact absurd e (by decide)
  have h₁ := hplan q L hCB z r R₀ R u (2 * u) u M₁ K₁ D Sp Gp Q B s₀ J t lamT x
    (fun i => x i + B) hu le_rfl (by omega) hM₁ huK hAp1 hAp2 hSp hGp hQ hs₀ hrR₀ hR₀R hApR hRL
    hD hB hlamT hlamT2 (fun i => by have := hcor i; push_cast; constructor <;> omega)
    (fun i hi => by have := hline i hi; push_cast; omega) (fun i => le_rfl)
    (fun i l hil ht => by
      obtain ⟨h₁, h₂⟩ := hgap i l hil ht
      exact ⟨fun h => by have := h₁ h; omega, fun h => by have := h₂ h; omega⟩)
  have hs : 2 * (M₁ : ℝ) + 1 ≤ ((2 * (Q : ℤ) - 1 : ℤ) : ℝ) := by
    have : (2 * (M₁ : ℤ) + 1) ≤ 2 * (Q : ℤ) - 1 := by omega
    exact_mod_cast this
  have h₂ := hglue q L hCB z r R ρ R₃ W M₁ K₁ m' k' S ((2 * (Q : ℤ) - 1 : ℤ) : ℝ) s' J t x x
    (fun i => x i + B) x (fun i => x i + bw) hW hWK (by omega) hWk hkm hS hs hs' hrR hRρ hρR₃
    hAt hWL (fun i => ⟨by omega, by omega, by omega, by omega⟩) hcor2 hgap2 hgap3 hbot hline2
  refine le_trans ?_ h₂
  rw [mul_assoc c₂ c₁]
  refine mul_le_mul' (mul_le_mul' le_rfl (h₁.trans (measure_mono ?_))) le_rfl
  -- the gluing does not ask for the separation of the landing positions from the line
  rintro ω ⟨a, b, γ, e₁, e₂, e₃, e₄, e₅, -, e₆, e₇⟩
  exact ⟨a, b, γ, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩

/-! ### One bin assignment -/

/-- **Step S for one bin assignment, in the half-plane.** For a colour sequence `σ` without two
consecutive arms of one colour and integers `Ap`, `At`, `n` there is `c₀ > 0` such that for every
law with crossing bounds `c` up to scale `L`: the separated event of the half-plane at the outer
boundary of `B_{R₀}(z)` (fences `(2u, u)`) and the family of arms of the half-plane separated at
the inner boundary of `B_ρ(z)` (separation `s'`, fences `(m', k')`) whose starts are at least
`N + 1` from the corners and from the line (`z₁ + N + 1 ≤ a₁` on the half-sides) and lie in the
windows `[x i, x i + k']` of the sides `t i` satisfy `c₀ P(first) P(second) ≤ π⁺(r, R₃)`. A
witness of the second event fixes the order of the windows: the inner positions of its arms
increase (`strictMono_innerPos_of_half`), which is the linear order of the motion plan, no start
is on the bottom side, and the windows have the margins, the margins from the line and the gaps
that `exists_pos_mul_le_law_of_plan_two_sided_half` asks for (corridor width `W = u`,
`S = M₁ + K₁ + m' + k' + 2`, `R + S + 1 = ρ`) once `m'` and `N` are large against the other
parameters (the last seven inequalities). The parameters and the hypotheses are those of the
plane's `exists_pos_mul_le_law_of_far_bins`, passed through (the reason for their number); the
arithmetic is done by the caller. -/
theorem exists_pos_mul_le_law_of_far_bins_half (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) (Ap At n : ℕ) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2)
      (r R₀ R ρ R₃ N u D Sp Gp Q B M₁ K₁ S m' k' : ℕ) (s₀ s' : ℝ) (t : Fin j → Fin 4)
      (x : Fin j → ℤ) (J : Fin j → Set ℤ),
      1 ≤ u → 2 ≤ M₁ → u + K₁ ≤ M₁ → u + 2 * u ≤ Ap * (2 * u - 1) →
      u + 2 * K₁ ≤ Ap * (M₁ - 1) → u + 2 * D + 2 * (2 * u) + 2 * u + 3 ≤ Sp →
      Sp + 2 * (12 * j) * u ≤ Gp → u + 2 * (2 * u) + 2 * K₁ + 3 ≤ Q →
      ((2 * Gp + 4 * u + 2 : ℕ) : ℝ) ≤ s₀ → r + 2 * u + 1 < R₀ →
      R₀ + 12 * j * (Gp + 2 * u + u + 1) + n * (2 * (2 * u) + u + 1) + (2 * u + M₁ + u + 1) ≤ R →
      2 * R + 2 ≤ Ap * u → (R₃ : ℕ∞) ≤ L → 2 * R + 2 * n + n * u ≤ n * D →
      n + (2 * (12 * j) + 2 * n + 3) * u ≤ B →
      u ≤ K₁ → u ≤ k' → k' ≤ m' → S = M₁ + K₁ + m' + k' + 2 → R + S + 1 = ρ → M₁ + 1 ≤ Q →
      4 * (m' : ℝ) ≤ s' → 2 * (m' : ℝ) + 2 ≤ s' → 1 ≤ m' → r + M₁ + 1 < R →
      2 * ρ + 2 ≤ R₃ → ρ ≤ R + At * u → B ≤ K₁ →
      2 * (B + Sp + Q + k') + 1 ≤ 4 * m' → 2 * (u + S + 1 + k') + 1 ≤ 4 * m' →
      2 * (u + 2 * S + 1 + k') + 1 ≤ 8 * m' →
      S + 1 + (Sp + Q + 2 * u + M₁ + u + 1) + k' ≤ N →
      S + 1 + (Sp + Q + 2 * u + M₁ + u + 1) + B ≤ N → 3 * S + k' ≤ N → u + 3 * S ≤ N →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R₀) (z + R₀) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R₀) (z + R₀) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R₀ s₀ (2 * u) u γ ∧
          (∀ i, 6 * (R₀ : ℝ) + s₀ ≤ landingPos (z - R₀) (z + R₀) (σ i) (γ i) ∧
            (landingPos (z - R₀) (z + R₀) (σ i) (γ i) : ℝ) + s₀ ≤ 14 * R₀) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} *
        law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z ρ (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
          ArmsInnerSeparated ω σ z ρ s' m' k' γ ∧
          (∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
            (z 1 + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ)) ∧
          ∀ i, (t i = 0 ∧ a i 1 = z 1 + ρ ∧ x i ≤ a i 0 ∧ a i 0 ≤ x i + k') ∨
            (t i = 1 ∧ a i 0 = z 0 + ρ ∧ x i ≤ a i 1 ∧ a i 1 ≤ x i + k') ∨
            (t i = 2 ∧ a i 1 = z 1 - ρ - cond (σ i) 0 1 ∧ x i ≤ a i 0 ∧ a i 0 ≤ x i + k') ∨
            (t i = 3 ∧ a i 0 = z 0 - ρ - cond (σ i) 0 1 ∧ x i ≤ a i 1 ∧ a i 1 ≤ x i + k')} ≤
      law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
  classical
  obtain ⟨c₀, hc₀, hstep⟩ := exists_pos_mul_le_law_of_plan_two_sided_half σ hσ c Ap At n
  refine ⟨c₀, hc₀, ?_⟩
  intro q L hCB z r R₀ R ρ R₃ N u D Sp Gp Q B M₁ K₁ S m' k' s₀ s' t x J hu hM₁ huK hAp1 hAp2 hSp
    hGp hQ hs₀ hrR₀ hR₀R hApR hL hD hB huK₁ huk hkm hS hRS hMQ hs'4 hs' hm1 hrR h2ρ hAt hBK hP1
    hP2 hP3 hP4 hP5 hP6 hP7
  refine mul_measure_le_of_nonempty fun hne => ?_
  obtain ⟨ω₀, a, b, γ, hγ, hd, hH, ho, hsep, hfar, hbin⟩ := hne
  have hB3 : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆ Icc (z - R₃ + 1) (z + R₃ - 1) :=
    Icc_subset_Icc (fun i => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
      omega) fun i => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
      omega
  -- the far condition of the half-plane implies the plane's
  have hfar' : ∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
      (z 1 - ρ + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ) :=
    fun i => (hfar i).imp id fun h => ⟨by omega, h.2⟩
  choose y hy1 hy2 hdat using fun i => exists_side_data (N := N) (hγ i) hB3 (hbin i) (hfar' i)
  have hd01 : ∀ i, (0 : ℤ) ≤ cond (σ i) 0 1 ∧ (cond (σ i) 0 1 : ℤ) ≤ 1 := fun i => by
    cases σ i <;> simp
  -- no start on the bottom side: the starts are in the half-plane
  have hbot : ∀ i, t i ≠ 2 := by
    intro i ht
    have ha := hH i (a i) (γ i).start_mem_support
    have hdi := hd01 i
    rcases hbin i with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, e, -⟩ | ⟨h, -⟩
    · exact absurd (h.symm.trans ht) (by decide)
    · exact absurd (h.symm.trans ht) (by decide)
    · omega
    · exact absurd (h.symm.trans ht) (by decide)
  -- the starts on the half-sides are at least `N + 1` above the line
  have hlineN : ∀ i, t i ≠ 0 → z 1 + N + 1 ≤ x i + k' := by
    intro i ht0
    have hdi := hd01 i
    rcases hbin i with ⟨h, -⟩ | ⟨-, e, hx1, hx2⟩ | ⟨h, -⟩ | ⟨-, e, hx1, hx2⟩
    · exact absurd h ht0
    · rcases hfar i with hf | hf <;> omega
    · exact absurd h (hbot i)
    · rcases hfar i with hf | hf <;> omega
  -- the separation of the inner positions, in integers
  have hsepZ : ∀ i k, i ≠ k →
      (4 * m' : ℤ) ≤ |innerPos z ρ (σ i) (γ i) - innerPos z ρ (σ k) (γ k)| := by
    intro i k hik
    have h := hs'4.trans (hsep.1 i k hik)
    have h' : ((4 * m' : ℤ) : ℝ) ≤
        ((|innerPos z ρ (σ i) (γ i) - innerPos z ρ (σ k) (γ k)| : ℤ) : ℝ) := by
      push_cast at h ⊢
      exact h
    exact_mod_cast h'
  -- the inner positions increase with the index
  have hmono : StrictMono fun i => innerPos z ρ (σ i) (γ i) :=
    strictMono_innerPos_of_half (by omega) hγ hd hH ho
  have hsep2 : ∀ i k, i ≠ k → σ i = σ k →
      2 * (4 * m' : ℤ) ≤ |innerPos z ρ (σ i) (γ i) - innerPos z ρ (σ k) (γ k)| :=
    fun i k hik hσik => two_mul_le_abs_sub_half hσ hmono hsepZ hik hσik
  have hpair : ∀ i k, innerPos z ρ (σ i) (γ i) < innerPos z ρ (σ k) (γ k) → ∀ D' G : ℤ,
      D' ≤ |innerPos z ρ (σ i) (γ i) - innerPos z ρ (σ k) (γ k)| → 1 ≤ D' →
      2 * (G + k') + 1 ≤ D' →
      (((6 - (t i : ℕ)) % 4 : ℕ) : ℤ) ≤ (((6 - (t k : ℕ)) % 4 : ℕ) : ℤ) ∧
      (t i = t k → (t i = 1 ∨ t i = 2 → x i + G ≤ x k) ∧ (t i = 0 ∨ t i = 3 → x k + G ≤ x i)) := by
    intro i k hlt D' G hDle hD1 hG
    rw [abs_of_neg (by omega)] at hDle
    exact side_facts_pair ⟨hy1 i, hy2 i⟩ ⟨hy1 k, hy2 k⟩ (hd01 i) (hd01 k) (hdat i) (hdat k)
      (by omega) hD1 hG
  have hlamT : ∀ i, 1 ≤ (((6 - (t i : ℕ)) % 4 : ℕ) : ℤ) ∧
      (((6 - (t i : ℕ)) % 4 : ℕ) : ℤ) ≤ 3 ∧
      ((((6 - (t i : ℕ)) % 4 : ℕ) : ℤ) + ((t i : ℕ) : ℤ)) % 4 = 2 := fun i => by
    have hti : (t i : ℕ) ≠ 2 := fun h => hbot i (Fin.ext h)
    have := (t i).isLt
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hlamT2 : ∀ i l : Fin j, i ≤ l →
      (((6 - (t i : ℕ)) % 4 : ℕ) : ℤ) ≤ (((6 - (t l : ℕ)) % 4 : ℕ) : ℤ) := by
    intro i l hil
    rcases hil.lt_or_eq with hil | rfl
    · exact (hpair _ _ (hmono hil) (4 * m') 0 (hsepZ _ _ hil.ne) (by omega) (by omega)).1
    · exact le_rfl
  have hcor : ∀ i, (if t i = 0 ∨ t i = 2 then z 0 else z 1) - R +
      (Sp + Q + 2 * u + M₁ + u + 1) ≤ x i ∧
      x i + B + (Sp + Q + 2 * u + M₁ + u + 1) ≤ (if t i = 0 ∨ t i = 2 then z 0 else z 1) + R :=
    fun i => by
      obtain ⟨-, h, -⟩ := side_facts_single ⟨hy1 i, hy2 i⟩ (hdat i) hRS hP4 hP5 hP6 hP7
      push_cast at h
      exact h
  have hcor2 : ∀ i, (if t i = 0 ∨ t i = 2 then z 0 else z 1) - R + 2 * S ≤ x i ∧
      x i + u + 2 * S ≤ (if t i = 0 ∨ t i = 2 then z 0 else z 1) + R :=
    fun i => (side_facts_single ⟨hy1 i, hy2 i⟩ (hdat i) hRS hP4 hP5 hP6 hP7).2.2
  have hgap : ∀ i l, i < l → t i = t l → (t i = 1 ∨ t i = 2 → x i + B + Sp + Q ≤ x l) ∧
      (t i = 0 ∨ t i = 3 → x l + B + Sp + Q ≤ x i) := by
    intro i l hil htl
    obtain ⟨-, h⟩ := hpair _ _ (hmono hil) (4 * m') ((B : ℤ) + Sp + Q) (hsepZ _ _ hil.ne)
      (by omega) (by omega)
    obtain ⟨h1, h2⟩ := h htl
    exact ⟨fun h' => by have := h1 h'; omega, fun h' => by have := h2 h'; omega⟩
  -- the gaps between any two windows on one side, in either order
  have hgapG : ∀ i k, i ≠ k → t i = t k → ∀ D' G : ℤ,
      D' ≤ |innerPos z ρ (σ i) (γ i) - innerPos z ρ (σ k) (γ k)| → 1 ≤ D' →
      2 * (G + k') + 1 ≤ D' → x i + G ≤ x k ∨ x k + G ≤ x i := by
    intro i k hik htk D' G hDle hD1 hG
    rcases lt_or_gt_of_ne (hmono.injective.ne hik) with hlt | hlt
    · obtain ⟨-, h⟩ := hpair _ _ hlt D' G hDle hD1 hG
      obtain ⟨h1, h2⟩ := h htk
      by_cases h12 : t i = 1 ∨ t i = 2
      · exact Or.inl (h1 h12)
      · exact Or.inr (h2 (by omega))
    · obtain ⟨-, h⟩ := hpair _ _ hlt D' G (by rw [abs_sub_comm]; exact hDle) hD1 hG
      obtain ⟨h1, h2⟩ := h htk.symm
      by_cases h12 : t k = 1 ∨ t k = 2
      · exact Or.inr (h1 h12)
      · exact Or.inl (h2 (by omega))
  have hgap3 : ∀ i k, i ≠ k → t i = t k → x i + u + (M₁ + K₁ + m' + k' + 2) < x k ∨
      x k + u + (M₁ + K₁ + m' + k' + 2) < x i := by
    intro i k hik htk
    have h := hgapG i k hik htk (4 * m') ((u : ℤ) + S + 1) (hsepZ _ _ hik) (by omega) (by omega)
    omega
  have hgap2 : ∀ i k, i ≠ k → σ i = σ k → t i = t k → x i + u + 2 * S < x k ∨
      x k + u + 2 * S < x i := by
    intro i k hik hσik htk
    have h := hgapG i k hik htk (8 * m') ((u : ℤ) + 2 * S + 1)
      (by
        have := hsep2 _ _ hik hσik
        omega) (by omega) (by omega)
    omega
  -- the core step
  have key := hstep q L hCB z r R₀ R ρ R₃ u D Sp Gp Q B M₁ K₁ u S m' k' k' s₀ s' J t
    (fun i => (((6 - (t i : ℕ)) % 4 : ℕ) : ℤ)) x hu hM₁ huK hAp1 hAp2 hSp hGp hQ hs₀ hrR₀ hR₀R
    hApR hL hD hB hlamT hlamT2 hcor (fun i hi => by have := hlineN i hi; omega) hgap hu huK₁ huk
    hkm (by omega) hMQ hs' hrR (by omega) (by omega) hAt hBK le_rfl hcor2
    (fun i hi => by have := hlineN i hi; omega) hgap2 hgap3
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) key
  rintro ω ⟨a, b, γ, e₁, e₂, e₃, e₄, e₅, -, e₆⟩
  exact ⟨a, b, γ, e₁, e₂, e₃, e₄, e₅, e₆⟩

end Core

/-! ### Step S -/

section StepS

variable {j : ℕ}

/-- **Step S with inner windows, in the half-plane** (the first family at `⌊ρ / 5⌋`, separated at
its outer boundary with inner positions in windows `J`, against the far inner family at `ρ`). For a
colour sequence `σ` without two consecutive arms of one colour, `0 < η ≤ 1 / 256` and `w ≥ 7` there
are `C < ⊤`, an integer `n ≥ 1000 (j + 1)²` and `r₀` such that for every law with crossing bounds
`c` up to scale `L`, `2ρ + 1 = wN`, `r₀ ≤ r`, `40 r ≤ ρ`, `2ρ + 2 ≤ R₃ ≤ L` and all windows `J`:
`P(first family of the half-plane at R₀ = ⌊ρ / 5⌋, separated at scale 2Q - 1 from each other, the
corners and the line, with fences (2u, u), u = ⌊R₀ / n²⌋, Q = (64 n + 24 j + 24) u, inner positions
in J) P(far inner family of the half-plane at ρ) ≤ C P(arms of the half-plane from B_r(z) to
∂B_{R₃}(z) with inner positions in J)`. The far inner family is separated at the inner boundary of
`B_ρ(z)` with the parameters of the inner step (`4 √η N`, `⌊√η N⌋`, `⌊η N⌋`), and its starts are at
least `N + 1` from the corners of `B_ρ(z)` and from the line.

Proof: that of the plane's `exists_law_mul_law_far_le_inner`, with the same scales
(`n = 1000 (j + 1)² (w + 1) ⌈1 / √η⌉`, bins of width `⌊η N⌋ + 1`, `NB = w ⌈1 / √η⌉²`) and
`exists_pos_mul_le_law_of_far_bins_half` for each assignment of bins. -/
theorem exists_law_mul_law_far_le_inner_half (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 256) {w : ℕ} (hw : 7 ≤ w) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ n : ℕ, 1000 * (j + 1) * (j + 1) ≤ n ∧ ∃ r₀ : ℕ,
      ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N ρ R₀ R₃ : ℕ) (J : Fin j → Set ℤ),
      2 * ρ + 1 = w * N → R₀ = ρ / 5 → r₀ ≤ r → 40 * r ≤ ρ → 2 * ρ + 2 ≤ R₃ → (R₃ : ℕ∞) ≤ L →
      law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
        (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z r (z - R₀) (z + R₀) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₀) (z + R₀) (σ i) (γ i)) ∧
        ArmsOuterSeparated ω σ z R₀
          ((2 * (((64 * n + 24 * j + 24) * (R₀ / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
          (2 * (R₀ / (n * n))) (R₀ / (n * n)) γ ∧
        (∀ i, 6 * (R₀ : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R₀ / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
            ℝ) ≤ landingPos (z - R₀) (z + R₀) (σ i) (γ i) ∧
          (landingPos (z - R₀) (z + R₀) (σ i) (γ i) : ℝ) +
            ((2 * (((64 * n + 24 * j + 24) * (R₀ / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R₀) ∧
        ∀ i, innerPos z r (σ i) (γ i) ∈ J i} *
      law q {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z ρ (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
        ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ γ ∧
        ∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
          (z 1 + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ)} ≤
        C * law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
  classical
  -- the integer scale `E ≥ 1 / √η` and the unit `n`
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈1 / Real.sqrt η⌉₊ := ⟨_, rfl⟩
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hEs : 1 ≤ (E : ℝ) * Real.sqrt η := by
    have : 1 / Real.sqrt η ≤ E := hE ▸ Nat.le_ceil _
    rw [div_le_iff₀ hs] at this
    exact this
  have hE1 : 1 ≤ E := by
    rw [hE, Nat.one_le_ceil_iff]
    positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 1000 * (j + 1) * (j + 1) * (w + 1) * E := ⟨_, rfl⟩
  have hn' : 1000 * (j + 1) * (j + 1) ≤ n := by
    rw [hn]
    calc 1000 * (j + 1) * (j + 1) = 1000 * (j + 1) * (j + 1) * 1 * 1 := by ring
      _ ≤ 1000 * (j + 1) * (j + 1) * (w + 1) * E := by gcongr; omega
  obtain ⟨c₀, hc₀, hbin⟩ := exists_pos_mul_le_law_of_far_bins_half σ hσ c (32 * (n * n) + 2)
    (4 * (n * n) + 6 * n + 72 * j + 15) n
  obtain ⟨NB, hNB⟩ : ∃ NB : ℕ, NB = w * (E * E) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, d = min c₀ 1 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := (hd ▸ lt_min hc₀ one_pos).ne'
  have hdt : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hd ▸ min_le_right _ _)
  have hdc : d ≤ c₀ := hd ▸ min_le_left _ _
  refine ⟨(4 * NB : ℝ≥0∞) ^ j * d⁻¹, ENNReal.mul_ne_top (ENNReal.pow_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top NB)))
      (ENNReal.inv_ne_top.2 hd0), n, hn', n * (n * n) + w * (E * E) + 1, ?_⟩
  intro q L hCB z r N ρ R₀ R₃ J hρ hR₀ hr hrρ h2ρ hL
  have hr₂ : n * (n * n) + w * (E * E) + 1 ≤ r := hr
  -- the scales
  have hbig : 5 * (n * (n * n)) ≤ ρ := by omega
  have hNE : E * E ≤ N := by
    have h2 : w * (E * E) ≤ w * N := by omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  obtain ⟨hm1, hm2, hk1, hk2, -, hs4, hs2⟩ := floor_sqrt_mul_bounds hη hη1 hEs hNE
  set m := ⌊Real.sqrt η * N⌋₊ with hm
  set k := ⌊η * N⌋₊ with hk
  obtain ⟨u, hu⟩ : ∃ u, u = R₀ / (n * n) := ⟨_, rfl⟩
  obtain ⟨hn1, hnwE, hnu, hb2, hb4, hk1', hNm, hNk, huR, h5R₀, hρu⟩ :=
    step_scales hn hE1 hρ hR₀ hu hm1 hk1 hbig hNE
  obtain ⟨hn1000, -, hu1, -, -, -, -, -, -, -⟩ := step_products (Rn := 0) hn1 hnu
  have h7N : 7 * N ≤ 2 * ρ + 1 := by rw [hρ]; exact Nat.mul_le_mul_right N hw
  have hR₀' : ρ < 5 * R₀ + 5 := by omega
  -- the bins
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 × Fin NB → ℤ, ∀ p, X p =
      (if p.1 = 0 ∨ p.1 = 2 then z 0 else z 1) - ρ - 1 + ((p.2 : ℕ) : ℤ) * (k + 1) :=
    ⟨fun p => (if p.1 = 0 ∨ p.1 = 2 then z 0 else z 1) - ρ - 1 + ((p.2 : ℕ) : ℤ) * (k + 1),
      fun _ => rfl⟩
  have hB3 : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆ Icc (z - R₃ + 1) (z + R₃ - 1) :=
    Icc_subset_Icc (fun i => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
      omega) fun i => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
      omega
  have hNB' : 2 * ρ + 1 < NB * (k + 1) := by
    have h₁ := Nat.mul_le_mul_left w hNk
    have h₂ : w * (E * E * (k + 1)) = NB * (k + 1) := by rw [hNB]; ring
    have h₃ : w * (N + 1) = w * N + w := by ring
    omega
  have hcover : {ω : Config (LatticeSite 2) |
      ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z ρ (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
      ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) m k γ ∧
      ∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
        (z 1 + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ)} ⊆
      ⋃ p : Fin j → Fin 4 × Fin NB, {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z ρ (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
        ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) m k γ ∧
        (∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
          (z 1 + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ)) ∧
        ∀ i, ((p i).1 = 0 ∧ a i 1 = z 1 + ρ ∧ X (p i) ≤ a i 0 ∧ a i 0 ≤ X (p i) + k) ∨
          ((p i).1 = 1 ∧ a i 0 = z 0 + ρ ∧ X (p i) ≤ a i 1 ∧ a i 1 ≤ X (p i) + k) ∨
          ((p i).1 = 2 ∧ a i 1 = z 1 - ρ - cond (σ i) 0 1 ∧ X (p i) ≤ a i 0 ∧
            a i 0 ≤ X (p i) + k) ∨
          ((p i).1 = 3 ∧ a i 0 = z 0 - ρ - cond (σ i) 0 1 ∧ X (p i) ≤ a i 1 ∧
            a i 1 ≤ X (p i) + k)} := by
    rintro ω ⟨a, b, γ, hγ, hd, hH, ho, hsep, hfar⟩
    obtain ⟨p, hp⟩ := exists_bin_assignment (σ := σ) hγ hB3 hNB' hX
    exact mem_iUnion.2 ⟨p, a, b, γ, hγ, hd, hH, ho, hsep, hfar, hp⟩
  -- the parameters of the plan and of the gluing
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = (2 * n + 24 * j + 5) * u := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = 2 * K₁ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (2 * n + 24 * j + 4) * u := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = M₁ + K₁ + m + k + 2 := ⟨_, rfl⟩
  obtain ⟨hS1, hNρ, -⟩ := step_bound_S hn1 hnu hb2 hk2 hm2 hk1' h7N hK₁ hM₁ hS
  obtain ⟨R, hR⟩ : ∃ R, R = ρ - (S + 1) := ⟨_, rfl⟩
  have hRS : R + S + 1 = ρ := by omega
  obtain ⟨Rn, hRn⟩ : ∃ Rn, Rn = R / n := ⟨_, rfl⟩
  obtain ⟨hRn1, hRn2, hb3, hb5⟩ :=
    step_scales_outer hρ hnwE hNm hρu hn1000 (by omega : R ≤ ρ) hRn
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * Rn + u + 4 := ⟨_, rfl⟩
  obtain ⟨Sp, hSp⟩ : ∃ Sp, Sp = u + 2 * D + 2 * (2 * u) + 2 * u + 3 := ⟨_, rfl⟩
  obtain ⟨Gp, hGp⟩ : ∃ Gp, Gp = Sp + 2 * (12 * j) * u := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = u + 2 * (2 * u) + 2 * K₁ + 3 := ⟨_, rfl⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := step_bounds_core hn1 hnu
    hb2 hk2 hm2 h7N hR₀' hρu hRn2 hb5 hrρ hK₁ hM₁ hB hS hRS hD hSp hGp hQ
  have c14 := step_bounds_budget hn1 hnu hk2 hm2 h7N h5R₀ huR hRn1 hK₁ hM₁ hS hRS hD hSp hGp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    step_bounds_bins hn1 hnu hb2 hk1' hk2 hm2 hb3 hK₁ hM₁ hB hS hD hSp hQ
  have hs₀ : ((2 * Gp + 4 * u + 2 : ℕ) : ℝ) ≤
      ((2 * (((64 * n + 24 * j + 24) * u : ℕ) : ℤ) - 1 : ℤ) : ℝ) := by
    have h' : ((2 * Gp + 4 * u + 2 : ℕ) : ℤ) ≤
        2 * (((64 * n + 24 * j + 24) * u : ℕ) : ℤ) - 1 := by
      have := c9
      omega
    calc _ = (((2 * Gp + 4 * u + 2 : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ ≤ _ := Int.cast_le.2 h'
  rw [← hu]
  have hstep : ∀ p : Fin j → Fin 4 × Fin NB,
      law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
        (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z r (z - R₀) (z + R₀) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₀) (z + R₀) (σ i) (γ i)) ∧
        ArmsOuterSeparated ω σ z R₀ ((2 * (((64 * n + 24 * j + 24) * u : ℕ) : ℤ) - 1 : ℤ) : ℝ)
          (2 * u) u γ ∧
        (∀ i, 6 * (R₀ : ℝ) + ((2 * (((64 * n + 24 * j + 24) * u : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤
            landingPos (z - R₀) (z + R₀) (σ i) (γ i) ∧
          (landingPos (z - R₀) (z + R₀) (σ i) (γ i) : ℝ) +
            ((2 * (((64 * n + 24 * j + 24) * u : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R₀) ∧
        ∀ i, innerPos z r (σ i) (γ i) ∈ J i} *
        law q {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z ρ (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
        ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) m k γ ∧
        (∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
          (z 1 + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ)) ∧
        ∀ i, ((p i).1 = 0 ∧ a i 1 = z 1 + ρ ∧ X (p i) ≤ a i 0 ∧ a i 0 ≤ X (p i) + k) ∨
          ((p i).1 = 1 ∧ a i 0 = z 0 + ρ ∧ X (p i) ≤ a i 1 ∧ a i 1 ≤ X (p i) + k) ∨
          ((p i).1 = 2 ∧ a i 1 = z 1 - ρ - cond (σ i) 0 1 ∧ X (p i) ≤ a i 0 ∧
            a i 0 ≤ X (p i) + k) ∨
          ((p i).1 = 3 ∧ a i 0 = z 0 - ρ - cond (σ i) 0 1 ∧ X (p i) ≤ a i 1 ∧
            a i 1 ≤ X (p i) + k)} ≤
        d⁻¹ * law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
    intro p
    have h := hbin q L hCB z r R₀ R ρ R₃ N u D Sp Gp Q B M₁ K₁ S m k _
      (4 * Real.sqrt η * N) (fun i => (p i).1) (fun i => X (p i)) J hu1 c13 (by omega) c1 c2
      hSp.ge hGp.ge hQ.ge hs₀ c3 c14 c4 hL c5 c6 c10 (by omega) (by omega) hS hRS c12 hs4 hs2 b8
      c7 h2ρ c8 c11 b1 b2 b3 b4 b5 b6 b7
    calc _ = d⁻¹ * (d * (law q _ * law q _)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hd0 hdt, one_mul]
      _ ≤ d⁻¹ * law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
          refine mul_le_mul' le_rfl (le_trans ?_ h)
          rw [← mul_assoc]
          exact mul_le_mul' (mul_le_mul' hdc le_rfl) le_rfl
  calc law q _ * law q _
      ≤ law q _ * ∑ p : Fin j → Fin 4 × Fin NB, law q _ :=
        mul_le_mul' le_rfl ((measure_mono hcover).trans (measure_iUnion_fintype_le _ _))
    _ = ∑ p : Fin j → Fin 4 × Fin NB, law q _ * law q _ := by rw [Finset.mul_sum]
    _ ≤ ∑ _p : Fin j → Fin 4 × Fin NB,
          d⁻¹ * law q (halfArmEventIn σ z r R₃ J fun _ => univ) :=
        Finset.sum_le_sum fun p _ => hstep p
    _ = (4 * NB : ℝ≥0∞) ^ j * d⁻¹ * law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Step S in the half-plane** (the first family at `⌊ρ / 5⌋` against the far inner family at
`ρ`). For a colour sequence `σ` without two consecutive arms of one colour, `0 < η ≤ 1 / 256` and
`w ≥ 7` there are `C < ⊤` and `r₀` such that for every law with crossing bounds `c` up to scale
`L`, `2ρ + 1 = wN`, `r₀ ≤ r`, `40 r ≤ ρ`, `2ρ + 2 ≤ R₃ ≤ L`:
`π⁺(r, ⌊ρ / 5⌋) P(far inner family at ρ) ≤ C π⁺(r, R₃)`, where the far inner family consists of
arms of the half-plane from `B_ρ(z)` to `∂B_{R₃}(z)` landing in increasing order, separated at the
inner boundary of `B_ρ(z)` with the parameters of the inner step (`4 √η N`, `⌊√η N⌋`, `⌊η N⌋`),
with every start at least `N + 1` from the corners of `B_ρ(z)` and from the line.

Proof: Theorem 11's outer half in the half-plane, separated form
(`exists_law_halfArmEvent_le_law_halfOuterSeparated`), at `R₀ = ⌊ρ / 5⌋`, then
`exists_law_mul_law_far_le_inner_half` with `J = univ`. -/
theorem exists_law_mul_law_far_le_half (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 256) {w : ℕ} (hw : 7 ≤ w) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ r₀ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N ρ R₃ : ℕ), 2 * ρ + 1 = w * N →
      r₀ ≤ r → 40 * r ≤ ρ → 2 * ρ + 2 ≤ R₃ → (R₃ : ℕ∞) ≤ L →
      law q (halfArmEvent σ z r (ρ / 5)) * law q {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z ρ (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
        ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ γ ∧
        ∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
          (z 1 + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ)} ≤
        C * law q (halfArmEvent σ z r R₃) := by
  obtain ⟨C₂, hC₂, n, hn, r₂, hS⟩ := exists_law_mul_law_far_le_inner_half σ hσ c hη hη1 hw
  obtain ⟨C₁, hC₁, r₁, hsep⟩ := exists_law_halfArmEvent_le_law_halfOuterSeparated σ hσ c hn
  refine ⟨C₁ * C₂, ENNReal.mul_ne_top hC₁ hC₂, max r₁ r₂, fun q L hCB z r N ρ R₃ hρ hr hrρ h2ρ hL
    => ?_⟩
  have hr₁ : r₁ ≤ r := le_trans (le_max_left _ _) hr
  have hr₂ : r₂ ≤ r := le_trans (le_max_right _ _) hr
  have hR₀L : ((ρ / 5 : ℕ) : ℕ∞) ≤ L := le_trans (by exact_mod_cast (by omega : ρ / 5 ≤ R₃)) hL
  have h1 := hsep q L hCB z r (ρ / 5) hr₁ (by omega) hR₀L
  have h2 := hS q L hCB z r N ρ (ρ / 5) R₃ (fun _ => univ) hρ rfl hr₂ hrρ h2ρ hL
  calc law q (halfArmEvent σ z r (ρ / 5)) * law q _
      ≤ (C₁ * law q _) * law q _ := mul_le_mul' h1 le_rfl
    _ = C₁ * (law q _ * law q _) := mul_assoc _ _ _
    _ ≤ C₁ * (C₂ * law q (halfArmEvent σ z r R₃)) := mul_le_mul' le_rfl h2
    _ = C₁ * C₂ * law q (halfArmEvent σ z r R₃) := (mul_assoc _ _ _).symm

end StepS

end PercLib.Models.Planar
