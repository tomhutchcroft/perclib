/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Theorem 11 and Section 4.6 (the half-plane versions).
-/
module

public import PercLib.Models.Planar.Arms.HalfMotionPlan
public import PercLib.Models.Planar.Arms.HalfPlaneAnnuli
public import PercLib.Models.Planar.Arms.HalfWindows
public import PercLib.Models.Planar.Arms.OuterArmSeparation

/-!
# Separation of half-plane arms at the outer boundary (Theorem 11, outer half, half-plane)

Nolin's separation theorem at the outer boundary for the arms of the half-plane `{v | z₁ ≤ v₁}`
(Nolin §4.6), for colour sequences without two consecutive arms of one colour (the first and the
last arm may have one colour) and uniformly over the laws with crossing bounds: up to a constant
factor, the arms of the half-plane `j`-arm event from `B_r(z)` to `∂B_R(z)` can be required to land
in prescribed windows of the upper part of the boundary, and they can be chosen separated, with
fences whose size is proportional to `R`. Consequences: extendability of the outer radius,
`π⁺(r, R) ≤ C π⁺(r, 2R)`, and the a priori lower bound `π⁺(r, R) ≥ c (r / R)^α`.

The separated half-plane event is written out in the form of `HalfMotionPlan.lean`: disjoint arms
of colours `σ` in the half-plane from `B_r(z)` to `∂B_R(z)`, landing in increasing order, separated
at scale `s` from each other and from the corners (`ArmsOuterSeparated`, fences `(M, K)`), with
landing positions in `[6R + s, 14R - s]` (at least `s` from the two points of the line on the
boundary) and inner positions in windows `J`. The proof is Nolin's induction on scales, as in
`OuterArmSeparation.lean`, assembled from the half-plane outer step
(`exists_law_halfArmEventIn_diff_separated_le`) and the motion plan in the half-plane
(`exists_pos_le_law_half_target_windows`, `exists_pos_le_law_half_target_windows_of_separated`):

* **The separated event with parameters proportional to the radius.** As in the plane: for an
  integer `n ≥ 1000 (j + 1)²`, at radius `R` the unit is `u = ⌊R / n²⌋`, the fences are `(2u, u)`
  and the separation is `2Q - 1` with `Q = (64 n + 24 j + 24) u`.
* **The window step** (`exists_pos_le_law_half_window_step`): the motion plan in the half-plane
  (with `12 j` rounds of turns) carries this event at `N` to the same event at any `R ∈ [2N, 8N]`,
  ending in prescribed windows on the top side and the upper halves of the right and left sides
  whose margins from the corners and from the line, gaps and lengths are at least
  `(96 n + 24 j + 38) ⌊R / n²⌋`. The arithmetic is that of the plane (`window_step_bounds`); the
  targets of the intermediate steps are `exists_top_windows_half`.
* **The gluing step** (`exists_pos_le_law_half_glue_step`): the straight first gluing and the
  motion plan carry the separated event of the half-plane outer step at `2N + 1` (separation
  `4 √ε N`, fences `(⌊√ε N⌋, ⌊ε N⌋)`) to the event with proportional parameters at
  `R ∈ [4N + 2, 8N + 4]`, for `0 < ε ≤ 1/4`. The arithmetic is that of the plane
  (`div_le_floor_sqrt_mul`, the `glue_bounds_*` lemmas).
* **The induction** (`exists_law_halfArmEvent_le_law_halfOuterSeparated`): with `N = ⌊R / 6⌋` and
  `ρ = 2N + 1`, `π⁺(r, R) ≤ π⁺(r, ρ) ≤ P(separated at ρ) + δ π⁺(r, N)`; the window-step constant
  is fixed first, then `δ`, then the scale `ε ≤ 1/256` of the outer step and the gluing constant.
  Small ratios come from the one-scale bound (`exists_pos_le_law_halfOuterSeparated`), itself from
  the one-scale lower bound `exists_pos_le_law_halfArmEvent`, the outer step and the gluing step.
* **The landing step** (`exists_pos_le_law_half_window_step_landing`): the window step into the
  windows of landing data in the upper part of the boundary (`IsLanding.exists_windows_half`), so
  that the arms land in `window (16 R) θ η`.

## Main results

* `exists_law_halfArmEvent_le_law_halfArmEventIn_window`: **Theorem 11, outer half, in the
  half-plane**, `π⁺_σ(r, R) ≤ C P(arms of the half-plane from B_r(z) to ∂B_R(z) landing in
  window (16 R) θ η)` for landing data with `θ i ∈ [3/8 + η, 7/8 - 2η]`, `r₀ ≤ r`, `2r ≤ R ≤ L`.
* `exists_law_halfArmEvent_le_law_halfOuterSeparated`: the separated form, `π⁺_σ(r, R) ≤ C P(the
  arms can be chosen separated at ∂B_R(z) with parameters proportional to R)` for `r₀ ≤ r`,
  `7r ≤ R ≤ L`.
* `exists_law_halfArmEvent_le_law_halfArmEvent_two_mul`: **extendability of the outer radius**,
  `π⁺_σ(r, R) ≤ C π⁺_σ(r, 2R)` for `r₀ ≤ r < R`, `2R ≤ L`.
* `exists_le_law_halfArmEvent_rpow`: **the a priori lower bound**, `c₀ (r / R)^α ≤ π⁺_σ(r, R)` for
  `r₀ ≤ r < R ≤ L`.
* `exists_pos_le_law_half_window_step`, `exists_pos_le_law_half_glue_step`,
  `exists_pos_le_law_half_window_step_landing`, `exists_pos_le_law_halfOuterSeparated`: the steps.

## Implementation notes

The constants are chosen in the order of Nolin's proof, as in the plane; every statement quantifies
the constants before the law `q`, the scale `L`, the centre `z` and the radii. The gluing step asks
`ε ≤ 1/4`: the straight first gluing in the half-plane needs fences of depth at most a quarter of
the radius (`4 M ≤ R` in `exists_pos_le_law_separated_of_separated_half`), and
`M = ⌊√ε N⌋ ≤ N / 2` for `ε ≤ 1/4`; the outer step provides `ε ≤ 1/256`. The inner windows `J` are
carried through the three steps. Extendability and the a priori lower bound are stated for
`r < R`; the plane versions also cover `r = R` through `multiArmEvent_self_eq_univ`.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site
open scoped ENNReal

namespace PercLib.Models.Planar

/-! ### The window step -/

/-- **The window step in the half-plane** (`exists_pos_le_law_window_step_inner` for the arms of
the half-plane). For a colour sequence `σ` without two consecutive arms of one colour and
`n ≥ 1000 (j + 1)²` there is `c₀ > 0` such that for every law with crossing bounds `c` up to scale
`L`: arms of the half-plane separated at the outer boundary of `B_N(z)` at scale `2Q - 1` (from
each other, the corners and the two points of the line) with fences `(2u, u)`, where
`u = ⌊N / n²⌋` and `Q = (64 n + 24 j + 24) u`, with inner positions in `J`, are carried to such
arms to `∂B_R(z)`, `2N ≤ R ≤ 8N`, separated in the same way at `R` (with `u' = ⌊R / n²⌋`), with the
same inner positions, ending in prescribed windows on the top side and the upper halves of the
right and left sides, whose margins from the corners and from the line, gaps and lengths are at
least `(96 n + 24 j + 38) u'`, in the order of the arms: `c₀ P(separated at N) ≤ P(separated at
R, ends in the windows)`. The constant depends only on `σ`, `c` and `n`. -/
theorem exists_pos_le_law_half_window_step {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : 1000 * (j + 1) * (j + 1) ≤ n) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N R : ℕ) (J : Fin j → Set ℤ)
      (tT : Fin j → Fin 4) (lamT αT βT : Fin j → ℤ),
      n * (n * n) ≤ N → 2 * N ≤ R → R ≤ 8 * N → 2 * r + 2 ≤ N → (R : ℕ∞) ≤ L →
      (∀ i, 1 ≤ lamT i ∧ lamT i ≤ 3 ∧ (lamT i + ((tT i : ℕ) : ℤ)) % 4 = 2) →
      (∀ i l, i ≤ l → lamT i ≤ lamT l) →
      (∀ i, (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) - R +
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i ∧
        βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) + R) →
      (∀ i, tT i ≠ 0 → z 1 + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i) →
      (∀ i, αT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ βT i) →
      (∀ i l, i < l → tT i = tT l →
        (tT i = 1 ∨ tT i = 2 → βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT l) ∧
        (tT i = 0 ∨ tT i = 3 → βT l + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT i)) →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - N) (z + N) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - N) (z + N) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z N
            ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (N / (n * n))) (N / (n * n)) γ ∧
          (∀ i, 6 * (N : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - N) (z + N) (σ i) (γ i) ∧
            (landingPos (z - N) (z + N) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * N) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} ≤
        law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          (∀ i, b i ∈ {b : LatticeSite 2 |
            (tT i = 0 ∧ b 1 = z 1 + R ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 1 ∧ b 0 = z 0 + R ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i) ∨
            (tT i = 2 ∧ b 1 = z 1 - R - cond (σ i) 0 1 ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 3 ∧ b 0 = z 0 - R - cond (σ i) 0 1 ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i)}) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} := by
  obtain ⟨c₀, hc₀, hp⟩ := exists_pos_le_law_half_target_windows σ hσ c (32 * (n * n) + 2) n
    (12 * j) (by omega)
  refine ⟨c₀, hc₀, ?_⟩
  intro q L hCB z r N R J tT lamT αT βT hN hNR hRN hr hL hlamT hlamT2 hcor hline hwid hgap
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := window_step_bounds hn hN hNR hRN hr
  have hA : 3 ≤ 32 * (n * n) + 2 := by nlinarith
  have h8' : ((N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
      2 * (N / (n * n)) + 3 + (64 * n + 24 * j + 24) * (R / (n * n)) +
      2 * (N / (n * n)) + 2 * (R / (n * n)) + N / (n * n) + 1 : ℕ) : ℤ) ≤
      (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
    exact_mod_cast (by linarith : N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
      2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 +
      (64 * n + 24 * j + 24) * (R / (n * n)) + 2 * (N / (n * n)) + 2 * (R / (n * n)) +
      N / (n * n) + 1 ≤ (96 * n + 24 * j + 38) * (R / (n * n)))
  exact hp q L hCB z r N R (N / (n * n)) (2 * (N / (n * n))) (N / (n * n))
    (2 * (R / (n * n))) (R / (n * n)) (2 * (R / n) + N / (n * n) + 4)
    (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
      2 * (N / (n * n)) + 3)
    (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
      2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n)))
    ((64 * n + 24 * j + 24) * (R / (n * n)))
    (n + (2 * (12 * j) + 2 * n + 3) * (N / (n * n)))
    ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
    J tT lamT αT βT h1 le_rfl (by omega) (by omega) (by omega)
    (le_trans (by omega) (Nat.mul_le_mul_right _ hA))
    (le_trans (by omega) (Nat.mul_le_mul_right _ hA)) le_rfl le_rfl (by omega)
    (by
      have : 2 * (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) + 2 * (2 * (N / (n * n))) +
          2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n))) + 4 * (N / (n * n)) + 2 + 1 ≤
          2 * ((64 * n + 24 * j + 24) * (N / (n * n))) := by linarith
      have h' : ((2 * (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n))) +
          4 * (N / (n * n)) + 2 : ℕ) : ℤ) ≤
          2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 := by
        push_cast at this ⊢
        linarith
      calc _ = (((2 * (N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 + 2 * (12 * j) * (N / (n * n))) +
          4 * (N / (n * n)) + 2 : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
        _ ≤ _ := Int.cast_le.2 h')
    h3 (by linarith) h5 hL h6 le_rfl hlamT hlamT2
    (fun i => by
      have := hcor i
      push_cast at this h8' ⊢
      constructor <;> linarith)
    (fun i hi => by
      have := hline i hi
      push_cast at this h8' ⊢
      linarith)
    (fun i => by
      have := hwid i
      have h9' : ((n + (2 * (12 * j) + 2 * n + 3) * (N / (n * n)) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by exact_mod_cast h9
      linarith)
    (fun i l hil ht => by
      obtain ⟨hg1, hg2⟩ := hgap i l hil ht
      have h8'' : ((N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 +
          (64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
        exact_mod_cast (by linarith : N / (n * n) + 2 * (2 * (R / n) + N / (n * n) + 4) +
          2 * (2 * (N / (n * n))) + 2 * (N / (n * n)) + 3 +
          (64 * n + 24 * j + 24) * (R / (n * n)) ≤ (96 * n + 24 * j + 38) * (R / (n * n)))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hg1 h
        push_cast at this h8'' ⊢
        linarith
      · have := hg2 h
        push_cast at this h8'' ⊢
        linarith)

/-! ### The gluing step from the outer separation step -/

/-- **The gluing step in the half-plane** (`exists_pos_le_law_glue_step_inner` for the arms of the
half-plane). For a colour sequence `σ` without two consecutive arms of one colour,
`n ≥ 1000 (j + 1)²` and `0 < ε ≤ 1/4` there are `c₀ > 0` and `N₁` such that for every law with
crossing bounds `c` up to scale `L`: arms of the half-plane separated at the outer boundary of
`B_ρ(z)`, `ρ = 2N + 1`, with the parameters of the half-plane outer step at scale `ε`
(`s = 4 √ε N`, `M = ⌊√ε N⌋`, `K = ⌊ε N⌋`, landing positions in `[6ρ + s, 14ρ - s]`), `N ≥ N₁`,
`r < N`, with inner positions in `J`, are carried to arms of the half-plane to `∂B_R(z)`,
`2ρ ≤ R ≤ 4ρ`, separated at scale `2Q - 1` with fences `(2u', u')`, where `u' = ⌊R / n²⌋` and
`Q = (64 n + 24 j + 24) u'`, with the same inner positions, ending in prescribed windows on the top
side and the upper halves of the right and left sides whose margins from the corners and from the
line, gaps and lengths are at least `(96 n + 24 j + 38) u'`, in the order of the arms. The
constants depend only on `σ`, `c`, `n` and `ε`. -/
theorem exists_pos_le_law_half_glue_step {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {n : ℕ}
    (hn : 1000 * (j + 1) * (j + 1) ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∃ N₁ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N ρ R : ℕ) (J : Fin j → Set ℤ)
      (tT : Fin j → Fin 4) (lamT αT βT : Fin j → ℤ), ρ = 2 * N + 1 →
      N₁ ≤ N → r < N → 2 * ρ ≤ R → R ≤ 4 * ρ → (R : ℕ∞) ≤ L →
      (∀ i, 1 ≤ lamT i ∧ lamT i ≤ 3 ∧ (lamT i + ((tT i : ℕ) : ℤ)) % 4 = 2) →
      (∀ i l, i ≤ l → lamT i ≤ lamT l) →
      (∀ i, (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) - R +
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i ∧
        βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          (if tT i = 0 ∨ tT i = 2 then z 0 else z 1) + R) →
      (∀ i, tT i ≠ 0 → z 1 + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ αT i) →
      (∀ i, αT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤ βT i) →
      (∀ i l, i < l → tT i = tT l →
        (tT i = 1 ∨ tT i = 2 → βT i + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT l) ∧
        (tT i = 0 ∨ tT i = 3 → βT l + (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) ≤
          αT i)) →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - ρ) (z + ρ) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - ρ) (z + ρ) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z ρ (4 * Real.sqrt ε * N) ⌊Real.sqrt ε * N⌋₊ ⌊ε * N⌋₊ γ ∧
          (∀ i, 6 * (ρ : ℝ) + 4 * Real.sqrt ε * N ≤ landingPos (z - ρ) (z + ρ) (σ i) (γ i) ∧
            (landingPos (z - ρ) (z + ρ) (σ i) (γ i) : ℝ) + 4 * Real.sqrt ε * N ≤ 14 * ρ) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} ≤
        law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          (∀ i, b i ∈ {b : LatticeSite 2 |
            (tT i = 0 ∧ b 1 = z 1 + R ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 1 ∧ b 0 = z 0 + R ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i) ∨
            (tT i = 2 ∧ b 1 = z 1 - R - cond (σ i) 0 1 ∧ αT i ≤ b 0 ∧ b 0 ≤ βT i) ∨
            (tT i = 3 ∧ b 0 = z 0 - R - cond (σ i) 0 1 ∧ αT i ≤ b 1 ∧ b 1 ≤ βT i)}) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} := by
  -- the integer scale `E ≥ 1 / √ε`
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈1 / Real.sqrt ε⌉₊ := ⟨_, rfl⟩
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hs2 : Real.sqrt ε ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hEs : 1 ≤ (E : ℝ) * Real.sqrt ε := by
    have : 1 / Real.sqrt ε ≤ E := hE ▸ Nat.le_ceil _
    rw [div_le_iff₀ hs] at this
    exact this
  have hE1 : 1 ≤ E := by
    rw [hE, Nat.one_le_ceil_iff]
    positivity
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 4 * (E * E) + 10 * E + 4 * ((46 + 48 * j) * E) +
      4 * (12 * j * (13 + 24 * j) + 60 * j + 9 * (32 * E * n) + 13) +
      1000 * (E * (n * n)) := ⟨_, rfl⟩
  have hP1 : 4 * (E * E) ≤ P := by omega
  have hP2 : 10 * E ≤ P := by omega
  have hP3 : 4 * ((46 + 48 * j) * E) ≤ P := by omega
  have hP4 : 4 * (12 * j * (13 + 24 * j) + 60 * j + 9 * (32 * E * n) + 13) ≤ P := by omega
  have hP5 : 1000 * (E * (n * n)) ≤ P := by omega
  obtain ⟨c₀, hc₀, hp⟩ :=
    exists_pos_le_law_half_target_windows_of_separated σ hσ c (40 * P) (32 * E * n) (12 * j)
      (by omega)
  refine ⟨c₀, hc₀, 4 * P, ?_⟩
  intro q L hCB z r N ρ R J tT lamT αT βT hρ hN hr hρR hRρ hL hlamT hlamT2 hcor hline hwid hgap
  subst hρ
  have hn1 : 1000 ≤ n := by nlinarith
  have hnn : 0 < n * n := by positivity
  have hPpos : 0 < P := by omega
  have hg0 : 0 < 32 * E * n := by positivity
  have hVP : P * (N / P) ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self N P
  have hVP' : N < P * (N / P + 1) := by
    have := Nat.lt_div_mul_add (a := N) hPpos
    linarith
  have hRu : n * n * (R / (n * n)) ≤ R := by rw [mul_comm]; exact Nat.div_mul_le_self R (n * n)
  have hRu' : R < n * n * (R / (n * n) + 1) := by
    have := Nat.lt_div_mul_add (a := R) hnn
    linarith
  have hRX : 32 * E * n * (R / (32 * E * n)) ≤ R := by
    rw [mul_comm]; exact Nat.div_mul_le_self R _
  have hRX' : R < 32 * E * n * (R / (32 * E * n) + 1) := by
    have := Nat.lt_div_mul_add (a := R) hg0
    linarith
  obtain ⟨hM1, hM2, hK1, hKM, hsN⟩ := div_le_floor_sqrt_mul hε (by linarith) hEs N
  obtain ⟨hV4, hVK, hVM, hVu⟩ := glue_bounds_one (n := n) hE1 hP1 hP2 hP5 hN hρR hVP hVP' hRu'
  have hsep := glue_bounds_sep (j := j) hn1 hE1 hP2 hP3 hN hRρ rfl hVP hRX
  have hbud := glue_bounds_budget hn hE1 hP4 hP5 hN hρR hM2 rfl hVP hRu hRX
  have hcor' := glue_bounds_corner (j := j) hn1 hE1 hV4 hVu rfl hRu' hRX
  have hwid' := glue_bounds_width (j := j) hE1 hV4 hVu hP5 hρR rfl hVP hRu'
  have hA : 3 ≤ 40 * P := by omega
  have hfl : (⌊Real.sqrt ε * N⌋₊ : ℝ) ≤ Real.sqrt ε * N := Nat.floor_le (by positivity)
  have h8' : ((N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
      (64 * n + 24 * j + 24) * (R / (n * n)) + 4 * (N / P) + 2 * (R / (n * n)) +
      N / P + 1 : ℕ) : ℤ) ≤ (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
    exact_mod_cast hcor'
  exact hp q L hCB z r (2 * N + 1) R (N / P) ⌊Real.sqrt ε * N⌋₊ ⌊ε * N⌋₊
    (2 * (R / (n * n))) (R / (n * n)) (2 * (R / (32 * E * n)) + N / P + 4)
    (N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3)
    (N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
      2 * (12 * j) * (N / P))
    ((64 * n + 24 * j + 24) * (R / (n * n)))
    (32 * E * n + (2 * (12 * j) + 2 * (32 * E * n) + 3) * (N / P))
    (4 * Real.sqrt ε * N) J tT lamT αT βT (by omega) (by omega) hKM (by omega)
    (by linarith)
    (by
      have h₁ : ((4 * ⌊Real.sqrt ε * N⌋₊ : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast h₁)
    (by omega) (by omega) (by omega)
    (le_trans (by omega) (Nat.mul_le_mul_right _ hA)) le_rfl le_rfl
    (by
      have : 14 * (R / (n * n)) ≤ (64 * n + 24 * j + 24) * (R / (n * n)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega)
    (by
      have h' : ((2 * (N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
          2 * (12 * j) * (N / P)) + 20 * (N / P) + 2 : ℕ) : ℝ) ≤ ((4 * (N / E) : ℕ) : ℝ) := by
        exact_mod_cast hsep
      push_cast at h' hsN ⊢
      linarith)
    hbud
    (by
      have e1 : 40 * P * (N / P) = 40 * (P * (N / P)) := by ring
      have : P * (N / P + 1) = P * (N / P) + P := by ring
      rw [e1]
      omega)
    hL
    (by
      have : 32 * E * n * (R / (32 * E * n) + 1) =
          32 * E * n * (R / (32 * E * n)) + 32 * E * n := by ring
      have e1 : 32 * E * n * (2 * (R / (32 * E * n)) + N / P + 4) =
          2 * (32 * E * n * (R / (32 * E * n))) + 32 * E * n * (N / P) + 4 * (32 * E * n) := by
        ring
      rw [e1]
      omega)
    le_rfl hlamT hlamT2
    (fun i => by
      have := hcor i
      push_cast at this h8' ⊢
      constructor <;> linarith)
    (fun i hi => by
      have := hline i hi
      push_cast at this h8' ⊢
      linarith)
    (fun i => by
      have := hwid i
      have h9' : ((32 * E * n + (2 * (12 * j) + 2 * (32 * E * n) + 3) * (N / P) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by exact_mod_cast hwid'
      linarith)
    (fun i l hil ht => by
      obtain ⟨hg1, hg2⟩ := hgap i l hil ht
      have h8'' : ((N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) + 10 * (N / P) + 3 +
          (64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) ≤
          (((96 * n + 24 * j + 38) * (R / (n * n)) : ℕ) : ℤ) := by
        exact_mod_cast (by omega : N / P + 2 * (2 * (R / (32 * E * n)) + N / P + 4) +
          10 * (N / P) + 3 + (64 * n + 24 * j + 24) * (R / (n * n)) ≤
          (96 * n + 24 * j + 38) * (R / (n * n)))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hg1 h
        push_cast at this h8'' ⊢
        linarith
      · have := hg2 h
        push_cast at this h8'' ⊢
        linarith)

/-! ### The window step into the windows of landing data -/

/-- **The window step into the windows of landing data, in the half-plane**
(`exists_pos_le_law_window_step_landing_inner` for the arms of the half-plane). For landing data
`(η, θ)` in the upper part of the boundary (`3/8 + η ≤ θ i`, `θ i + 2η ≤ 7/8`), with
`n = 1000 (j + 1)² (Λ + 1)`, where `Λ` is given by `IsLanding.exists_windows_half`: separated arms
of the half-plane at `N` with inner positions in `J` are carried to arms of the half-plane to
`∂B_R(z)`, `2N ≤ R ≤ 8N`, with the same inner positions, landing in the windows
`window (16 R) θ η`, at the cost of the window step. -/
theorem exists_pos_le_law_half_window_step_landing {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {η : ℚ} {θ : Fin j → ℚ}
    (hθ : IsLanding η θ) (hθH : ∀ i, 3 / 8 + η ≤ θ i ∧ θ i + 2 * η ≤ 7 / 8) (c : ℕ → ℝ≥0∞) :
    ∃ n : ℕ, 1000 * (j + 1) * (j + 1) ≤ n ∧ ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ c₀ ≠ ⊤ ∧
      ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r N R : ℕ) (J : Fin j → Set ℤ),
      n * (n * n) ≤ N → 2 * N ≤ R → R ≤ 8 * N → 2 * r + 2 ≤ N → (R : ℕ∞) ≤ L →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
          (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - N) (z + N) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - N) (z + N) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z N
            ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (N / (n * n))) (N / (n * n)) γ ∧
          (∀ i, 6 * (N : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - N) (z + N) (σ i) (γ i) ∧
            (landingPos (z - N) (z + N) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (N / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * N) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ J i} ≤
        law q (halfArmEventIn σ z r R J (window (16 * R) θ η)) := by
  obtain ⟨Λ, hΛ, hwinθ⟩ := hθ.exists_windows_half hθH
  refine ⟨1000 * (j + 1) * (j + 1) * (Λ + 1), Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = 1000 * (j + 1) * (j + 1) * (Λ + 1) := ⟨_, rfl⟩
  rw [← hn']
  have hn : 1000 * (j + 1) * (j + 1) ≤ n := by
    rw [hn']; exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨cW, hcW, hwin⟩ := exists_pos_le_law_half_window_step σ hσ c hn
  refine ⟨min cW 1, lt_min hcW one_pos, ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _),
    fun q L hCB z r N R J hN hNR hRN hr hRL => ?_⟩
  have hΛn : Λ * (96 * n + 24 * j + 42) ≤ n * n := by
    have h1 : 24 * j + 42 ≤ n := by nlinarith
    have h2 : 1000 * (Λ + 1) ≤ n := by
      rw [hn']
      have : 1 ≤ (j + 1) * (j + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc 1000 * (Λ + 1) = 1000 * 1 * (Λ + 1) := by ring
        _ ≤ 1000 * ((j + 1) * (j + 1)) * (Λ + 1) := by gcongr
        _ = _ := by ring
    have h3 : Λ * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    nlinarith
  have hu' : 1 ≤ R / (n * n) := by
    rw [Nat.le_div_iff_mul_le (by nlinarith)]
    have : n * n ≤ n * (n * n) := Nat.le_mul_of_pos_left _ (by nlinarith)
    omega
  have hRu : n * n * (R / (n * n)) ≤ R := by rw [mul_comm]; exact Nat.div_mul_le_self R _
  have hΛR : Λ * ((96 * n + 24 * j + 38) * (R / (n * n)) + 4) ≤ R := by
    have h1 : Λ * ((96 * n + 24 * j + 38) * (R / (n * n)) + 4) ≤
        Λ * (96 * n + 24 * j + 42) * (R / (n * n)) := by
      have : (96 * n + 24 * j + 38) * (R / (n * n)) + 4 ≤
          (96 * n + 24 * j + 42) * (R / (n * n)) := by nlinarith
      calc _ ≤ Λ * ((96 * n + 24 * j + 42) * (R / (n * n))) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have h2 := Nat.mul_le_mul_right (R / (n * n)) hΛn
    omega
  obtain ⟨tT, lamT, αT, βT, hw1, hw2, hw3, hwl, hw4, hw5, hland⟩ :=
    hwinθ z R ((96 * n + 24 * j + 38) * (R / (n * n))) hΛR
  have h := hwin q L hCB z r N R J tT lamT αT βT hN hNR hRN hr hRL hw1 hw2 hw3 hwl hw4 hw5
  refine (mul_le_mul' (min_le_left _ _) le_rfl).trans (h.trans (measure_mono ?_))
  rintro ω ⟨a, b, γ, hγ, hd, hH, ho, hs, -, hw, hJ⟩
  have hrR : r < R := by omega
  refine ⟨a, b, γ, hγ, hd, hH, fun i => ⟨hJ i, hland ω r i (σ i) (a i) (b i) (γ i) (hγ i) hrR
    (fun m => ?_) (hw i)⟩, ho⟩
  have h1 := hs.2.1 i m
  have hQ : (4 : ℝ) ≤ ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) := by
    have : 3 ≤ (64 * n + 24 * j + 24) * (R / (n * n)) := by nlinarith
    have : (3 : ℤ) ≤ (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) := by exact_mod_cast this
    have : (4 : ℤ) ≤ 2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 := by omega
    exact_mod_cast this
  have h2 := hQ.trans h1
  rw [← Int.cast_abs] at h2
  exact_mod_cast h2

/-! ### Theorem 11, outer half, in the half-plane -/

/-- **Separated half-plane arms at one scale** (the a priori lower bound for the separated
half-plane event with parameters proportional to the radius, for half-annuli of bounded aspect
ratio). For a colour sequence `σ` without two consecutive arms of one colour and
`n ≥ 1000 (j + 1)²` there are `c₁ > 0` and `r₀` such that for every law with crossing bounds `c` up
to scale `L`, `r₀ ≤ r` and `7r ≤ R ≤ 48r`, `R ≤ L`: the arms of the half-plane from `B_r(z)` to
`∂B_R(z)` are separated at scale `2Q - 1` with fences `(2u, u)` (`u = ⌊R / n²⌋`,
`Q = (64 n + 24 j + 24) u`) with probability at least `c₁`. Proof: the one-scale lower bound
(`exists_pos_le_law_halfArmEvent`) at `ρ = 2 ⌊R / 6⌋ + 1`, the half-plane outer step at `ρ` with
`δ` half that bound, and the gluing step from `ρ` to `R` into windows on the top side. -/
theorem exists_pos_le_law_halfOuterSeparated {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞)
    {n : ℕ} (hn : 1000 * (j + 1) * (j + 1) ≤ n) :
    ∃ c₁ : ℝ≥0∞, 0 < c₁ ∧ ∃ r₀ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r R : ℕ), r₀ ≤ r → 7 * r ≤ R →
      R ≤ 48 * r → (R : ℕ∞) ≤ L →
      c₁ ≤ law q {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ (univ : Set ℤ)} := by
  obtain ⟨c₀, hc₀, hone⟩ := exists_pos_le_law_halfArmEvent σ c 17
  -- normalise the one-scale constant to `(0, 1]`
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, d = min c₀ 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ lt_min hc₀ one_pos
  have hd1 : d ≤ 1 := hd ▸ min_le_right _ _
  have hdc : d ≤ c₀ := hd ▸ min_le_left _ _
  have hdt : d / 2 ≠ ⊤ := ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hd1)
    (by norm_num)
  obtain ⟨ε, hε, hε1, N₀, hstep⟩ :=
    exists_law_halfArmEventIn_diff_separated_le σ hσ c (ENNReal.half_pos hd0.ne')
  obtain ⟨cG, hcG, N₁, hglue⟩ :=
    exists_pos_le_law_half_glue_step σ hσ c hn hε (hε1.trans (by norm_num))
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0∞, e = min cG 1 := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ lt_min hcG one_pos
  have heG : e ≤ cG := he ▸ min_le_left _ _
  refine ⟨e * (d / 2), ENNReal.mul_pos he0.ne' (ENNReal.half_pos hd0.ne').ne',
    max (max 7 (4 * j)) (max N₀ N₁), ?_⟩
  intro q L hCB z r R hr hR hR48 hRL
  have h7 : 7 ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
  have hj : 4 * j ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hN₀ : N₀ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hN₁ : N₁ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = 2 * (R / 6) + 1 := ⟨_, rfl⟩
  have hrN : r + 1 ≤ R / 6 := by omega
  have hNL : ((R / 6 : ℕ) : ℕ∞) ≤ L := le_trans (by exact_mod_cast (by omega : R / 6 ≤ R)) hRL
  have hρL : (ρ : ℕ∞) ≤ L := le_trans (by exact_mod_cast (by omega : ρ ≤ R)) hRL
  -- the one-scale bound at `ρ = 2 ⌊R / 6⌋ + 1`
  have h1 : d ≤ law q (halfArmEvent σ z r ρ) :=
    hdc.trans (hone q L hCB z r ρ hj (by omega) (by omega) hρL)
  -- the outer separation step at `ρ`
  obtain ⟨S, hS⟩ : ∃ S : Set (Config (LatticeSite 2)), S = {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - ρ) (z + ρ) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - ρ) (z + ρ) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z ρ (4 * Real.sqrt ε * (R / 6 : ℕ)) ⌊Real.sqrt ε * (R / 6 : ℕ)⌋₊
            ⌊ε * (R / 6 : ℕ)⌋₊ γ ∧
          (∀ i, 6 * (ρ : ℝ) + 4 * Real.sqrt ε * (R / 6 : ℕ) ≤
              landingPos (z - ρ) (z + ρ) (σ i) (γ i) ∧
            (landingPos (z - ρ) (z + ρ) (σ i) (γ i) : ℝ) + 4 * Real.sqrt ε * (R / 6 : ℕ) ≤
              14 * ρ) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ (fun _ => univ : Fin j → Set ℤ) i} := ⟨_, rfl⟩
  have h2 : law q (halfArmEvent σ z r ρ \ S) ≤ d / 2 * law q (halfArmEvent σ z r (R / 6)) := by
    rw [hS]
    exact hstep q L hCB z r (R / 6) ρ (fun _ => univ) hρ (by omega) (by omega) hNL
  have h3 : law q (halfArmEvent σ z r ρ) ≤ law q S + d / 2 :=
    tsub_le_iff_left.1 (le_measure_sdiff.trans (h2.trans
      ((mul_le_mul' le_rfl prob_le_one).trans (mul_one _).le)))
  have h4 : d / 2 ≤ law q S := by
    have : d / 2 + d / 2 ≤ law q S + d / 2 := by rw [ENNReal.add_halves]; exact h1.trans h3
    exact (ENNReal.add_le_add_iff_right hdt).1 this
  -- the gluing step from `ρ` to `R`, into windows on the top side
  obtain ⟨tT, lamT, αT, βT, hw1, hw2, hw3, hwl, hw4, hw5⟩ := exists_top_windows_half hn z R
  have h5 := hglue q L hCB z r (R / 6) ρ R (fun _ => univ) tT lamT αT βT hρ (by omega)
    (by omega) (by omega) (by omega) hRL hw1 hw2 hw3 hwl hw4 hw5
  refine (mul_le_mul' heG h4).trans (le_trans ?_ (h5.trans (measure_mono ?_)))
  · rw [hS]
  · rintro ω ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, -, hJ⟩
    exact ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, hJ⟩

/-- **Theorem 11, outer half, separated form, in the half-plane** (Nolin, Theorem 11 and §4.6).
For a colour sequence `σ` without two consecutive arms of one colour and `n ≥ 1000 (j + 1)²` there
are `C < ⊤` and `r₀` such that for every law with crossing bounds `c` up to scale `L`, `r₀ ≤ r`,
`7r ≤ R ≤ L`: the probability of the half-plane `j`-arm event from `B_r(z)` to `∂B_R(z)` is at most
`C` times the probability that the arms can be chosen separated at the outer boundary at scale
`2Q - 1` with fences `(2u, u)`, where `u = ⌊R / n²⌋` and `Q = (64 n + 24 j + 24) u`.

Proof (Nolin's induction on scales, as in `exists_law_multiArmEvent_le_law_outerSeparated`): with
`N = ⌊R / 6⌋` and `ρ = 2N + 1`, `π⁺(r, R) ≤ π⁺(r, ρ) ≤ P(separated at ρ, scale ε) + δ π⁺(r, N)` by
the half-plane outer step; the first term is at most `c_G⁻¹ P(separated at R)` by the gluing step,
and by induction and the window step from `N` to `R`,
`δ π⁺(r, N) ≤ (C / 2) P(separated at R)` once `δ ≤ c_W / 2`. Small ratios `R < 42r + 42` are
covered by `exists_pos_le_law_halfOuterSeparated`. -/
theorem exists_law_halfArmEvent_le_law_halfOuterSeparated {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞)
    {n : ℕ} (hn : 1000 * (j + 1) * (j + 1) ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ r₀ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r R : ℕ), r₀ ≤ r → 7 * r ≤ R →
      (R : ℕ∞) ≤ L →
      law q (halfArmEvent σ z r R) ≤ C * law q {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ (univ : Set ℤ)} := by
  obtain ⟨c₁, hc₁, rB, hbase⟩ := exists_pos_le_law_halfOuterSeparated σ hσ c hn
  obtain ⟨cW, hcW, hwin⟩ := exists_pos_le_law_half_window_step σ hσ c hn
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0∞, w = min cW 1 := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := (hw ▸ lt_min hcW one_pos).ne'
  have hwt : w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ min_le_right _ _)
  have hwc : w ≤ cW := hw ▸ min_le_left _ _
  obtain ⟨ε, hε, hε1, N₀, hstep⟩ :=
    exists_law_halfArmEventIn_diff_separated_le σ hσ c (ENNReal.half_pos hw0)
  obtain ⟨cG, hcG, N₁, hglue⟩ :=
    exists_pos_le_law_half_glue_step σ hσ c hn hε (hε1.trans (by norm_num))
  obtain ⟨g, hg⟩ : ∃ g : ℝ≥0∞, g = min cG 1 := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := (hg ▸ lt_min hcG one_pos).ne'
  have hgt : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg ▸ min_le_right _ _)
  have hgc : g ≤ cG := hg ▸ min_le_left _ _
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0∞, D = g⁻¹ + c₁⁻¹ := ⟨_, rfl⟩
  have hDt : D ≠ ⊤ := hD ▸ ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hg0,
    ENNReal.inv_ne_top.2 hc₁.ne'⟩
  refine ⟨2 * D, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hDt,
    max (max (rB + 7) (n * (n * n))) (max N₀ N₁), ?_⟩
  intro q L hCB z r R₀ hr
  have hrB : rB ≤ r := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr); omega
  have h7 : 7 ≤ r := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr); omega
  have hn3 : n * (n * n) ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hN₀ : N₀ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr)
  have hN₁ : N₁ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
  have hinv : ∀ {x y : ℝ≥0∞} {e : ℝ≥0∞}, e ≠ 0 → e ≠ ⊤ → e * x ≤ y → x ≤ e⁻¹ * y :=
    fun {x y e} he0 het h => by
      calc x = e⁻¹ * (e * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul]
        _ ≤ e⁻¹ * y := mul_le_mul' le_rfl h
  induction R₀ using Nat.strong_induction_on with
  | _ R ih =>
  intro hR hRL
  by_cases hsmall : R < 42 * r + 42
  · -- small ratios: the one-scale bound for the separated event
    have hb := hbase q L hCB z r R hrB hR (by omega) hRL
    have hc₁t : c₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hb.trans prob_le_one)
    calc law q (halfArmEvent σ z r R) ≤ 1 := prob_le_one
      _ = c₁⁻¹ * c₁ := (ENNReal.inv_mul_cancel hc₁.ne' hc₁t).symm
      _ ≤ (2 * D) * law q _ := by
          refine mul_le_mul' ?_ hb
          rw [hD, two_mul]
          exact le_trans le_add_self (add_le_add le_rfl le_add_self)
  · -- the induction step at `N = ⌊R / 6⌋`, `ρ = 2N + 1`
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = 2 * (R / 6) + 1 := ⟨_, rfl⟩
    have hNL : ((R / 6 : ℕ) : ℕ∞) ≤ L := le_trans (by exact_mod_cast (by omega : R / 6 ≤ R)) hRL
    obtain ⟨S, hS⟩ : ∃ S : Set (Config (LatticeSite 2)), S = {ω : Config (LatticeSite 2) |
          ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
            (∀ i, IsArm ω (σ i) z r (z - ρ) (z + ρ) (γ i)) ∧ ArmsDisjoint σ γ ∧
            (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
            (StrictMono fun i => landingPos (z - ρ) (z + ρ) (σ i) (γ i)) ∧
            ArmsOuterSeparated ω σ z ρ (4 * Real.sqrt ε * (R / 6 : ℕ)) ⌊Real.sqrt ε * (R / 6 : ℕ)⌋₊
              ⌊ε * (R / 6 : ℕ)⌋₊ γ ∧
            (∀ i, 6 * (ρ : ℝ) + 4 * Real.sqrt ε * (R / 6 : ℕ) ≤
                landingPos (z - ρ) (z + ρ) (σ i) (γ i) ∧
              (landingPos (z - ρ) (z + ρ) (σ i) (γ i) : ℝ) + 4 * Real.sqrt ε * (R / 6 : ℕ) ≤
                14 * ρ) ∧
            ∀ i, innerPos z r (σ i) (γ i) ∈ (fun _ => univ : Fin j → Set ℤ) i} := ⟨_, rfl⟩
    have h2 : law q (halfArmEvent σ z r ρ \ S) ≤ w / 2 * law q (halfArmEvent σ z r (R / 6)) := by
      rw [hS]
      exact hstep q L hCB z r (R / 6) ρ (fun _ => univ) hρ (by omega) (by omega) hNL
    -- the gluing step from `ρ` to `R`
    obtain ⟨tT, lamT, αT, βT, hw1, hw2, hw3, hwl, hw4, hw5⟩ := exists_top_windows_half hn z R
    have hG := hglue q L hCB z r (R / 6) ρ R (fun _ => univ) tT lamT αT βT hρ (by omega)
      (by omega) (by omega) (by omega) hRL hw1 hw2 hw3 hwl hw4 hw5
    obtain ⟨B, hB⟩ : ∃ B : Set (Config (LatticeSite 2)), B = {ω : Config (LatticeSite 2) |
          ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
            (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
            (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
            (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
            ArmsOuterSeparated ω σ z R
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
              (2 * (R / (n * n))) (R / (n * n)) γ ∧
            (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
                ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
              (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
                ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
            ∀ i, innerPos z r (σ i) (γ i) ∈ (univ : Set ℤ)} := ⟨_, rfl⟩
    have hGB : g * law q S ≤ law q B := by
      rw [hS, hB]
      refine (mul_le_mul' hgc le_rfl).trans (hG.trans (measure_mono ?_))
      rintro ω ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, -, hJ⟩
      exact ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, hJ⟩
    -- the window step from `N` to `R`
    have hW := hwin q L hCB z r (R / 6) R (fun _ => univ) tT lamT αT βT (by omega) (by omega)
      (by omega) (by omega) hRL hw1 hw2 hw3 hwl hw4 hw5
    have hWB := (mul_le_mul' hwc (le_refl _)).trans (hW.trans (measure_mono (show _ ⊆ B by
      rw [hB]
      rintro ω ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, -, hJ⟩
      exact ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, hJ⟩)))
    -- the induction hypothesis at `N`
    have hih := ih (R / 6) (by omega) (by omega) hNL
    rw [← hB]
    calc law q (halfArmEvent σ z r R)
        ≤ law q (halfArmEvent σ z r ρ) :=
          measure_mono (halfArmEvent_subset_of_le le_rfl (by omega) (by omega))
      _ ≤ law q S + law q (halfArmEvent σ z r ρ \ S) := tsub_le_iff_left.1 le_measure_sdiff
      _ ≤ g⁻¹ * law q B + w / 2 * (2 * D * (w⁻¹ * law q B)) := by
          refine add_le_add (hinv hg0 hgt hGB) (h2.trans (mul_le_mul' le_rfl ?_))
          exact hih.trans (mul_le_mul' le_rfl (hinv hw0 hwt hWB))
      _ = g⁻¹ * law q B + (2⁻¹ * 2) * (w * w⁻¹) * D * law q B := by
          rw [ENNReal.div_eq_inv_mul]; ring
      _ = g⁻¹ * law q B + D * law q B := by
          rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            ENNReal.mul_inv_cancel hw0 hwt, one_mul, one_mul]
      _ ≤ D * law q B + D * law q B := by
          gcongr
          rw [hD]
          exact le_self_add
      _ = 2 * D * law q B := by ring

/-- **Theorem 11, outer half, in the half-plane** (Nolin, Theorem 11 and §4.6, the external
extremities: arms landing in prescribed windows). For a colour sequence `σ` without two consecutive
arms of one colour and landing data `(η, θ)` in the upper part of the boundary
(`3/8 + η ≤ θ i`, `θ i + 2η ≤ 7/8`) there are `C < ⊤` and `r₀` such that for every law with crossing
bounds `c` up to scale `L` and `r₀ ≤ r`, `2r ≤ R ≤ L`: `π⁺_σ(r, R) ≤ C P(the j arms of the
half-plane from B_r(z) to ∂B_R(z) land in the windows window (16 R) θ η)`.

For `R ≥ 28r + 4`: `π⁺(r, R) ≤ π⁺(r, ⌊R / 4⌋) ≤ C₁ P(separated at ⌊R / 4⌋)` by the separated form,
and the window step into the windows of the landing data. For `2r ≤ R < 28r + 4`, the event is
bounded below: arms from the smaller box `B_{⌊R / 32⌋}(z)` landing in the windows are arms from
`B_r(z)` landing there (`halfArmEventTo_subset_of_le`), and those have probability at least
`c_W c₁` by the one-scale bound for the separated event and the window step. -/
theorem exists_law_halfArmEvent_le_law_halfArmEventIn_window {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {η : ℚ} {θ : Fin j → ℚ}
    (hθ : IsLanding η θ) (hθH : ∀ i, 3 / 8 + η ≤ θ i ∧ θ i + 2 * η ≤ 7 / 8) (c : ℕ → ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ r₀ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r R : ℕ), r₀ ≤ r → 2 * r ≤ R →
      (R : ℕ∞) ≤ L →
      law q (halfArmEvent σ z r R) ≤
        C * law q (halfArmEventIn σ z r R (fun _ => univ) (window (16 * R) θ η)) := by
  obtain ⟨n, hn, w, hw0, hwt, hwin⟩ := exists_pos_le_law_half_window_step_landing σ hσ hθ hθH c
  obtain ⟨C₁, hC₁, r₁, hsep⟩ := exists_law_halfArmEvent_le_law_halfOuterSeparated σ hσ c hn
  obtain ⟨c₁, hc₁, rB, hbase⟩ := exists_pos_le_law_halfOuterSeparated σ hσ c hn
  have hw0' : w ≠ 0 := hw0.ne'
  refine ⟨C₁ * w⁻¹ + (w * c₁)⁻¹,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC₁ (ENNReal.inv_ne_top.2 hw0'),
      ENNReal.inv_ne_top.2 (ENNReal.mul_pos hw0' hc₁.ne').ne'⟩,
    max (max r₁ (16 * rB + 32)) (2 * (n * (n * n)) + 64), ?_⟩
  intro q L hCB z r R hr hrR hRL
  have hr₁ : r₁ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
  have hrB : 16 * rB + 32 ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hn3 : 2 * (n * (n * n)) + 64 ≤ r := le_trans (le_max_right _ _) hr
  have hinv : ∀ {x y : ℝ≥0∞} {e : ℝ≥0∞}, e ≠ 0 → e ≠ ⊤ → e * x ≤ y → x ≤ e⁻¹ * y :=
    fun {x y e} he0 het h => by
      calc x = e⁻¹ * (e * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul]
        _ ≤ e⁻¹ * y := mul_le_mul' le_rfl h
  by_cases hbig : 28 * r + 4 ≤ R
  · -- large ratios: separation at `⌊R / 4⌋` and the window step to `R`
    have hNL : ((R / 4 : ℕ) : ℕ∞) ≤ L := le_trans (by exact_mod_cast (by omega : R / 4 ≤ R)) hRL
    have h1 := hsep q L hCB z r (R / 4) hr₁ (by omega) hNL
    have h2 := hwin q L hCB z r (R / 4) R (fun _ => univ) (by omega) (by omega) (by omega)
      (by omega) hRL
    calc law q (halfArmEvent σ z r R) ≤ law q (halfArmEvent σ z r (R / 4)) :=
          measure_mono (halfArmEvent_subset_of_le le_rfl (by omega) (by omega))
      _ ≤ C₁ * (w⁻¹ * law q (halfArmEventIn σ z r R (fun _ => univ) (window (16 * R) θ η))) :=
          h1.trans (mul_le_mul' le_rfl (hinv hw0' hwt h2))
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul' le_self_add le_rfl
  · -- small ratios: the event is bounded below
    have h1 := hbase q L hCB z (R / 32) (R / 4) (by omega) (by omega) (by omega)
      (le_trans (by exact_mod_cast (by omega : R / 4 ≤ R)) hRL)
    have h2 := hwin q L hCB z (R / 32) (R / 4) R (fun _ => univ) (by omega) (by omega) (by omega)
      (by omega) hRL
    have h3 : halfArmEventIn σ z (R / 32) R (fun _ => univ) (window (16 * R) θ η) ⊆
        halfArmEventIn σ z r R (fun _ => univ) (window (16 * R) θ η) :=
      halfArmEventTo_subset_of_le (by omega) (Icc_subset_Icc_add_one_sub_one (by omega))
    have h4 : w * c₁ ≤ law q (halfArmEventIn σ z r R (fun _ => univ) (window (16 * R) θ η)) :=
      (mul_le_mul' le_rfl h1).trans (h2.trans (measure_mono h3))
    have hwct : w * c₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h4.trans prob_le_one)
    calc law q (halfArmEvent σ z r R) ≤ 1 := prob_le_one
      _ = (w * c₁)⁻¹ * (w * c₁) :=
          (ENNReal.inv_mul_cancel (ENNReal.mul_pos hw0' hc₁.ne').ne' hwct).symm
      _ ≤ (C₁ * w⁻¹ + (w * c₁)⁻¹) * law q _ := mul_le_mul' le_add_self h4

/-- **Extendability, outwards, in the half-plane** (Nolin, Proposition 16 and §4.6, the outer
radius): for a colour sequence `σ` without two consecutive arms of one colour there are `C < ⊤` and
`r₀` such that for every law with crossing bounds `c` up to scale `L` and `r₀ ≤ r < R`, `2R ≤ L`:
`π⁺_σ(r, R) ≤ C π⁺_σ(r, 2R)`. For `R ≥ 7r` by the separated form of Theorem 11's outer half and the
window step from `R` to `2R`; for `R < 7r` by the one-scale lower bound for `π⁺(r, 2R)`. -/
theorem exists_law_halfArmEvent_le_law_halfArmEvent_two_mul {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ r₀ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r R : ℕ), r₀ ≤ r → r < R →
      ((2 * R : ℕ) : ℕ∞) ≤ L →
      law q (halfArmEvent σ z r R) ≤ C * law q (halfArmEvent σ z r (2 * R)) := by
  have hn : 1000 * (j + 1) * (j + 1) ≤ 1000 * (j + 1) * (j + 1) := le_rfl
  obtain ⟨C₁, hC₁, r₁, hsep⟩ := exists_law_halfArmEvent_le_law_halfOuterSeparated σ hσ c hn
  obtain ⟨cW, hcW, hwin⟩ := exists_pos_le_law_half_window_step σ hσ c hn
  obtain ⟨c₂, hc₂, hone⟩ := exists_pos_le_law_halfArmEvent σ c 14
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0∞, w = min cW 1 := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := (hw ▸ lt_min hcW one_pos).ne'
  have hwt : w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ min_le_right _ _)
  have hwc : w ≤ cW := hw ▸ min_le_left _ _
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, d = min c₂ 1 := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := (hd ▸ lt_min hc₂ one_pos).ne'
  have hdt : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hd ▸ min_le_right _ _)
  have hdc : d ≤ c₂ := hd ▸ min_le_left _ _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 1000 * (j + 1) * (j + 1) := ⟨_, rfl⟩
  refine ⟨C₁ * w⁻¹ + d⁻¹, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC₁
      (ENNReal.inv_ne_top.2 hw0), ENNReal.inv_ne_top.2 hd0⟩,
    max (max r₁ (4 * j + 1)) (m * (m * m) + 2), ?_⟩
  rw [← hm] at hsep hwin
  intro q L hCB z r R hr hrR hRL
  have hr₁ : r₁ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
  have hj : 4 * j + 1 ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hm3 : m * (m * m) + 2 ≤ r := le_trans (le_max_right _ _) hr
  have hinv : ∀ {x y : ℝ≥0∞} {e : ℝ≥0∞}, e ≠ 0 → e ≠ ⊤ → e * x ≤ y → x ≤ e⁻¹ * y :=
    fun {x y e} he0 het h => by
      calc x = e⁻¹ * (e * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul]
        _ ≤ e⁻¹ * y := mul_le_mul' le_rfl h
  have hRL' : (R : ℕ∞) ≤ L := le_trans (by exact_mod_cast (by omega : R ≤ 2 * R)) hRL
  by_cases hbig : 7 * r ≤ R
  · have h1 := hsep q L hCB z r R hr₁ hbig hRL'
    obtain ⟨tT, lamT, αT, βT, hw1, hw2, hw3, hwl, hw4, hw5⟩ := exists_top_windows_half
      (n := m) (by rw [hm]) z (2 * R)
    have h2 := hwin q L hCB z r R (2 * R) (fun _ => univ) tT lamT αT βT (by omega) le_rfl
      (by omega) (by omega) hRL hw1 hw2 hw3 hwl hw4 hw5
    have h3 := (mul_le_mul' hwc (le_refl _)).trans (h2.trans (measure_mono
      (show _ ⊆ halfArmEvent σ z r (2 * R) by
        rintro ω ⟨a, b, γ, hγ, hd, hH, ho, -, -, -, -⟩
        exact mem_halfArmEvent_iff.2 ⟨a, b, γ, hγ, hd, hH, ho⟩)))
    calc law q (halfArmEvent σ z r R)
        ≤ C₁ * (w⁻¹ * law q (halfArmEvent σ z r (2 * R))) :=
          h1.trans (mul_le_mul' le_rfl (hinv hw0 hwt h3))
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul' le_self_add le_rfl
  · have h1 : d ≤ law q (halfArmEvent σ z r (2 * R)) :=
      hdc.trans (hone q L hCB z r (2 * R) (by omega) (by omega) (by omega) hRL)
    calc law q (halfArmEvent σ z r R) ≤ 1 := prob_le_one
      _ = d⁻¹ * d := (ENNReal.inv_mul_cancel hd0 hdt).symm
      _ ≤ (C₁ * w⁻¹ + d⁻¹) * law q (halfArmEvent σ z r (2 * R)) :=
          mul_le_mul' le_add_self h1

/-! ### The a priori lower bound -/

/-- **The a priori lower bound in the half-plane** (Nolin, Proposition 14 and §4.6, lower half).
For a colour sequence `σ` without two consecutive arms of one colour there are `c₀ > 0`, `α > 0`
and `r₀` such that for every law with crossing bounds `c` up to scale `L` and `r₀ ≤ r < R ≤ L`:
`c₀ (r / R)^α ≤ π⁺_σ(r, R)`.

Proof: the separated half-plane event with parameters proportional to the radius has probability
at least `c₁` for `7r ≤ R < 14r` (`exists_pos_le_law_halfOuterSeparated`) and loses at most the
factor `w = min(c_W, 1/2)` when the radius doubles (`exists_pos_le_law_half_window_step`); with
`α = log_{1/2} w`, induction on `R` gives `P(separated at R) ≥ c₁ (7r / R)^α`. For `r < R < 7r` the
one-scale lower bound applies. -/
theorem exists_le_law_halfArmEvent_rpow {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) :
    ∃ c₀ α : ℝ, 0 < c₀ ∧ 0 < α ∧ ∃ r₀ : ℕ, ∀ (q : Sym2 (LatticeSite 2) → unitInterval)
      (L : ℕ∞), CrossingBounds q L c → ∀ (z : LatticeSite 2) (r R : ℕ), r₀ ≤ r → r < R →
        (R : ℕ∞) ≤ L → c₀ * ((r : ℝ) / R) ^ α ≤ (law q).real (halfArmEvent σ z r R) := by
  obtain ⟨n, hm⟩ : ∃ n : ℕ, n = 1000 * (j + 1) * (j + 1) := ⟨_, rfl⟩
  have hn : 1000 * (j + 1) * (j + 1) ≤ n := hm.ge
  obtain ⟨c₁, hc₁, rB, hbase⟩ := exists_pos_le_law_halfOuterSeparated σ hσ c hn
  obtain ⟨cW, hcW, hwin⟩ := exists_pos_le_law_half_window_step σ hσ c hn
  obtain ⟨c₂, hc₂, hone⟩ := exists_pos_le_law_halfArmEvent σ c 7
  -- real constants
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0∞, w = min cW (1 / 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ lt_min hcW (by norm_num)
  have hw2 : w ≤ 1 / 2 := hw ▸ min_le_right _ _
  have hwc : w ≤ cW := hw ▸ min_le_left _ _
  have hwt : w ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hw2
  have hwr0 : 0 < w.toReal := ENNReal.toReal_pos hw0.ne' hwt
  have hwr2 : w.toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by norm_num) hw2
    simpa using this
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ℝ, d₁ = (min c₁ 1).toReal := ⟨_, rfl⟩
  have hd₁0 : 0 < d₁ := hd₁ ▸ ENNReal.toReal_pos (lt_min hc₁ one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : ℝ, d₂ = (min c₂ 1).toReal := ⟨_, rfl⟩
  have hd₂0 : 0 < d₂ := hd₂ ▸ ENNReal.toReal_pos (lt_min hc₂ one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.logb (1 / 2) w.toReal := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    exact Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hwr0 (by linarith)
  have hαw : (1 / 2 : ℝ) ^ α = w.toReal := by
    rw [hα]; exact Real.rpow_logb (by norm_num) (by norm_num) hwr0
  refine ⟨min d₁ d₂, α, lt_min hd₁0 hd₂0, hα0, max (max rB (n * (n * n) + 2)) (4 * j + 1), ?_⟩
  intro q L hCB z r R hr hrR hRL
  have hrB : rB ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
  have hm3 : n * (n * n) + 2 ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hj4 : 4 * j + 1 ≤ r := le_trans (le_max_right _ _) hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hRr : (r : ℝ) ≤ R := by exact_mod_cast hrR.le
  have hR0 : (0 : ℝ) < R := hr0.trans_le hRr
  have hpow1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ α ≤ 1 := fun x hx0 hx1 =>
    Real.rpow_le_one hx0 hx1 hα0.le
  -- the separated event at `R ≥ 7r`, by induction on `R`
  have key : ∀ R : ℕ, 7 * r ≤ R → (R : ℕ∞) ≤ L →
      d₁ * ((7 * r : ℝ) / R) ^ α ≤ (law q {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ (univ : Set ℤ)}).toReal := by
    intro R
    induction R using Nat.strong_induction_on with
    | _ R ih =>
    intro hR hRL
    have hR0' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    by_cases hsmall : R < 14 * r
    · have hb := hbase q L hCB z r R hrB hR (by omega) hRL
      have h1 := hd₁ ▸ ENNReal.toReal_mono (measure_ne_top _ _) ((min_le_left _ _).trans hb)
      have h2 : ((7 * r : ℝ) / R) ^ α ≤ 1 := hpow1 _ (by positivity)
        (by rw [div_le_one hR0']; exact_mod_cast hR)
      nlinarith
    · have hNL : ((R / 2 : ℕ) : ℕ∞) ≤ L := le_trans (by exact_mod_cast (by omega : R / 2 ≤ R)) hRL
      have hih := ih (R / 2) (by omega) (by omega) hNL
      obtain ⟨tT, lamT, αT, βT, hw1, hw2', hw3, hwl, hw4, hw5⟩ := exists_top_windows_half hn z R
      have hW := hwin q L hCB z r (R / 2) R (fun _ => univ) tT lamT αT βT (by omega) (by omega)
        (by omega) (by omega) hRL hw1 hw2' hw3 hwl hw4 hw5
      have hWB := (mul_le_mul' hwc (le_refl _)).trans (hW.trans (measure_mono
        (show _ ⊆ {ω : Config (LatticeSite 2) |
          ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
            (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
            (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
            (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
            ArmsOuterSeparated ω σ z R
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
              (2 * (R / (n * n))) (R / (n * n)) γ ∧
            (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
                ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
              (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
                ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
            ∀ i, innerPos z r (σ i) (γ i) ∈ (univ : Set ℤ)} by
          rintro ω ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, -, hJ⟩
          exact ⟨a, b, γ, hγ, hd, hH, ho, hs, hL, hJ⟩)))
      have hWr := ENNReal.toReal_mono (measure_ne_top _ _) hWB
      rw [ENNReal.toReal_mul] at hWr
      -- `(7r / R)^α ≤ w (7r / N)^α` with `N = ⌊R / 2⌋`
      have hN0 : (0 : ℝ) < (R / 2 : ℕ) := by exact_mod_cast (by omega : 0 < R / 2)
      have hNR : ((R / 2 : ℕ) : ℝ) / R ≤ 1 / 2 := by
        rw [div_le_iff₀ hR0']
        have : ((R / 2 : ℕ) : ℝ) * 2 ≤ R := by exact_mod_cast (Nat.div_mul_le_self R 2)
        linarith
      have hsplit : (7 * r : ℝ) / R = (7 * r : ℝ) / (R / 2 : ℕ) * (((R / 2 : ℕ) : ℝ) / R) := by
        field_simp
      have hpow : ((7 * r : ℝ) / R) ^ α ≤ ((7 * r : ℝ) / (R / 2 : ℕ)) ^ α * w.toReal := by
        rw [hsplit, Real.mul_rpow (by positivity) (by positivity), ← hαw]
        gcongr
      calc d₁ * ((7 * r : ℝ) / R) ^ α ≤ d₁ * (((7 * r : ℝ) / (R / 2 : ℕ)) ^ α * w.toReal) :=
            mul_le_mul_of_nonneg_left hpow hd₁0.le
        _ = w.toReal * (d₁ * ((7 * r : ℝ) / (R / 2 : ℕ)) ^ α) := by ring
        _ ≤ w.toReal * (law q _).toReal := mul_le_mul_of_nonneg_left hih hwr0.le
        _ ≤ _ := hWr
  -- conclusion
  have hrRpow : ((r : ℝ) / R) ^ α ≤ 1 := hpow1 _ (by positivity) (by rw [div_le_one hR0]; exact hRr)
  have hrRpos : 0 ≤ ((r : ℝ) / R) ^ α := by positivity
  rw [Measure.real]
  by_cases hbig : 7 * r ≤ R
  · have h1 := key R hbig hRL
    have h2 := ENNReal.toReal_mono (measure_ne_top (law q) _) (measure_mono (μ := law q)
      (show {ω : Config (LatticeSite 2) |
        ∃ (a b : Fin j → LatticeSite 2) (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
          (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
          (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
          (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
          ArmsOuterSeparated ω σ z R
            ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ)
            (2 * (R / (n * n))) (R / (n * n)) γ ∧
          (∀ i, 6 * (R : ℝ) + ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) :
              ℝ) ≤ landingPos (z - R) (z + R) (σ i) (γ i) ∧
            (landingPos (z - R) (z + R) (σ i) (γ i) : ℝ) +
              ((2 * (((64 * n + 24 * j + 24) * (R / (n * n)) : ℕ) : ℤ) - 1 : ℤ) : ℝ) ≤ 14 * R) ∧
          ∀ i, innerPos z r (σ i) (γ i) ∈ (univ : Set ℤ)} ⊆ halfArmEvent σ z r R by
        rintro ω ⟨a, b, γ, hγ, hd, hH, ho, -, -, -⟩
        exact mem_halfArmEvent_iff.2 ⟨a, b, γ, hγ, hd, hH, ho⟩))
    have h3 : ((r : ℝ) / R) ^ α ≤ ((7 * r : ℝ) / R) ^ α := by
      gcongr
      linarith
    calc min d₁ d₂ * ((r : ℝ) / R) ^ α ≤ d₁ * ((7 * r : ℝ) / R) ^ α :=
          mul_le_mul (min_le_left _ _) h3 hrRpos hd₁0.le
      _ ≤ _ := h1.trans h2
  · have h1 : d₂ ≤ (law q (halfArmEvent σ z r R)).toReal :=
      hd₂ ▸ ENNReal.toReal_mono (measure_ne_top _ _)
        ((min_le_left _ _).trans (hone q L hCB z r R (by omega) hrR (by omega) hRL))
    calc min d₁ d₂ * ((r : ℝ) / R) ^ α ≤ d₂ * 1 :=
          mul_le_mul (min_le_right _ _) hrRpow hrRpos hd₂0.le
      _ ≤ _ := by rw [mul_one]; exact h1

end PercLib.Models.Planar
