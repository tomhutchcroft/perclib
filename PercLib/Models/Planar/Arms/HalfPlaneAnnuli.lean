/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Proposition 12 and Theorem 24; W. Werner, Lectures on
two-dimensional critical percolation, IAS/Park City Mathematics Series 16 (2009),
arXiv:0710.0856, first exercise sheet (two- and three-arm exponents in the half-plane).
-/
module

public import PercLib.Models.Planar.Arms.HalfPlaneThreeArms

/-!
# Half-plane arm events in half-annuli

The half-plane arm events `halfArmEvent σ z r R` for a positive inner radius `r`: `j` disjoint
arms of colours `σ` in the upper half-plane through `z`, from `B_r(z)` to the boundary of
`B_R(z)`, landing in increasing order.

* **Monotonicity in the inner radius.** Starting each arm at its last vertex (open) or face (dual)
  touching a larger inner box `B_{r'}(z)` gives an arm from `B_{r'}(z)`. The new arms are final
  parts of the old ones, so they stay in the half-plane and land where the old ones did, in
  increasing order, and they are disjoint. With the monotonicity in the outer radius
  (`halfArmEventIn_subset_halfArmEventIn_of_le`), `A⁺_σ(r, R) ⊆ A⁺_σ(r', R')` for
  `r ≤ r' < R' ≤ R`.
* **Upper half of quasi-multiplicativity.** `A⁺_σ(r₁, r₂)` reads only edges inside `B_{r₂}(z)`
  and `A⁺_σ(r₂, r₃)` only edges with an end outside `B_{r₂}(z)`, so the two events are
  independent, and by monotonicity `P(A⁺_σ(r₁, r₃)) ≤ P(A⁺_σ(r₁, r₂)) P(A⁺_σ(r₂, r₃))` for every
  product law and `r₁ < r₂ < r₃`.
* **Lower bounds across half-annuli.** With `r₁ = 0`, `P(A⁺_σ(0, R)) ≤ P(A⁺_σ(0, r)) P(A⁺_σ(r, R))`,
  so point bounds `c / R^k ≤ P(A⁺_σ(0, R))` and `P(A⁺_σ(0, r)) ≤ C / r^k` give
  `(c / C) (r / R)^k ≤ P(A⁺_σ(r, R))`. At `1/2` this gives `c (r / R) ≤ P(A⁺_σ(r, R))` for two
  arms, open and dual (`k = 1`), and `c (r / R)² ≤ P(A⁺_σ(r, R))` for three arms, dual, open, dual
  or open, dual, open (`k = 2`), for `1 ≤ r < R` and every centre.

## Main results

* `halfArmEventTo_subset_of_le` (inner radius, landing windows kept),
  `halfArmEvent_subset_of_le`: monotonicity in the radii.
* `law_halfArmEvent_le_mul`: the upper half of quasi-multiplicativity in the half-plane.
* `div_mul_div_pow_le_law_halfArmEvent`: point bounds of order `R^{-k}` give a lower bound of order
  `(r / R)^k` across half-annuli.
* `exists_pos_mul_div_le_law_halfArmEvent_two`: two arms, open and dual, across a half-annulus,
  with probability at least `c r / R`.
* `exists_pos_mul_div_sq_le_law_halfArmEvent_three`,
  `exists_pos_mul_div_sq_le_law_halfArmEvent_three_open`: three arms, dual–open–dual and
  open–dual–open, across a half-annulus, with probability at least `c (r / R)²`.

## Implementation notes

* As in the plane (`multiArmEvent_subset_of_le`), the monotonicity in the radii needs `r' < R'`,
  and the upper half of quasi-multiplicativity needs `r₁ < r₂`.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site PercLib.Probability
open scoped ENNReal

namespace PercLib.Models.Planar

/-! ### Monotonicity in the radii -/

section Monotone

variable {j : ℕ} {σ : Fin j → Bool} {z : LatticeSite 2} {r : ℕ} {lo hi : LatticeSite 2}
  {I : Fin j → Set ℤ}

/-- **Monotonicity in the inner radius, in the half-plane.** Arms in the half-plane from `B_r(z)`
give arms in the half-plane from any larger box `B_{r'}(z)` inside the interior of the outer box,
with the same landing positions: start each arm at its last vertex (open) or face (dual) touching
`B_{r'}(z)`. -/
theorem halfArmEventTo_subset_of_le {r' : ℕ} (hr : r ≤ r')
    (hB : Icc (z - r') (z + r') ⊆ Icc (lo + 1) (hi - 1)) :
    halfArmEventTo σ z r lo hi (fun _ => univ) I ⊆
      halfArmEventTo σ z r' lo hi (fun _ => univ) I := by
  rintro ω ⟨a, b, γ, hγ, hd, hH, hw, ho⟩
  choose x q s hqs hs using fun i => (hγ i).exists_append_eq_of_le hr
  have hland : ∀ i, landingPos lo hi (σ i) (s i) = landingPos lo hi (σ i) (γ i) := fun i => by
    rw [← hqs i, landingPos_append _ ((hs i).not_nil hB)]
  refine ⟨x, b, s, hs, hd.mono (fun i v hv => ?_) (fun i v hv => ?_), fun i v hv => hH i v ?_,
    fun i => ⟨mem_univ _, by rw [hland]; exact (hw i).2⟩,
    fun i k hik => (hland i).trans_lt ((ho hik).trans_eq (hland k).symm)⟩
  · rw [← hqs i, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    exact List.mem_append_right _ hv
  · rw [← hqs i, SimpleGraph.Walk.tail_support_append]
    exact List.mem_append_right _ hv
  · rw [← hqs i, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr hv

/-- **Monotonicity in the radii, in the half-plane.** For `r ≤ r' < R' ≤ R`, `j` disjoint arms of
colours `σ` in the upper half-plane through `z`, from `B_r(z)` to the boundary of `B_R(z)` and
landing in increasing order, give such arms from `B_{r'}(z)` to the boundary of `B_{R'}(z)`. The
inner radius must stay below the outer one: for `r' = R'` the arms have no step and the event no
longer depends on the configuration. -/
theorem halfArmEvent_subset_of_le {r' R R' : ℕ} (hr : r ≤ r') (hR : R' ≤ R) (hr' : r' < R') :
    halfArmEvent σ z r R ⊆ halfArmEvent σ z r' R' := fun _ hω =>
  halfArmEventTo_subset_of_le hr (Icc_subset_Icc_add_one_sub_one hr')
    (halfArmEventIn_subset_halfArmEventIn_of_le (hr.trans_lt hr') hR hω)

end Monotone

/-! ### Upper half of quasi-multiplicativity -/

/-- **Upper half of quasi-multiplicativity in the half-plane.** For `r₁ < r₂ < r₃` and every
product law, `P(A⁺_σ(r₁, r₃)) ≤ P(A⁺_σ(r₁, r₂)) P(A⁺_σ(r₂, r₃))`: arms in the half-plane across the
half-annulus between `B_{r₁}(z)` and `B_{r₃}(z)` cross both smaller half-annuli (monotonicity in
the radii), and the two smaller events read disjoint sets of edges, those inside `B_{r₂}(z)` and
those with an end outside it, so they are independent. -/
theorem law_halfArmEvent_le_mul (q : Sym2 (LatticeSite 2) → unitInterval) {j : ℕ}
    (σ : Fin j → Bool) (z : LatticeSite 2) {r₁ r₂ r₃ : ℕ} (h₁ : r₁ < r₂) (h₂ : r₂ < r₃) :
    law q (halfArmEvent σ z r₁ r₃) ≤
      law q (halfArmEvent σ z r₁ r₂) * law q (halfArmEvent σ z r₂ r₃) := by
  have hsub : halfArmEvent σ z r₁ r₃ ⊆ halfArmEvent σ z r₁ r₂ ∩ halfArmEvent σ z r₂ r₃ :=
    fun ω hω => ⟨halfArmEvent_subset_of_le le_rfl h₂.le h₁ hω,
      halfArmEvent_subset_of_le h₁.le le_rfl h₂ hω⟩
  refine (MeasureTheory.measure_mono hsub).trans (le_of_eq ?_)
  set P : Set (Sym2 (LatticeSite 2)) := {e | ∀ v ∈ e, v ∈ Icc (z - r₂) (z + r₂)}
  set Q : Set (Sym2 (LatticeSite 2)) := {e | ∃ v ∈ e, v ∉ Icc (z - r₂) (z + r₂)}
  have hPQ : Disjoint P Q := Set.disjoint_left.2 fun e he ⟨v, hv, hvB⟩ => hvB (he v hv)
  have hmem : ∀ {ω ω' : Config (LatticeSite 2)} {S : Set (Sym2 (LatticeSite 2))},
      ω ∩ S = ω' ∩ S → ∀ e ∈ S, (e ∈ ω ↔ e ∈ ω') := fun h e he => by
    have := congrArg (e ∈ ·) h
    simp only [mem_inter_iff, eq_iff_iff] at this
    exact ⟨fun h' => (this.1 ⟨h', he⟩).1, fun h' => (this.2 ⟨h', he⟩).1⟩
  exact PercLib.Probability.prodBernoulli_inter_of_determined q hPQ
    (measurableSet_halfArmEvent _ _ _ _) (measurableSet_halfArmEvent _ _ _ _)
    (fun ω ω' h => mem_halfArmEventTo_iff_of_agree fun e _ he _ => hmem h e he)
    (fun ω ω' h => mem_halfArmEventTo_iff_of_agree fun e _ _ he => hmem h e he)

/-! ### Lower bounds across half-annuli -/

/-- **From point bounds to half-annuli.** For a law with every edge of `ℤ²` open with the same
probability, a lower bound `c / R^k` on the probability of the half-plane event to distance `R` at
the centre `0` and an upper bound `C / r^k` on that to distance `r`, `0 < r < R`, give the lower
bound `(c / C) (r / R)^k` across the half-annulus between `B_r(z)` and `B_R(z)`, at every centre
`z`: by the upper half of quasi-multiplicativity and translation invariance,
`P(A⁺_σ(0, R)) ≤ P(A⁺_σ(0, r)) P(A⁺_σ(r, R))`. -/
theorem div_mul_div_pow_le_law_halfArmEvent {q : Sym2 (LatticeSite 2) → unitInterval} {p : ℝ}
    (hq : ∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = p) {j : ℕ} (σ : Fin j → Bool)
    (z : LatticeSite 2) {k r R : ℕ} {c C : ℝ} (hr : 0 < r) (hrR : r < R) (hC : 0 < C)
    (hlow : c / R ^ k ≤ (law q).real (halfArmEvent σ 0 0 R))
    (hup : (law q).real (halfArmEvent σ 0 0 r) ≤ C / r ^ k) :
    c / C * ((r : ℝ) / R) ^ k ≤ (law q).real (halfArmEvent σ z r R) := by
  have hqm : (law q).real (halfArmEvent σ z 0 R) ≤
      (law q).real (halfArmEvent σ z 0 r) * (law q).real (halfArmEvent σ z r R) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (law_halfArmEvent_le_mul q σ z hr hrR)
    rw [ENNReal.toReal_mul] at h
    exact h
  have h0 : ∀ s : ℕ,
      (law q).real (halfArmEvent σ z 0 s) = (law q).real (halfArmEvent σ 0 0 s) := fun s => by
    rw [measureReal_def, measureReal_def, law_halfArmEvent_eq_law_halfArmEvent_zero hq]
  rw [h0, h0] at hqm
  have hP : 0 ≤ (law q).real (halfArmEvent σ z r R) := measureReal_nonneg
  have key : c / R ^ k ≤ C / r ^ k * (law q).real (halfArmEvent σ z r R) :=
    hlow.trans (hqm.trans (mul_le_mul_of_nonneg_right hup hP))
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hR' : (0 : ℝ) < R := by exact_mod_cast hr.trans hrR
  calc c / C * ((r : ℝ) / R) ^ k = c / R ^ k * (r ^ k / C) := by
        rw [div_pow]
        ring
    _ ≤ C / r ^ k * (law q).real (halfArmEvent σ z r R) * (r ^ k / C) := by gcongr
    _ = (law q).real (halfArmEvent σ z r R) := by field_simp

/-- **Two arms across a half-annulus** (Nolin, Proposition 12 and Theorem 24(1)). At `1/2`, for
`1 ≤ r < R`, the probability that there are an open arm and, counterclockwise after it, a dual
arm in the upper half-plane through `z` from `B_r(z)` to the boundary of `B_R(z)` is at least
`c r / R`. -/
theorem exists_pos_mul_div_le_law_halfArmEvent_two :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ (z : LatticeSite 2) (r R : ℕ), 1 ≤ r → r < R →
        c * ((r : ℝ) / R) ≤ (law q).real (halfArmEvent ![true, false] z r R) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_halfArmEvent_two_bounds
  refine ⟨c / C, div_pos hc hC, fun q hq z r R hr hrR => ?_⟩
  have := div_mul_div_pow_le_law_halfArmEvent hq ![true, false] z (k := 1) hr hrR hC
    (by rw [pow_one]; exact (h q hq R (hr.trans hrR.le)).1) (by rw [pow_one]; exact (h q hq r hr).2)
  rwa [pow_one] at this

/-- **Three arms across a half-annulus, dual–open–dual** (Nolin, Proposition 12 and
Theorem 24(2)). At `1/2`, for `1 ≤ r < R`, the probability that there are a dual arm,
counterclockwise after it an open arm, and after that a dual arm in the upper half-plane through
`z` from `B_r(z)` to the boundary of `B_R(z)` is at least `c (r / R)²`. -/
theorem exists_pos_mul_div_sq_le_law_halfArmEvent_three :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ (z : LatticeSite 2) (r R : ℕ), 1 ≤ r → r < R →
        c * ((r : ℝ) / R) ^ 2 ≤ (law q).real (halfArmEvent ![false, true, false] z r R) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_halfArmEvent_three_bounds
  exact ⟨c / C, div_pos hc hC, fun q hq z r R hr hrR =>
    div_mul_div_pow_le_law_halfArmEvent hq _ z hr hrR hC (h q hq R (hr.trans hrR.le)).1
      (h q hq r hr).2⟩

/-- **Three arms across a half-annulus, open–dual–open** (Nolin, Proposition 12 and
Theorem 24(2)). At `1/2`, for `1 ≤ r < R`, the probability that there are an open arm,
counterclockwise after it a dual arm, and after that an open arm in the upper half-plane through
`z` from `B_r(z)` to the boundary of `B_R(z)` is at least `c (r / R)²`. -/
theorem exists_pos_mul_div_sq_le_law_halfArmEvent_three_open :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) →
      ∀ (z : LatticeSite 2) (r R : ℕ), 1 ≤ r → r < R →
        c * ((r : ℝ) / R) ^ 2 ≤ (law q).real (halfArmEvent ![true, false, true] z r R) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_halfArmEvent_open_dual_open_bounds
  exact ⟨c / C, div_pos hc hC, fun q hq z r R hr hrR =>
    div_mul_div_pow_le_law_halfArmEvent hq _ z hr hrR hC (h q hq R (hr.trans hrR.le)).1
      (h q hq r hr).2⟩

end PercLib.Models.Planar
