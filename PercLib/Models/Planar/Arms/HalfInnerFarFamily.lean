/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Section 4.4, proof of Theorem 11 (separation at the internal
extremities of the arms), and Section 4.6 (the half-plane versions).
-/
module

public import PercLib.Models.Planar.Arms.HalfInnerSeparation
public import PercLib.Models.Planar.Arms.HalfPlaneAnnuli
public import PercLib.Models.Planar.Arms.InnerFarFamily

/-!
# The far inner family in a half-plane

The inner separation step in the half-plane (`exists_half_inner_separating_event`) excludes, on its
good event, arms of either colour from the box of radius `N` about a half-plane corner of `B_ρ(z)`
(a top corner `(z₀ ± ρ, z₁ + ρ)` or a point `(z₀ ± ρ, z₁)` of the line) to the boundary of the box
of radius `ρ` about it. Every arm of the half-plane from `B_ρ(z)` to a far boundary therefore
starts at least `N + 1` from the ends of its side; on a half-side the lower end is the point of the
line, so the start lies at least `N + 1` above the line. This file records that property in the
probability form of the inner step, as in the plane (`exists_law_multiArmEvent_diff_far_le`): the
separating event depends only on the edges inside `B_{2ρ}(z)`, the half-plane arm event from
`B_{2ρ+1}(z)` only on the edges with an end outside `B_{2ρ+1}(z)`, so they are independent.

## Main results

* `far_of_notMem_corner_half`: a start in no half-plane corner zone is at least `N + 1` from the
  ends of its side.
* `far_of_isArm_half`: an arm of the half-plane starting near no half-plane corner has its start at
  least `N + 1` from the ends of its side.
* `exists_law_halfArmEvent_diff_far_le`: the inner separation step in the half-plane, probability
  form, with the starts far from the corners:
  `P(A⁺(ρ, R) \ far separated family) ≤ δ P(A⁺(2ρ + 1, R))`.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site
open scoped ENNReal

namespace PercLib.Models.Planar

variable {ω : Config (LatticeSite 2)}

/-! ### Starts far from the half-plane corners -/

/-- **Far from the half-plane corners.** A point `a` of `B_ρ(z)` (an open start) or of the faces
touching it (a dual start) in the half-plane `{v | z₁ ≤ v₁}` that lies in none of the four
half-plane corner zones of radius `N` (the boxes `κ ± N`, enlarged by one face row for a dual
start, about the top corners `(z₀ ± ρ, z₁ + ρ)` and the points `(z₀ ± ρ, z₁)` of the line) has its
first coordinate at least `N + 1` from both ends of `[z₀ - ρ, z₀ + ρ]`, or its second coordinate at
least `N + 1` from both ends of `[z₁, z₁ + ρ]`. -/
theorem far_of_notMem_corner_half {c : Bool} {z a : LatticeSite 2} {N ρ : ℕ}
    (ha : a ∈ cond c (Icc (z - (ρ : LatticeSite 2)) (z + ρ)) (Icc (z - ρ - 1) (z + ρ)))
    (haH : z 1 ≤ a 1)
    (hκ : ∀ κ : LatticeSite 2, (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) → (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) →
      a ∉ cond c (Icc (κ - (N : LatticeSite 2)) (κ + N)) (Icc (κ - N - 1) (κ + N))) :
    (z 0 - ρ + N + 1 ≤ a 0 ∧ a 0 + N + 1 ≤ z 0 + ρ) ∨
      (z 1 + N + 1 ≤ a 1 ∧ a 1 + N + 1 ≤ z 1 + ρ) := by
  have hd : (0 : ℤ) ≤ cond c 0 1 ∧ (cond c 0 1 : ℤ) ≤ 1 := by cases c <;> simp
  have hlo : z 0 - ρ - cond c 0 1 ≤ a 0 ∧ a 0 ≤ z 0 + ρ ∧ a 1 ≤ z 1 + ρ := by
    cases c <;> simp only [Bool.cond_true, Bool.cond_false] at ha ⊢ <;>
      rw [mem_Icc_two_iff] at ha <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at ha <;> omega
  have key : ∀ κ0 κ1 : ℤ, (κ0 = z 0 - ρ ∨ κ0 = z 0 + ρ) → (κ1 = z 1 ∨ κ1 = z 1 + ρ) →
      κ0 - N - cond c 0 1 ≤ a 0 → a 0 ≤ κ0 + N → κ1 - N - cond c 0 1 ≤ a 1 →
      a 1 ≤ κ1 + N → False := by
    intro κ0 κ1 e0 e1 l0 u0 l1 u1
    refine hκ ![κ0, κ1] (by simpa using e0) (by simpa using e1) ?_
    cases c <;> simp only [Bool.cond_true, Bool.cond_false] at l0 l1 ⊢ <;>
      rw [mem_Icc_two_iff] <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
  by_contra hcon
  have h0 : a 0 ≤ z 0 - ρ + N ∨ z 0 + ρ - N ≤ a 0 := by omega
  have h1 : a 1 ≤ z 1 + N ∨ z 1 + ρ - N ≤ a 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact key (z 0 - ρ) (z 1) (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
      (by omega)
  · exact key (z 0 - ρ) (z 1 + ρ) (Or.inl rfl) (Or.inr rfl) (by omega) (by omega) (by omega)
      (by omega)
  · exact key (z 0 + ρ) (z 1) (Or.inr rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
      (by omega)
  · exact key (z 0 + ρ) (z 1 + ρ) (Or.inr rfl) (Or.inr rfl) (by omega) (by omega) (by omega)
      (by omega)

/-- **Arms of the half-plane start far from the half-plane corners** when no arm of their colour
runs from the box of radius `N` about a half-plane corner of `B_ρ(z)` (a top corner or a point
`(z₀ ± ρ, z₁)` of the line) to the boundary of the box of radius `ρ` about it: the start of an arm
of the half-plane `{v | z₁ ≤ v₁}` from `B_ρ(z)` to the boundary of `B_R(z)`, `2ρ + 1 ≤ R`, has its
first coordinate at least `N + 1` from both ends of `[z₀ - ρ, z₀ + ρ]` (a start on the top side) or
its second coordinate at least `N + 1` from both ends of `[z₁, z₁ + ρ]` (a start on a half-side, at
least `N + 1` above the line). -/
theorem far_of_isArm_half {c : Bool} {z : LatticeSite 2} {N ρ R : ℕ} {a b : LatticeSite 2}
    {γ : (zdGraph 2).Walk a b} (h : IsArm ω c z ρ (z - R) (z + R) γ) (hR : 2 * ρ + 1 ≤ R)
    (hH : ∀ v ∈ γ.support, z 1 ≤ v 1)
    (hcor : ∀ κ : LatticeSite 2, (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) →
      (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) → ω ∉ multiArmEvent ![c] κ N ρ) :
    (z 0 - ρ + N + 1 ≤ a 0 ∧ a 0 + N + 1 ≤ z 0 + ρ) ∨
      (z 1 + N + 1 ≤ a 1 ∧ a 1 + N + 1 ≤ z 1 + ρ) := by
  rw [isArm_iff_cond] at h
  obtain ⟨hc, hE⟩ := h
  refine far_of_notMem_corner_half hc.start_mem (hH a γ.start_mem_support) fun κ h0 h1 hmem =>
    hcor κ h0 h1
      (mem_multiArmEvent_one_of_walk γ hE γ.start_mem_support hmem fun hb => hc.end_notMem ?_)
  cases c <;> simp only [Bool.cond_true, Bool.cond_false] at hb ⊢ <;>
    rw [mem_Icc_two_iff] at hb ⊢ <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hb ⊢ <;> omega

/-! ### The probability form -/

/-- **The inner separation step in the half-plane with starts far from the corners** (probability
form). Under the constants of `exists_half_inner_separating_event` (`0 < η ≤ 1 / 256`, an odd width
`w ≥ 7`), for `2ρ + 1 = wN`, `N₀ ≤ N`, `2ρ + 2 ≤ R` and `ρ ≤ L`: the probability that the half-plane
`j`-arm event from `B_ρ(z)` to the boundary of `B_R(z)` occurs but no family of its arms (arms of
the half-plane landing in increasing order) is separated at the inner boundary (separation
`s = 4 √η N`, fences `(⌊√η N⌋, ⌊η N⌋)`) with every start at least `N + 1` from the ends of its
side (on a half-side, at least `N + 1` above the line; this replaces the margins of the inner
positions from the line in `exists_half_inner_separating_event`), is at most `δ` times the
probability of the half-plane `j`-arm event from `B_{2ρ+1}(z)` to the boundary of `B_R(z)`. -/
theorem exists_law_halfArmEvent_diff_far_le {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 256 ∧ ∃ w N₀ : ℕ, 7 ≤ w ∧ w % 2 = 1 ∧
      ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞), CrossingBounds q L c →
      ∀ (z : LatticeSite 2) (N ρ R : ℕ), 2 * ρ + 1 = w * N → N₀ ≤ N → 2 * ρ + 2 ≤ R →
      (ρ : ℕ∞) ≤ L →
      law q (halfArmEvent σ z ρ R \ {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
        (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
        ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ γ ∧
        ∀ i, (z 0 - ρ + N + 1 ≤ a i 0 ∧ a i 0 + N + 1 ≤ z 0 + ρ) ∨
          (z 1 + N + 1 ≤ a i 1 ∧ a i 1 + N + 1 ≤ z 1 + ρ)}) ≤
        δ * law q (halfArmEvent σ z (2 * ρ + 1) R) := by
  obtain ⟨η, hη, hη1, w, N₀, hw, hwo, hG⟩ := exists_half_inner_separating_event σ hσ c hδ
  refine ⟨η, hη, hη1, w, N₀, hw, hwo, fun q L h z N ρ R hρ hN hR hρL => ?_⟩
  obtain ⟨G, hGm, hGd, hGl, hGcor, hGsep⟩ := hG q L h z N ρ hρ hN hρL
  have hAm : MeasurableSet (halfArmEvent σ z (2 * ρ + 1) R) := measurableSet_halfArmEvent σ z _ R
  -- the half-plane arm event from `B_{2ρ+1}(z)` reads only the edges with an end outside
  -- `B_{2ρ+1}(z)`, the separating event only the edges inside `B_{2ρ}(z)`
  set P : Set (Sym2 (LatticeSite 2)) := {e | ∃ v ∈ e, v ∉
    Icc (z - ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (z + ((2 * ρ + 1 : ℕ) : LatticeSite 2))} with hP
  set Q : Set (Sym2 (LatticeSite 2)) := {e | ∀ v ∈ e, v ∈
    Icc (z - ((2 * ρ : ℕ) : LatticeSite 2)) (z + ((2 * ρ : ℕ) : LatticeSite 2))} with hQ
  have hPQ : Disjoint P Q := Set.disjoint_left.2 fun e ⟨v, hv, hvB⟩ heQ => hvB (by
    have := heQ v hv
    rw [mem_Icc_two_iff] at this ⊢
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at this ⊢
    push_cast at this ⊢
    omega)
  have hmem : ∀ {ω ω' : Config (LatticeSite 2)} {S : Set (Sym2 (LatticeSite 2))},
      ω ∩ S = ω' ∩ S → ∀ e ∈ S, (e ∈ ω ↔ e ∈ ω') := fun h e he => by
    have := congrArg (e ∈ ·) h
    simp only [mem_inter_iff, eq_iff_iff] at this
    exact ⟨fun h' => (this.1 ⟨h', he⟩).1, fun h' => (this.2 ⟨h', he⟩).1⟩
  have hind : law q (halfArmEvent σ z (2 * ρ + 1) R ∩ Gᶜ) =
      law q (halfArmEvent σ z (2 * ρ + 1) R) * law q Gᶜ :=
    PercLib.Probability.prodBernoulli_inter_of_determined q hPQ hAm hGm.compl
      (fun ω ω' hωω' => mem_halfArmEventTo_iff_of_agree fun e _ _ he => hmem hωω' e he)
      fun ω ω' hωω' => not_congr (hGd ω ω' hωω')
  have hGc : law q Gᶜ ≤ δ := by
    rw [prob_compl_eq_one_sub hGm, tsub_le_iff_right, add_comm]
    exact tsub_le_iff_right.1 hGl
  calc _ ≤ law q (halfArmEvent σ z (2 * ρ + 1) R ∩ Gᶜ) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨hA, hnot⟩ := hω
        refine ⟨halfArmEvent_subset_of_le (by omega) le_rfl (by omega) hA, fun hωG => hnot ?_⟩
        obtain ⟨a, b, γ, hγ, hd, hH, ho, hsep, -⟩ := hGsep R (by omega) ω ⟨hA, hωG⟩
        exact ⟨a, b, γ, hγ, hd, hH, ho, hsep, fun i =>
          far_of_isArm_half (hγ i) (by omega) (hH i) fun κ h0 h1 => hGcor ω hωG (σ i) κ h0 h1⟩
    _ = law q (halfArmEvent σ z (2 * ρ + 1) R) * law q Gᶜ := hind
    _ ≤ law q (halfArmEvent σ z (2 * ρ + 1) R) * δ := by gcongr
    _ = δ * law q (halfArmEvent σ z (2 * ρ + 1) R) := mul_comm _ _

end PercLib.Models.Planar
