/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Sections 4.4 to 4.6 (quasi-multiplicativity, Proposition 17).
-/
module

public import PercLib.Models.Planar.Arms.HalfInnerGluing
public import PercLib.Models.Planar.Arms.InnerFamilyGluing

/-!
# The two-sided gluing in a half-plane

The two-sided gluing with regions disjoint by colour (`InnerFamilyGluing.lean`) for the arms of
the half-plane `{v | z₁ ≤ v₁}`, landing in increasing order, for colour sequences with no two
consecutive arms of one colour (`σ i ≠ σ (i + 1)`; the first and the last arm may have one colour).
A family of arms of the half-plane separated at the outer boundary of `B_R(z)` and a family of arms
of the half-plane separated at the inner boundary of `B_{R'}(z)` are joined through corridors of
the half-plane into arms of the half-plane from `B_r(z)` to the boundary of `B_{R₃}(z)`, at a
constant cost.

The colour hypothesis enters the plane's proof only through the two barriers (at the outer
boundary inside `exists_isArm_of_glue`, at the inner boundary `notMem_support_of_subset_Icc_start`)
and the order of the glued family. In the half-plane they come from `exists_isArm_of_glue_half` and
`notMem_support_of_subset_Icc_start_half` (both resting on the virtual arm below the line), which
ask every walk involved to lie in the half-plane. The joining walks lie in the corridors and in the
boxes about the possible ends and starts, so these are asked to lie in the half-plane; for straight
corridors this holds when no corridor stands on the bottom side and the corridors on the half-sides
are at least `2S` above the line.

## Main results

* `measurableSet_setOf_halfInnerSeparated_forall_mem`: measurability of the event of arms of the
  half-plane separated at the inner boundary, with confined starts.
* `law_inter_eq_mul_of_separated_half`: independence of the two families of the half-plane.
* `two_sided_side_facts_half`: a straight corridor off the bottom side, at least `2S` above the
  line on the half-sides, and the boxes about its windows lie in the half-plane.
* `law_mul_mul_prod_le_law_of_two_sided_of_colour_half`: the two-sided gluing through given
  corridors with regions disjoint by colour, in the half-plane.
* `exists_pos_le_law_two_sided_of_colour_half`: the two-sided gluing with straight corridors, in
  the half-plane.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site
open scoped ENNReal

namespace PercLib.Models.Planar

/-! ### Measurability and independence of the two families of the half-plane -/

section Determination

variable {j : ℕ} {σ : Fin j → Bool} {z : LatticeSite 2} {r : ℕ} {s : ℝ} {M K : ℕ}

/-- **Measurability** of the event of arms of the half-plane, landing in increasing order,
separated at the inner boundary, with confined starts. -/
theorem measurableSet_setOf_halfInnerSeparated_forall_mem (σ : Fin j → Bool) (z : LatticeSite 2)
    (r : ℕ) (lo hi : LatticeSite 2) (s : ℝ) (M K : ℕ) (B : Fin j → Set (LatticeSite 2)) :
    MeasurableSet {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z r lo hi (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos lo hi (σ i) (γ i)) ∧
      ArmsInnerSeparated ω σ z r s M K γ ∧ ∀ i, a i ∈ B i} := by
  have : ∀ u v : LatticeSite 2, Countable ((zdGraph 2).Walk u v) := fun _ _ =>
    SimpleGraph.Walk.support_injective.countable
  refine measurableSet_setOfPred.2 (Measurable.exists fun a => Measurable.exists fun b =>
    Measurable.exists fun γ => ?_)
  have hsep : Measurable fun ω => ArmsInnerSeparated ω σ z r s M K γ :=
    measurable_const.and (measurable_const.and (Measurable.forall fun i =>
      measurableSet_setOfPred.1 (measurableSet_setOf_hasInnerFence _ z r M K (γ i))))
  exact (Measurable.forall fun i => measurableSet_setOfPred.1
    (measurableSet_setOf_isArm _ z r _ _ (γ i))).and (measurable_const.and (measurable_const.and
      (measurable_const.and (hsep.and measurable_const))))

/-- **Independence of the two families of the half-plane** (`law_inter_eq_mul_of_separated` for
the arms of the half-plane, landing in increasing order). For `r < R` and
`R + M + K + 1 + M' + K' + 1 < R'`, the event of arms of the half-plane from `B_r(z)` to the
boundary of `B_R(z)` separated at the outer boundary, with ends in sets `B i` and inner positions
in sets `J i`, and the event of arms of the half-plane from `B_{R'}(z)` to the boundary of any box
separated at the inner boundary, with starts in sets `B' i`, are independent: the first is
determined by the pairs inside `B_{R + M + K + 1}(z)`, the second by the pairs outside it. -/
theorem law_inter_eq_mul_of_separated_half (q : Sym2 (LatticeSite 2) → unitInterval) {R R' : ℕ}
    {s' : ℝ} {M' K' : ℕ} (hrR : r < R) (hRR' : R + M + K + 1 + M' + K' + 1 < R')
    {lo hi : LatticeSite 2} (B B' : Fin j → Set (LatticeSite 2)) (J : Fin j → Set ℤ) :
    law q ({ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
      ArmsOuterSeparated ω σ z R s M K γ ∧ (∀ i, b i ∈ B i) ∧
      ∀ i, innerPos z r (σ i) (γ i) ∈ J i} ∩
    {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z R' lo hi (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos lo hi (σ i) (γ i)) ∧
      ArmsInnerSeparated ω σ z R' s' M' K' γ ∧ ∀ i, a i ∈ B' i}) =
    law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
      ArmsOuterSeparated ω σ z R s M K γ ∧ (∀ i, b i ∈ B i) ∧
      ∀ i, innerPos z r (σ i) (γ i) ∈ J i} *
    law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z R' lo hi (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos lo hi (σ i) (γ i)) ∧
      ArmsInnerSeparated ω σ z R' s' M' K' γ ∧ ∀ i, a i ∈ B' i} := by
  set ρ : ℕ := R + M + K + 1 with hρ
  set P : Set (Sym2 (LatticeSite 2)) :=
    {e | ∀ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)} with hP
  set Q : Set (Sym2 (LatticeSite 2)) :=
    {e | ∀ v ∈ e, v ∈ (Icc (z - (ρ : LatticeSite 2)) (z + ρ))ᶜ} with hQ
  have hPQ : Disjoint P Q := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := ⟨_, Sym2.out_fst_mem e⟩
    exact he' v hv (he v hv)
  refine PercLib.Probability.prodBernoulli_inter_of_determined q hPQ
    (measurableSet_setOf_separated_half σ z r R s M K B J)
    (measurableSet_setOf_halfInnerSeparated_forall_mem σ z R' lo hi s' M' K' B') ?_ ?_
  · intro ω₁ ω₂ h
    constructor
    · rintro ⟨a, b, γ, hγ, hd, hH, ho, hsep, hB, hJ⟩
      obtain ⟨hγ', hsep'⟩ := outerSeparated_of_inter_eq hrR subset_rfl h hγ hsep
      exact ⟨a, b, γ, hγ', hd, hH, ho, hsep', hB, hJ⟩
    · rintro ⟨a, b, γ, hγ, hd, hH, ho, hsep, hB, hJ⟩
      obtain ⟨hγ', hsep'⟩ := outerSeparated_of_inter_eq hrR subset_rfl h.symm hγ hsep
      exact ⟨a, b, γ, hγ', hd, hH, ho, hsep', hB, hJ⟩
  · intro ω₁ ω₂ h
    constructor
    · rintro ⟨a, b, γ, hγ, hd, hH, ho, hsep, hB⟩
      obtain ⟨hγ', hsep'⟩ := innerSeparated_of_inter_eq_compl (ρ := ρ) (by omega)
        (fun v hv => hv) h hγ hsep
      exact ⟨a, b, γ, hγ', hd, hH, ho, hsep', hB⟩
    · rintro ⟨a, b, γ, hγ, hd, hH, ho, hsep, hB⟩
      obtain ⟨hγ', hsep'⟩ := innerSeparated_of_inter_eq_compl (ρ := ρ) (by omega)
        (fun v hv => hv) h.symm hγ hsep
      exact ⟨a, b, γ, hγ', hd, hH, ho, hsep', hB⟩

end Determination

/-! ### Straight two-sided corridors in the half-plane -/

section Windows

variable {z : LatticeSite 2} {R R' M K M' K' W S : ℕ} {col : Bool} {t : Fin 4}
  {x α β α' β' : ℤ} {dir : Fin 2} {lo hi gl gh : LatticeSite 2}

/-- **A straight two-sided corridor in the half-plane.** For a corridor as in
`exists_two_sided_side`, not on the bottom side (`t ≠ 2`), on the half-sides at least `2S` above the
line, with the windows `[α, β]` (ends at `B_R(z)`) and `[α', β']` (starts at `B_{R'}(z)`) aligned
with it, `M ≤ R`, `M' ≤ R'`: the corridor, the boxes of radius `M` about the possible ends and the
boxes of radius `M'` about the possible starts lie in the half-plane `{v | z₁ ≤ v₁}`. -/
theorem two_sided_side_facts_half (hMR : M ≤ R) (hM'R' : M' ≤ R')
    (hS : M + K + M' + K' + 2 ≤ S)
    (hside : (t = 0 ∧ dir = 1 ∧ lo = ![x, z 1 + R] ∧ hi = ![x + W, z 1 + R'] ∧
        gl = ![x - S, z 1 + R - M - 1] ∧ gh = ![x + W + S, z 1 + R' + M' + 1]) ∨
      (t = 1 ∧ dir = 0 ∧ lo = ![z 0 + R, x] ∧ hi = ![z 0 + R', x + W] ∧
        gl = ![z 0 + R - M - 1, x - S] ∧ gh = ![z 0 + R' + M' + 1, x + W + S]) ∨
      (t = 2 ∧ dir = 1 ∧ lo = ![x, z 1 - R' - cond col 0 1] ∧
        hi = ![x + W, z 1 - R - cond col 0 1] ∧
        gl = ![x - S, z 1 - R' - M' - 2] ∧ gh = ![x + W + S, z 1 - R + M + 1]) ∨
      (t = 3 ∧ dir = 0 ∧ lo = ![z 0 - R' - cond col 0 1, x] ∧
        hi = ![z 0 - R - cond col 0 1, x + W] ∧
        gl = ![z 0 - R' - M' - 2, x - S] ∧ gh = ![z 0 - R + M + 1, x + W + S]))
    (ht : t ≠ 2) (hline : t ≠ 0 → z 1 + 2 * S ≤ x)
    (hal : β ≤ x + K ∧ x + W ≤ α + K ∧ β' ≤ x + K' ∧ x + W ≤ α' + K') :
    (∀ v ∈ Icc lo hi, z 1 ≤ v 1) ∧
    (∀ b : LatticeSite 2, ((t = 0 ∧ b 1 = z 1 + R ∧ α ≤ b 0 ∧ b 0 ≤ β) ∨
        (t = 1 ∧ b 0 = z 0 + R ∧ α ≤ b 1 ∧ b 1 ≤ β) ∨
        (t = 2 ∧ b 1 = z 1 - R - cond col 0 1 ∧ α ≤ b 0 ∧ b 0 ≤ β) ∨
        (t = 3 ∧ b 0 = z 0 - R - cond col 0 1 ∧ α ≤ b 1 ∧ b 1 ≤ β)) →
      ∀ v ∈ Icc (b - (M : LatticeSite 2)) (b + M), z 1 ≤ v 1) ∧
    ∀ a : LatticeSite 2, ((t = 0 ∧ a 1 = z 1 + R' ∧ α' ≤ a 0 ∧ a 0 ≤ β') ∨
        (t = 1 ∧ a 0 = z 0 + R' ∧ α' ≤ a 1 ∧ a 1 ≤ β') ∨
        (t = 2 ∧ a 1 = z 1 - R' - cond col 0 1 ∧ α' ≤ a 0 ∧ a 0 ≤ β') ∨
        (t = 3 ∧ a 0 = z 0 - R' - cond col 0 1 ∧ α' ≤ a 1 ∧ a 1 ≤ β')) →
      ∀ v ∈ Icc (a - (M' : LatticeSite 2)) (a + M'), z 1 ≤ v 1 := by
  obtain ⟨-, hal₂, -, hal₄⟩ := hal
  rcases hside with ⟨rfl, -, rfl, rfl, -, -⟩ | ⟨rfl, -, rfl, rfl, -, -⟩ |
    ⟨rfl, -, rfl, rfl, -, -⟩ | ⟨rfl, -, rfl, rfl, -, -⟩
  · -- the top side
    refine ⟨fun v hv => ?_, fun b hb v hv => ?_, fun a ha v hv => ?_⟩
    · rw [mem_Icc_two_iff] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      omega
    · rcases hb with ⟨hbt, e₁, -, -⟩ | ⟨hbt, -, -, -⟩ | ⟨hbt, -, -, -⟩ | ⟨hbt, -, -, -⟩ <;>
        (try exact absurd hbt (by decide))
      rw [mem_Icc_two_iff] at hv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv
      omega
    · rcases ha with ⟨hat, e₁, -, -⟩ | ⟨hat, -, -, -⟩ | ⟨hat, -, -, -⟩ | ⟨hat, -, -, -⟩ <;>
        (try exact absurd hat (by decide))
      rw [mem_Icc_two_iff] at hv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv
      omega
  · -- the right half-side
    have hx := hline (by decide)
    refine ⟨fun v hv => ?_, fun b hb v hv => ?_, fun a ha v hv => ?_⟩
    · rw [mem_Icc_two_iff] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      omega
    · rcases hb with ⟨hbt, -, -, -⟩ | ⟨hbt, -, e₂, -⟩ | ⟨hbt, -, -, -⟩ | ⟨hbt, -, -, -⟩ <;>
        (try exact absurd hbt (by decide))
      rw [mem_Icc_two_iff] at hv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv
      omega
    · rcases ha with ⟨hat, -, -, -⟩ | ⟨hat, -, e₂, -⟩ | ⟨hat, -, -, -⟩ | ⟨hat, -, -, -⟩ <;>
        (try exact absurd hat (by decide))
      rw [mem_Icc_two_iff] at hv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv
      omega
  · -- the bottom side is excluded
    exact absurd rfl ht
  · -- the left half-side
    have hx := hline (by decide)
    refine ⟨fun v hv => ?_, fun b hb v hv => ?_, fun a ha v hv => ?_⟩
    · rw [mem_Icc_two_iff] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
      omega
    · rcases hb with ⟨hbt, -, -, -⟩ | ⟨hbt, -, -, -⟩ | ⟨hbt, -, -, -⟩ | ⟨hbt, -, e₂, -⟩ <;>
        (try exact absurd hbt (by decide))
      rw [mem_Icc_two_iff] at hv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv
      omega
    · rcases ha with ⟨hat, -, -, -⟩ | ⟨hat, -, -, -⟩ | ⟨hat, -, -, -⟩ | ⟨hat, -, e₂, -⟩ <;>
        (try exact absurd hat (by decide))
      rw [mem_Icc_two_iff] at hv
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply] at hv
      omega

end Windows

/-! ### The two-sided gluing through given corridors, regions disjoint by colour -/

section Corridors

variable {j : ℕ} {σ : Fin j → Bool} {z : LatticeSite 2} {r R : ℕ} {s : ℝ} {M K : ℕ}

/-- **The two-sided gluing through given corridors, regions disjoint by colour, in the
half-plane** (`law_mul_mul_prod_le_law_of_two_sided_of_colour` for the arms of the half-plane
`{v | z₁ ≤ v₁}`, landing in increasing order, without two consecutive arms of one colour). The
hypotheses are those of the plane, with the regions `Q i` of the corridors, the boxes of radius `M`
about the possible ends and the boxes of radius `M'` about the possible starts in the half-plane
(`hQH`, `hBH`, `hB'H`): the joining walks lie there, so the glued arms stay in the half-plane and
the two barriers of the half-plane apply. -/
theorem law_mul_mul_prod_le_law_of_two_sided_of_colour_half
    (q : Sym2 (LatticeSite 2) → unitInterval)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {R' R₃ M' K' : ℕ} {s' : ℝ}
    (hKM : K ≤ M) (hM : 1 ≤ M) (hK'M' : K' ≤ M') (hM' : 1 ≤ M')
    (hrM : r + M + 1 < R) (hRR' : R + M + K + 1 + M' + K' + 1 < R') (hR'R₃ : R' + M' + 1 < R₃)
    (hs : 2 * (M : ℝ) + 1 ≤ s) (hs' : 2 * (M' : ℝ) + 2 ≤ s')
    (B B' : Fin j → Set (LatticeSite 2)) (J : Fin j → Set ℤ)
    (C : Fin j → Set (Config (LatticeSite 2))) (T : Fin j → Set (Sym2 (LatticeSite 2)))
    (Q G : Fin j → Set (LatticeSite 2))
    (hCm : ∀ i, MeasurableSet (C i))
    (hCT : ∀ i (ω ω' : Config (LatticeSite 2)), ω ∩ T i = ω' ∩ T i → (ω ∈ C i ↔ ω' ∈ C i))
    (hCmono : ∀ i (ω ω' : Config (LatticeSite 2)), cond (σ i) ω ω' ⊆ cond (σ i) ω' ω →
      ω ∈ C i → ω' ∈ C i)
    (hT : ∀ i, ∀ e ∈ T i, ∀ v ∈ e, v ∉ Icc (z - (R : LatticeSite 2) + 1) (z + R - 1))
    (hT' : ∀ i, ∀ e ∈ T i, ∃ v ∈ e, v ∈ Icc (z - (R' : LatticeSite 2)) (z + R'))
    (hBG : ∀ i, ∀ b ∈ B i,
      Icc (b - (M : LatticeSite 2)) (b + ((M + 1 : ℕ) : LatticeSite 2)) ⊆ G i)
    (hB'G : ∀ i, ∀ a ∈ B' i,
      Icc (a - (M' : LatticeSite 2)) (a + ((M' + 1 : ℕ) : LatticeSite 2)) ⊆ G i)
    (hQG : ∀ i, Q i ⊆ G i) (hG : ∀ i k, i ≠ k → σ i = σ k → Disjoint (G i) (G k))
    (hTT : ∀ i k, i ≠ k → Disjoint (T i) (T k))
    (hTBx : ∀ i k, σ i ≠ σ k → ∀ b ∈ B i, ∀ e ∈ T k,
      ¬∀ v ∈ e, v ∈ Icc (b - (M : LatticeSite 2)) (b + ((M + 1 : ℕ) : LatticeSite 2)))
    (hTB'x : ∀ i k, σ i ≠ σ k → ∀ a ∈ B' i, ∀ e ∈ T k,
      ¬∀ v ∈ e, v ∈ Icc (a - (M' : LatticeSite 2)) (a + ((M' + 1 : ℕ) : LatticeSite 2)))
    (hQloc : ∀ i, ∀ b ∈ B i, ∀ v ∈ Q i, v ∈ Icc (z - (R : LatticeSite 2) - 1) (z + R) →
      v ∈ Icc (b - (M : LatticeSite 2)) (b + M))
    (hQin : ∀ i, Q i ⊆ cond (σ i) (Icc (z - (R' : LatticeSite 2)) (z + R'))
      (Icc (z - (R' : LatticeSite 2) - 1) (z + R')))
    (hB'loc : ∀ i, ∀ a ∈ B' i, ∀ v ∈ Icc (a - (M' : LatticeSite 2)) (a + M'),
      v ∉ Icc (z - (R : LatticeSite 2) - 1) (z + R))
    (hQH : ∀ i, ∀ v ∈ Q i, z 1 ≤ v 1)
    (hBH : ∀ i, ∀ b ∈ B i, ∀ v ∈ Icc (b - (M : LatticeSite 2)) (b + M), z 1 ≤ v 1)
    (hB'H : ∀ i, ∀ a ∈ B' i, ∀ v ∈ Icc (a - (M' : LatticeSite 2)) (a + M'), z 1 ≤ v 1)
    (hhook : ∀ i, ∀ ω ∈ C i, ∀ (a b : LatticeSite 2) (γ : (zdGraph 2).Walk a b),
      IsArm ω (σ i) z r (z - R) (z + R) γ → b ∈ B i → HasOuterFence ω (σ i) z R M K γ →
      ∀ (a' b' : LatticeSite 2) (δ : (zdGraph 2).Walk a' b'),
      IsArm ω (σ i) z R' (z - R₃) (z + R₃) δ → a' ∈ B' i → HasInnerFence ω (σ i) z R' M' K' δ →
      ∃ (x w x' : LatticeSite 2) (P₁ : (zdGraph 2).Walk x w) (P₂ : (zdGraph 2).Walk w x'),
        x ∈ γ.support ∧ x ∈ Icc (b - (M : LatticeSite 2)) (b + M) ∧ x' ∈ δ.support ∧
        (∀ e ∈ P₁.edges, e ∈ cond (σ i) ω (dualConfig ω)) ∧
        (∀ e ∈ P₂.edges, e ∈ cond (σ i) ω (dualConfig ω)) ∧
        (∀ v ∈ P₁.support, v ∈ Icc (b - (M : LatticeSite 2)) (b + M) ∨ v ∈ Q i) ∧
        ∀ v ∈ P₂.support, v ∈ Icc (a' - (M' : LatticeSite 2)) (a' + M')) :
    law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
      ArmsOuterSeparated ω σ z R s M K γ ∧ (∀ i, b i ∈ B i) ∧
      ∀ i, innerPos z r (σ i) (γ i) ∈ J i} *
    law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z R' (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
      ArmsInnerSeparated ω σ z R' s' M' K' γ ∧ ∀ i, a i ∈ B' i} *
    ∏ i, law q (C i) ≤ law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
  classical
  have hrR : r < R := by omega
  set D : Set (Sym2 (LatticeSite 2)) := {e | ∃ i, σ i = false ∧ e ∈ T i} with hD
  set Tall : Set (Sym2 (LatticeSite 2)) := {e | ∃ i, e ∈ T i} with hTall
  -- a pair is read by at most one corridor
  have hreg : ∀ i k e, e ∈ T k → e ∈ T i → k = i := by
    intro i k e hk hi
    by_contra hki
    exact disjoint_left.1 (hTT k i hki) hk hi
  -- each corridor event is upper for the mixed order of `D`
  have hmix : ∀ i, ∀ ω ω' : Config (LatticeSite 2), ω \ D ⊆ ω' \ D → ω' ∩ D ⊆ ω ∩ D →
      ω ∈ C i → ω' ∈ C i := by
    intro i
    cases hc : σ i
    · refine mixed_of_determined_of_decreasing (hCT i) (fun ω ω' h => ?_)
        (fun e he => ⟨i, hc, he⟩)
      have := hCmono i ω ω'
      rw [hc] at this
      exact this h
    · refine mixed_of_determined_of_increasing (hCT i) (fun ω ω' h => ?_) ?_
      · have := hCmono i ω ω'
        rw [hc] at this
        exact this h
      · rw [disjoint_left]
        rintro e he ⟨k, hk, hek⟩
        have hki := hreg i k e hek he
        rw [hki, hc] at hk
        simp at hk
  have hCI : ∀ ω ω' : Config (LatticeSite 2), ω \ D ⊆ ω' \ D → ω' ∩ D ⊆ ω ∩ D →
      ω ∈ ⋂ i, C i → ω' ∈ ⋂ i, C i := fun ω ω' h₁ h₂ hω =>
    mem_iInter.2 fun i => hmix i ω ω' h₁ h₂ (mem_iInter.1 hω i)
  have hCIT : ∀ ω ω' : Config (LatticeSite 2), ω ∩ Tall = ω' ∩ Tall →
      (ω ∈ ⋂ i, C i ↔ ω' ∈ ⋂ i, C i) := by
    intro ω ω' h
    simp only [mem_iInter]
    refine forall_congr' fun i => hCT i ω ω' ?_
    ext e
    have := Set.ext_iff.1 h e
    simp only [mem_inter_iff, hTall, mem_ofPred_eq] at this ⊢
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨(this.1 ⟨h₁, i, h₂⟩).1, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨(this.2 ⟨h₁, i, h₂⟩).1, h₂⟩
  have hCIm : MeasurableSet (⋂ i, C i) := MeasurableSet.iInter hCm
  have hprod : ∏ i, law q (C i) ≤ law q (⋂ i, C i) := by
    have := PercLib.Probability.prodBernoulli_prod_le_biInter_of_mixed q D Finset.univ
      (fun i _ => hmix i) (fun i _ => hCm i)
    simp only [Finset.mem_univ, iInter_true] at this
    exact this
  -- the two families are independent
  have hind := law_inter_eq_mul_of_separated_half (σ := σ) (z := z) (r := r) (s := s) (M := M)
    (K := K) (R := R) (R' := R') (s' := s') (M' := M') (K' := K') (lo := z - R₃) (hi := z + R₃)
    q hrR hRR' B B' J
  -- conditioning on both families
  have hTB : ∀ i, ∀ b ∈ B i, ∀ e ∈ Tall, (∀ v ∈ e, v ∈ Icc (b - (M : LatticeSite 2))
      (b + ((M + 1 : ℕ) : LatticeSite 2))) → (e ∈ D ↔ σ i = false) := by
    rintro i b hb e ⟨k, hk⟩ hbox
    have hσk : σ k = σ i := by
      by_contra h
      exact hTBx i k (Ne.symm h) b hb e hk hbox
    constructor
    · rintro ⟨l, hl, hel⟩
      rw [← hσk, ← hreg k l e hel hk]
      exact hl
    · intro hσi
      exact ⟨k, hσk.trans hσi, hk⟩
  have hTB' : ∀ i, ∀ a ∈ B' i, ∀ e ∈ Tall, (∀ v ∈ e, v ∈ Icc (a - (M' : LatticeSite 2))
      (a + ((M' + 1 : ℕ) : LatticeSite 2))) → (e ∈ D ↔ σ i = false) := by
    rintro i a ha e ⟨k, hk⟩ hbox
    have hσk : σ k = σ i := by
      by_contra h
      exact hTB'x i k (Ne.symm h) a ha e hk hbox
    constructor
    · rintro ⟨l, hl, hel⟩
      rw [← hσk, ← hreg k l e hel hk]
      exact hl
    · intro hσi
      exact ⟨k, hσk.trans hσi, hk⟩
  have hTi : ∀ e ∈ Tall, ∀ v ∈ e, v ∉ Icc (z - (R : LatticeSite 2) + 1) (z + R - 1) := by
    rintro e ⟨k, hk⟩
    exact hT k e hk
  have hTo : ∀ e ∈ Tall, ∃ v ∈ e, v ∈ Icc (z - (R' : LatticeSite 2)) (z + R') := by
    rintro e ⟨k, hk⟩
    exact hT' k e hk
  have hcond := PercLib.Probability.prodBernoulli_mul_le_inter_of_mixed_of_determined q
    (T := Tall) (D := D) (fun ω ω' h₀ h₁ h₂ hω => by
      obtain ⟨⟨a, b, γ, hγ, hd, hH, ho, hsep, hB, hJ⟩,
        ⟨a', b', δ, hδ, hd', hH', ho', hsep', hB'⟩⟩ := hω
      obtain ⟨hγ', hsep₁⟩ := separated_of_mixed_of_forall_mem hKM hTi hTB h₀ h₁ h₂ hγ hsep hB
      obtain ⟨hδ', hsep₂⟩ :=
        innerSeparated_of_mixed_of_forall_mem hK'M' hM' hTo hTB' h₀ h₁ h₂ hδ hsep' hB'
      exact ⟨⟨a, b, γ, hγ', hd, hH, ho, hsep₁, hB, hJ⟩,
        ⟨a', b', δ, hδ', hd', hH', ho', hsep₂, hB'⟩⟩)
    hCI hCIT ((measurableSet_setOf_separated_half σ z r R s M K B J).inter
      (measurableSet_setOf_halfInnerSeparated_forall_mem σ z R' (z - R₃) (z + R₃) s' M' K' B'))
    hCIm
  refine (mul_le_mul' le_rfl hprod).trans ((hind ▸ hcond).trans (measure_mono ?_))
  -- the gluing
  rintro ω ⟨⟨⟨a, b, γ, hγ, hd, hH, ho, hsep, hB, hJ⟩,
    ⟨a', b', δ, hδ, hd', hH', ho', hsep', hB'⟩⟩, hωC⟩
  rw [mem_iInter] at hωC
  choose x w x' P₁ P₂ hx hxM hx' hP₁e hP₂e hP₁s hP₂s using fun i =>
    hhook i ω (hωC i) _ _ (γ i) (hγ i) (hB i) (hsep.2.2 i) _ _ (δ i) (hδ i) (hB' i) (hsep'.2.2 i)
  choose D₁ D₂ hD₁₂ using fun i => (⟨_, _, SimpleGraph.Walk.take_spec _ (hx' i)⟩ :
    ∃ (D₁ : (zdGraph 2).Walk (a' i) (x' i)) (D₂ : (zdGraph 2).Walk (x' i) (b' i)),
      D₁.append D₂ = δ i)
  have hcrδ := fun i => isArm_iff_cond.1 (hδ i)
  have hD₂ : ∀ i, ∀ v ∈ (D₂ i).support, v ∈ (δ i).support := fun i v hv => by
    rw [← hD₁₂ i, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr hv
  -- the start box of the second family contains the boxes about the ends of the first
  have hbS : ∀ i, ∀ v ∈ Icc (b i - (M : LatticeSite 2)) (b i + M),
      v ∈ cond (σ i) (Icc (z - (R' : LatticeSite 2)) (z + R'))
        (Icc (z - (R' : LatticeSite 2) - 1) (z + R')) := by
    intro i v hv
    have hb := (hγ i).end_mem_Icc (Icc_subset_Icc_add_one_sub_one hrR)
    rw [mem_Icc_two_iff] at hb hv
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hb hv
    cases σ i <;> simp only [Bool.cond_true, Bool.cond_false] <;> rw [mem_Icc_two_iff] <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] <;> omega
  have hS₁ : ∀ i, ∀ v ∈ Icc (z - (R : LatticeSite 2) - 1) (z + R),
      v ∈ cond (σ i) (Icc (z - (R' : LatticeSite 2)) (z + R'))
        (Icc (z - (R' : LatticeSite 2) - 1) (z + R')) := by
    intro i v hv
    rw [mem_Icc_two_iff] at hv
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hv
    cases σ i <;> simp only [Bool.cond_true, Bool.cond_false] <;> rw [mem_Icc_two_iff] <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] <;> omega
  have hbox' : ∀ i, a' i ∈ Icc (a' i - (M' : LatticeSite 2)) (a' i + M') := fun i => by
    rw [mem_Icc_two_iff]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply]
    omega
  -- the joined walks lie in the regions
  have hP₁G : ∀ i, ∀ v ∈ (P₁ i).support, v ∈ G i := fun i v hv =>
    (hP₁s i v hv).elim (fun h => hBG i (b i) (hB i) (Icc_sub_add_subset_Icc_sub_add_succ _ _ h))
      (fun h => hQG i h)
  have hP₂G : ∀ i, ∀ v ∈ (P₂ i).support, v ∈ G i := fun i v hv =>
    hB'G i (a' i) (hB' i) (Icc_sub_add_subset_Icc_sub_add_succ _ _ (hP₂s i v hv))
  have ha'G : ∀ i, a' i ∈ G i := fun i =>
    hB'G i (a' i) (hB' i) (Icc_sub_add_subset_Icc_sub_add_succ _ _ (hbox' i))
  -- integer separation of the two families
  have hsepZ : ∀ i k, i ≠ k → 2 * (M : ℤ) < |landingPos (z - R) (z + R) (σ i) (γ i) -
      landingPos (z - R) (z + R) (σ k) (γ k)| := by
    intro i k hik
    have h₁ := hsep.1 i k hik
    have h₂ : (2 * M + 1 : ℝ) ≤ ((|landingPos (z - R) (z + R) (σ i) (γ i) -
        landingPos (z - R) (z + R) (σ k) (γ k)| : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      linarith
    have h₃ : (2 * M + 1 : ℤ) ≤ |landingPos (z - R) (z + R) (σ i) (γ i) -
        landingPos (z - R) (z + R) (σ k) (γ k)| := by exact_mod_cast h₂
    omega
  have hcorZ : ∀ i (m : ℕ), 2 * (M : ℤ) <
      |landingPos (z - R) (z + R) (σ i) (γ i) - 4 * m * R| := by
    intro i m
    have h₁ := hsep.2.1 i m
    have h₂ : (2 * M + 1 : ℝ) ≤
        ((|landingPos (z - R) (z + R) (σ i) (γ i) - 4 * m * R| : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      push_cast at h₁
      linarith
    have h₃ : (2 * M + 1 : ℤ) ≤ |landingPos (z - R) (z + R) (σ i) (γ i) - 4 * m * R| := by
      exact_mod_cast h₂
    omega
  have hsepZ' : ∀ i k, i ≠ k → 2 * (M' : ℤ) <
      |innerPos z R' (σ i) (δ i) - innerPos z R' (σ k) (δ k)| := by
    intro i k hik
    have h₁ := hsep'.1 i k hik
    have h₂ : (2 * M' + 2 : ℝ) ≤
        ((|innerPos z R' (σ i) (δ i) - innerPos z R' (σ k) (δ k)| : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      linarith
    have h₃ : (2 * M' + 2 : ℤ) ≤ |innerPos z R' (σ i) (δ i) - innerPos z R' (σ k) (δ k)| := by
      exact_mod_cast h₂
    omega
  have hcorZ' : ∀ i (m : ℕ), 2 * (M' : ℤ) + 1 <
      |innerPos z R' (σ i) (δ i) - m * (4 * R' + 2)| := by
    intro i m
    have h₁ := hsep'.2.1 i m
    have h₂ : (2 * M' + 2 : ℝ) ≤
        ((|innerPos z R' (σ i) (δ i) - m * (4 * R' + 2)| : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      push_cast at h₁
      linarith
    have h₃ : (2 * M' + 2 : ℤ) ≤ |innerPos z R' (σ i) (δ i) - m * (4 * R' + 2)| := by
      exact_mod_cast h₂
    omega
  -- the joined walk of an arm of the first family misses the other arms of the second family
  have hFδ : ∀ i k, i ≠ k → σ i = σ k → ∀ v, (v ∈ (P₁ i).support ∨ v ∈ (P₂ i).support) →
      v ∉ (δ k).support := by
    intro i k hik hσik v hv hvk
    rcases hv with hv | hv
    · have hvS : v ∈ cond (σ k) (Icc (z - (R' : LatticeSite 2)) (z + R'))
          (Icc (z - (R' : LatticeSite 2) - 1) (z + R')) := by
        rw [← hσik]
        rcases hP₁s i v hv with h | h
        · exact hbS i v h
        · exact hQin i h
      have hva : v = a' k := by
        rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at hvk
        rcases hvk with h | h
        · exact h
        · exact absurd hvS ((hcrδ k).1.notMem_of_mem_tail v h)
      exact hik (eq_of_mem_of_mem_of_disjoint_of_eq hG hσik (hP₁G i v hv) (hva ▸ ha'G k))
    · refine notMem_support_of_subset_Icc_start_half hσ hR'R₃ hδ hd' hH' ho' hsepZ' hcorZ' hik
        hσik (P₂ i).reverse (hx' i) (fun e he => ?_) (fun y hy => ?_) (fun y hy => ?_) v ?_ hvk
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        exact hP₂e i e he
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
        exact hB'H i (a' i) (hB' i) y (hP₂s i y hy)
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
        exact hP₂s i y hy
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hv
  -- arms of the second family of one colour are disjoint, also at their starts
  have hδδ : ∀ i k, i ≠ k → σ i = σ k → ∀ v ∈ (δ i).support, v ∉ (δ k).support := by
    intro i k hik hσik v hvi hvk
    cases hc : σ i
    · exact hd'.2 i k hik hc (hσik ▸ hc) v hvi hvk
    · have hck : σ k = true := hσik ▸ hc
      have hvi' := hvi
      have hvk' := hvk
      rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at hvi' hvk'
      rcases hvi' with rfl | hti
      · rcases hvk' with hvk' | htk
        · exact hik (eq_of_mem_of_mem_of_disjoint_of_eq hG hσik (ha'G i) (hvk' ▸ ha'G k))
        · exact hd'.1 k i hik.symm hck hc _ htk hvi
      · exact hd'.1 i k hik hc hck v hti hvk
  -- the gluing
  obtain ⟨b'', γ', hγ', hd'', hH'', ho'', hin, -⟩ := exists_isArm_of_glue_half (R' := R₃) hσ hrM
    (by omega) hγ hd hH ho hsepZ hcorZ (fun i => (P₁ i).append ((P₂ i).append (D₂ i))) hx hxM
    (fun i e he => by
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, List.mem_append,
        List.mem_append] at he
      rcases he with he | he | he
      · exact hP₁e i e he
      · exact hP₂e i e he
      · refine (hcrδ i).2 e ?_
        rw [← hD₁₂ i, SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ he)
    (fun i v hv => by
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hv
      rcases hv with hv | hv | hv
      · rcases hP₁s i v hv with h | h
        · exact hBH i (b i) (hB i) v h
        · exact hQH i v h
      · exact hB'H i (a' i) (hB' i) v (hP₂s i v hv)
      · exact hH' i v (hD₂ i v hv))
    (fun i v hv hvR => by
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hv
      rcases hv with hv | hv | hv
      · rcases hP₁s i v hv with h | h
        · exact h
        · exact hQloc i (b i) (hB i) v h hvR
      · exact absurd hvR (hB'loc i (a' i) (hB' i) v (hP₂s i v hv))
      · have hvδ := hD₂ i v hv
        rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at hvδ
        rcases hvδ with rfl | h
        · exact absurd hvR (hB'loc i (a' i) (hB' i) _ (hbox' i))
        · exact absurd (hS₁ i v hvR) ((hcrδ i).1.notMem_of_mem_tail v h))
    (fun i => (hcrδ i).1.end_notMem)
    (fun i k hik hσik v hvi hvk => by
      rw [SimpleGraph.Walk.mem_support_append_iff,
        SimpleGraph.Walk.mem_support_append_iff] at hvi hvk
      rcases hvi with hvi | hvi | hvi <;> rcases hvk with hvk | hvk | hvk
      · exact hik (eq_of_mem_of_mem_of_disjoint_of_eq hG hσik (hP₁G i v hvi) (hP₁G k v hvk))
      · exact hik (eq_of_mem_of_mem_of_disjoint_of_eq hG hσik (hP₁G i v hvi) (hP₂G k v hvk))
      · exact hFδ i k hik hσik v (Or.inl hvi) (hD₂ k v hvk)
      · exact hik (eq_of_mem_of_mem_of_disjoint_of_eq hG hσik (hP₂G i v hvi) (hP₁G k v hvk))
      · exact hik (eq_of_mem_of_mem_of_disjoint_of_eq hG hσik (hP₂G i v hvi) (hP₂G k v hvk))
      · exact hFδ i k hik hσik v (Or.inr hvi) (hD₂ k v hvk)
      · exact hFδ k i hik.symm hσik.symm v (Or.inl hvk) (hD₂ i v hvi)
      · exact hFδ k i hik.symm hσik.symm v (Or.inr hvk) (hD₂ i v hvi)
      · exact hδδ i k hik hσik v (hD₂ i v hvi) (hD₂ k v hvk))
  exact ⟨a, b'', γ', hγ', hd'', hH'', fun i => ⟨hin i ▸ hJ i, mem_univ _⟩, ho''⟩

end Corridors

/-! ### The two-sided gluing with straight corridors in the half-plane -/

section Main

variable {j : ℕ}

/-- **The two-sided gluing with regions disjoint by colour, in the half-plane**
(`exists_pos_le_law_two_sided_of_colour` for the arms of the half-plane `{v | z₁ ≤ v₁}`, landing in
increasing order, without two consecutive arms of one colour; Nolin's Proposition 17 in the
half-plane). The parameters and the numerical hypotheses are those of the plane; in addition no
corridor stands on the bottom side (`t i ≠ 2`) and the corridors on the half-sides are at least `2S`
above the line, so that the corridors and the boxes about the windows lie in the half-plane.
Constant `c A ^ j`. -/
theorem exists_pos_le_law_two_sided_of_colour_half (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) (A : ℕ) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ (q : Sym2 (LatticeSite 2) → unitInterval) (L : ℕ∞),
      CrossingBounds q L c → ∀ (z : LatticeSite 2) (r R R' R₃ W M K M' K' S : ℕ) (s s' : ℝ)
      (J : Fin j → Set ℤ) (t : Fin j → Fin 4) (x α β α' β' : Fin j → ℤ),
      1 ≤ W → W ≤ K → K ≤ M → W ≤ K' → K' ≤ M' → M + K + M' + K' + 2 ≤ S →
      2 * (M : ℝ) + 1 ≤ s → 2 * (M' : ℝ) + 2 ≤ s' →
      r + M + 1 < R → R + M + K + 1 + M' + K' + 1 < R' → R' + M' + 1 < R₃ →
      R' ≤ R + A * W → (W : ℕ∞) ≤ L →
      (∀ i, β i ≤ x i + K ∧ x i + W ≤ α i + K ∧ β' i ≤ x i + K' ∧ x i + W ≤ α' i + K') →
      (∀ i, (if t i = 0 ∨ t i = 2 then z 0 else z 1) - R + 2 * S ≤ x i ∧
        x i + W + 2 * S ≤ (if t i = 0 ∨ t i = 2 then z 0 else z 1) + R) →
      (∀ i k, i ≠ k → σ i = σ k → t i = t k → x i + W + 2 * S < x k ∨ x k + W + 2 * S < x i) →
      (∀ i k, i ≠ k → t i = t k → x i + W + (M + K + M' + K' + 2) < x k ∨
        x k + W + (M + K + M' + K' + 2) < x i) →
      (∀ i, t i ≠ 2) → (∀ i, t i ≠ 0 → z 1 + 2 * S ≤ x i) →
      c₀ * law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
        (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
        ArmsOuterSeparated ω σ z R s M K γ ∧ (∀ i, b i ∈ {b : LatticeSite 2 |
          (t i = 0 ∧ b 1 = z 1 + R ∧ α i ≤ b 0 ∧ b 0 ≤ β i) ∨
          (t i = 1 ∧ b 0 = z 0 + R ∧ α i ≤ b 1 ∧ b 1 ≤ β i) ∨
          (t i = 2 ∧ b 1 = z 1 - R - cond (σ i) 0 1 ∧ α i ≤ b 0 ∧ b 0 ≤ β i) ∨
          (t i = 3 ∧ b 0 = z 0 - R - cond (σ i) 0 1 ∧ α i ≤ b 1 ∧ b 1 ≤ β i)}) ∧
        ∀ i, innerPos z r (σ i) (γ i) ∈ J i} *
      law q {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
        (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
        (∀ i, IsArm ω (σ i) z R' (z - R₃) (z + R₃) (γ i)) ∧ ArmsDisjoint σ γ ∧
        (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
        (StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i)) ∧
        ArmsInnerSeparated ω σ z R' s' M' K' γ ∧ ∀ i, a i ∈ {a : LatticeSite 2 |
          (t i = 0 ∧ a 1 = z 1 + R' ∧ α' i ≤ a 0 ∧ a 0 ≤ β' i) ∨
          (t i = 1 ∧ a 0 = z 0 + R' ∧ α' i ≤ a 1 ∧ a 1 ≤ β' i) ∨
          (t i = 2 ∧ a 1 = z 1 - R' - cond (σ i) 0 1 ∧ α' i ≤ a 0 ∧ a 0 ≤ β' i) ∨
          (t i = 3 ∧ a 0 = z 0 - R' - cond (σ i) 0 1 ∧ α' i ≤ a 1 ∧ a 1 ≤ β' i)}} ≤
      law q (halfArmEventIn σ z r R₃ J fun _ => univ) := by
  classical
  by_cases hc : 0 < c A
  swap
  · exact ⟨1, one_pos, fun q L hCB => absurd (hCB.pos _) hc⟩
  refine ⟨c A ^ j, ENNReal.pow_pos hc _, ?_⟩
  intro q L hCB z r R R' R₃ W M K M' K' S s s' J t x α β α' β' hW hWK hKM hWK' hK'M' hS hs hs'
    hrM hRR' hR'R₃ hA hWL hal hcor hgap hgap' hbot hline
  have hM : 1 ≤ M := by omega
  have hM' : 1 ≤ M' := by omega
  have hc0 : ∀ i, t i = 0 ∨ t i = 2 → z 0 - R + 2 * S ≤ x i ∧ x i + W + 2 * S ≤ z 0 + R :=
    fun i h => by
      have := hcor i
      rwa [ite_eq_left h] at this
  have hc1 : ∀ i, t i = 1 ∨ t i = 3 → z 1 - R + 2 * S ≤ x i ∧ x i + W + 2 * S ≤ z 1 + R :=
    fun i h => by
      have hn : ¬(t i = 0 ∨ t i = 2) := by omega
      have := hcor i
      rwa [ite_eq_right hn] at this
  choose dir lo hi gl gh hside using fun i =>
    exists_two_sided_side (t i) (σ i) z R R' M M' W S (x i)
  have hfacts := fun i => two_sided_side_facts (α := α i) (β := β i) (α' := α' i) (β' := β' i)
    hW hWK hKM hWK' hK'M' hS hRR' (hside i) (hc0 i) (hc1 i) (hal i)
  have hhalf := fun i => two_sided_side_facts_half (α := α i) (β := β i) (α' := α' i)
    (β' := β' i) (by omega) (by omega) hS (hside i) (hbot i) (hline i) (hal i)
  have hmain := law_mul_mul_prod_le_law_of_two_sided_of_colour_half (σ := σ) (z := z) (r := r)
    (R := R) (s := s) (M := M) (K := K) (R' := R') (R₃ := R₃) (M' := M') (K' := K') (s' := s') q
    hσ hKM hM hK'M' hM'
    hrM hRR' hR'R₃ hs hs'
    (fun i => {b : LatticeSite 2 |
      (t i = 0 ∧ b 1 = z 1 + R ∧ α i ≤ b 0 ∧ b 0 ≤ β i) ∨
      (t i = 1 ∧ b 0 = z 0 + R ∧ α i ≤ b 1 ∧ b 1 ≤ β i) ∨
      (t i = 2 ∧ b 1 = z 1 - R - cond (σ i) 0 1 ∧ α i ≤ b 0 ∧ b 0 ≤ β i) ∨
      (t i = 3 ∧ b 0 = z 0 - R - cond (σ i) 0 1 ∧ α i ≤ b 1 ∧ b 1 ≤ β i)})
    (fun i => {a : LatticeSite 2 |
      (t i = 0 ∧ a 1 = z 1 + R' ∧ α' i ≤ a 0 ∧ a 0 ≤ β' i) ∨
      (t i = 1 ∧ a 0 = z 0 + R' ∧ α' i ≤ a 1 ∧ a 1 ≤ β' i) ∨
      (t i = 2 ∧ a 1 = z 1 - R' - cond (σ i) 0 1 ∧ α' i ≤ a 0 ∧ a 0 ≤ β' i) ∨
      (t i = 3 ∧ a 0 = z 0 - R' - cond (σ i) 0 1 ∧ α' i ≤ a 1 ∧ a 1 ≤ β' i)}) J
    (fun i => (fun ω : Config (LatticeSite 2) => cond (σ i) ω (dualConfig ω)) ⁻¹'
      crossing (dir i) (lo i) (hi i))
    (fun i => {e : Sym2 (LatticeSite 2) | (∀ v ∈ e, v ∈ Icc (lo i) (hi i + cond (σ i) 0 1)) ∧
      (∃ v ∈ e, v ∈ Icc (lo i) (hi i)) ∧
      ∃ v ∈ e, v ∈ Icc (lo i + cond (σ i) 0 1) (hi i + cond (σ i) 0 1)})
    (fun i => Icc (lo i) (hi i)) (fun i => Icc (gl i) (gh i))
    (fun i => measurableSet_preimage_cond_crossing (σ i) (dir i) (lo i) (hi i))
    (fun i ω ω' h => cond_mem_crossing_iff_of_agree (σ i) (dir i) (lo i) (hi i)
      fun e h₁ h₂ h₃ => by
        have := Set.ext_iff.1 h e
        exact ⟨fun he => (this.1 ⟨he, h₁, h₂, h₃⟩).1, fun he => (this.2 ⟨he, h₁, h₂, h₃⟩).1⟩)
    (fun i ω ω' h hω => cond_mem_crossing_of_cond_subset h hω)
    (fun i e he v hv => (hfacts i).1 v (he.1 v hv))
    (fun i e he => (hfacts i).2.1.elim
      (fun h => by
        obtain ⟨v, hv, hv'⟩ := he.2.1
        exact ⟨v, hv, h v hv'⟩)
      (fun h => by
        obtain ⟨v, hv, hv'⟩ := he.2.2
        exact ⟨v, hv, h v hv'⟩))
    (fun i b hb => ((hfacts i).2.2.2.2.2.1 b hb).1)
    (fun i a ha => ((hfacts i).2.2.2.2.2.2 a ha).1)
    (fun i v hv => (hfacts i).2.2.2.1 v hv)
    (fun i k hik hσik => disjoint_two_sided_regions (by omega) (by omega) (hside i) (hside k)
      (hc0 i) (hc1 i) (hc0 k) (hc1 k) (hgap i k hik hσik))
    (fun i k hik => disjoint_left.2 fun e he he' => by
      obtain ⟨v, hv⟩ : ∃ v, v ∈ e := ⟨_, Sym2.out_fst_mem e⟩
      exact disjoint_left.1 (disjoint_two_sided_boxes (by omega) (hside i)
        (hside k) (hc0 i) (hc1 i) (hc0 k) (hc1 k)
        (fun ht => (hgap' i k hik ht).imp (fun h => by omega) (fun h => by omega)))
        (mem_Icc_add_one_of_mem_Icc_add_cond (σ i) (he.1 v hv))
        (mem_Icc_add_one_of_mem_Icc_add_cond (σ k) (he'.1 v hv)))
    (fun i k hσik b hb e he hbox => by
      obtain ⟨v, hv⟩ : ∃ v, v ∈ e := ⟨_, Sym2.out_fst_mem e⟩
      exact disjoint_left.1 (disjoint_two_sided_box_of_window (ρ' := R) (Mb := M) (Kb := K)
        (Gp := M + K + M' + K' + 2) le_rfl (by omega) (by omega) (by omega) (hside k)
        (hc0 i) (hc1 i) (hc0 k) (hc1 k) ⟨(hal i).1, (hal i).2.1⟩ hb
        (hgap' i k fun h => hσik (congrArg σ h)))
        (mem_Icc_add_one_of_mem_Icc_add_cond (σ k) (he.1 v hv)) (hbox v hv))
    (fun i k hσik a ha e he hbox => by
      obtain ⟨v, hv⟩ : ∃ v, v ∈ e := ⟨_, Sym2.out_fst_mem e⟩
      exact disjoint_left.1 (disjoint_two_sided_box_of_window (ρ' := R') (Mb := M') (Kb := K')
        (Gp := M + K + M' + K' + 2) (by omega) (by omega) (by omega) (by omega) (hside k)
        (hc0 i) (hc1 i) (hc0 k) (hc1 k) ⟨(hal i).2.2.1, (hal i).2.2.2⟩ ha
        (hgap' i k fun h => hσik (congrArg σ h)))
        (mem_Icc_add_one_of_mem_Icc_add_cond (σ k) (he.1 v hv)) (hbox v hv))
    (fun i b hb v hv hvR => ((hfacts i).2.2.2.2.2.1 b hb).2 v hv hvR)
    (fun i v hv => (hfacts i).2.2.2.2.1 v hv)
    (fun i a ha => ((hfacts i).2.2.2.2.2.2 a ha).2)
    (fun i v hv => (hhalf i).1 v hv)
    (fun i b hb v hv => (hhalf i).2.1 b hb v hv)
    (fun i a ha v hv => (hhalf i).2.2 a ha v hv)
    (fun i ω hω a b γ _ hb hf a' b' δ _ ha hf' => exists_walks_two_sided hW hWK hKM hWK' hK'M'
      hS hRR' (hside i) (hc0 i) (hc1 i) (hal i) hω hb ha hf hf')
  have hprod : c A ^ j ≤ ∏ i, law q ((fun ω : Config (LatticeSite 2) =>
      cond (σ i) ω (dualConfig ω)) ⁻¹' crossing (dir i) (lo i) (hi i)) := by
    calc c A ^ j = ∏ _i : Fin j, c A := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod fun i _ =>
          hCB.le_law_two_sided_side hW hWL (by omega) hA (hside i)
  calc c A ^ j * law q _ * law q _ = law q _ * law q _ * c A ^ j := by ring
    _ ≤ _ := mul_le_mul' le_rfl hprod
    _ ≤ _ := hmain

end Main

end PercLib.Models.Planar
