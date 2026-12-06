/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Section 4.5 and Theorem 24.
-/
module

public import PercLib.Models.Planar.Arms.HalfInnerGluing
public import PercLib.Models.Planar.Arms.HalfPlaneAnnuli
public import PercLib.Probability.FiniteEnergy.Insertion

/-!
# Half-plane arm events from a box and from a point

For bond percolation on `ℤ²` at `p = 1/2`, half-plane arm events from a box of fixed size are at
most a constant times as likely as the events from its centre: for every `r₀` there is `C < ∞`
with `P(A⁺_σ(r₀, R)) ≤ C P(A⁺_σ(0, R))` for all `R > r₀` and every centre `z`, for the colours
open–dual, dual–open–dual and open–dual–open. This joins the arm events from a point, whose
exponents are known (`exists_halfArmEvent_two_bounds`, `exists_halfArmEvent_three_bounds`,
`exists_halfArmEvent_open_dual_open_bounds`), to statements that hold above a fixed inner radius.

The proof is a local surgery (finite energy), in four steps.

* **Cutting the arms.** The arms from `B_{r₀}(z)` are started at their last vertex or face touching
  `B_ρ(z)`, for `ρ = r₀ + 1` (`ρ = r₀ + 2` for open–dual–open). A cut open arm starts at a vertex of
  the boundary of `B_ρ(z)` and only its first edge has an end in `B_ρ(z)`; a cut dual arm starts at
  a face of the ring of faces around `B_ρ(z)` and crosses only edges with no end in `B_ρ(z)`. Two
  open arms start at distinct vertices, and the arms start in the order in which they land
  (`strictMono_innerPos_of_half`).
* **Routes.** Explicit walks in the upper half-plane join `z` to the starts of the open arms and the
  faces at `z` to the starts of the dual arms: open routes along the line and then along the
  boundary of `B_ρ(z)` (`exists_walk_right`, `exists_walk_left`), or up the column of `z` first
  (`exists_walk_up`); dual routes along the bottom row of faces and then along the ring of faces
  (`exists_dualWalk_right`, `exists_dualWalk_left`), or up the column of faces at `z`, along the
  boundary of the faces of `B_ρ(z)` and out to the start (`exists_dualWalk_up`, `exists_walk_exit`).
  Positions on the boundary of the doubled box, as for `innerPos`, show that no dual route crosses
  an open route or the first edge of an open arm.
* **The surgery.** A configuration that agrees with `ω` on the edges with no end in `B_ρ(z)` and,
  among the others, opens exactly the open routes and the first edges of the open arms has the arm
  event from `z`: the new arms are the routes followed by the cut arms, which keep their landing
  positions (`mem_halfArmEvent_zero_of_routes`).
* **Probability.** Overwriting a finite block `F` of edges of probability one half by a fixed
  pattern multiplies a probability by at most `2^{|F|}` (`law_setOf_overwrite_mem_le`, from
  `prodBernoulli_inter_pattern`), and there are `2^{|F|}` patterns, so
  `P(A⁺_σ(r₀, R)) ≤ 4^{|F|} P(A⁺_σ(0, R))` when `ρ < R`. For `R ≤ ρ` the lower bounds on the
  events from a point give the comparison, and translation invariance makes the constant
  independent of the centre.

## Main results

* `exists_law_halfArmEvent_two_le_mul_law_halfArmEvent_zero`: two arms, open and dual.
* `exists_law_halfArmEvent_three_le_mul_law_halfArmEvent_zero`: three arms, dual, open, dual.
* `exists_law_halfArmEvent_three_open_le_mul_law_halfArmEvent_zero`: three arms, open, dual, open.
* `law_le_of_forall_exists_overwrite`: finite energy for a finite block of edges at one half.
* `mem_halfArmEvent_zero_of_routes`: routes from the centre glued to arms from a box.
* `exists_forall_mem_halfArmEvent_two`, `exists_forall_mem_halfArmEvent_three`,
  `exists_forall_mem_halfArmEvent_three_open`: the deterministic surgeries.

## Implementation notes

* The surgery overwrites the edges with an end in `B_ρ(z)`, which the event from `B_{r₀}(z)` reads.
  Overwriting only the edges inside `B_{r₀}(z)` is not enough: a dual route crossing only such
  edges cannot reach a dual arm that starts at a corner face of the ring around `B_{r₀}(z)` both of
  whose edges at the corner are open. Cutting the arms at `B_ρ(z)`, `ρ > r₀`, also separates two
  open arms that leave `B_{r₀}(z)` from one vertex.
* The open–dual–open surgery takes `ρ ≥ 2`, so that the faces at `z` are not on the boundary of the
  faces of `B_ρ(z)`, through which its dual route runs.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site PercLib.Probability
open scoped ENNReal

namespace PercLib.Models.Planar

/-! ### Finite energy for a block of edges -/

section FiniteEnergy

/-- **Overwriting a finite block of edges of probability one half.** If every edge of the finite
set `F` has probability one half, overwriting the configuration on `F` by a fixed pattern `a ⊆ F`
multiplies the probability of a measurable event by at most `2^{|F|}`: the configurations sent
into `B` form an event determined off `F`, independent of the pattern on `F`
(`prodBernoulli_inter_pattern`), and on the pattern `a` they lie in `B`. -/
theorem law_setOf_overwrite_mem_le {q : Sym2 (LatticeSite 2) → unitInterval}
    {F a : Finset (Sym2 (LatticeSite 2))} (ha : a ⊆ F) (hF : ∀ e ∈ F, (q e : ℝ) = 1 / 2)
    {B : Set (Config (LatticeSite 2))} (hB : MeasurableSet B) :
    law q {ω | (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) ∈ B} ≤
      2 ^ F.card * law q B := by
  classical
  set A : Set (Config (LatticeSite 2)) :=
    {ω | (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) ∈ B} with hA
  have hAm : MeasurableSet A := by
    have : Measurable fun ω : Config (LatticeSite 2) =>
        (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) := by fun_prop
    exact this hB
  have hout : ∀ ω ω' : Set (Sym2 (LatticeSite 2)),
      ω \ (F : Set (Sym2 (LatticeSite 2))) = ω' \ (F : Set (Sym2 (LatticeSite 2))) →
        (ω ∈ A ↔ ω' ∈ A) := fun ω ω' h => by
    simp only [hA, mem_ofPred_eq, h]
  have h := prodBernoulli_inter_pattern q F a ha A hAm hout
  have hsub : A ∩ {ω | ω ∩ (F : Set (Sym2 (LatticeSite 2))) = (a : Set _)} ⊆ B := by
    rintro ω ⟨hω, hωF⟩
    have : (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) = ω := by
      rw [← hωF, sdiff_union_inter]
    rw [← this]
    exact hω
  have hhalf : ∀ e ∈ F, (unitInterval.toNNReal (q e) : ℝ≥0∞) = 2⁻¹ ∧
      (unitInterval.toNNReal (unitInterval.symm (q e)) : ℝ≥0∞) = 2⁻¹ := by
    intro e he
    have hof : ∀ t : unitInterval, (unitInterval.toNNReal t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) :=
      fun t => by rw [ENNReal.ofReal, Real.toNNReal_of_nonneg t.2.1]; rfl
    refine ⟨?_, ?_⟩
    · rw [hof, hF e he, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    · rw [hof, unitInterval.coe_symm_eq, hF e he, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hp₁ : ∏ i ∈ a, (unitInterval.toNNReal (q i) : ℝ≥0∞) = 2⁻¹ ^ a.card := by
    rw [Finset.prod_congr rfl fun i hi => (hhalf i (ha hi)).1, Finset.prod_const]
  have hp₂ : ∏ i ∈ F \ a, (unitInterval.toNNReal (unitInterval.symm (q i)) : ℝ≥0∞) =
      2⁻¹ ^ (F \ a).card := by
    rw [Finset.prod_congr rfl fun i hi => (hhalf i (Finset.mem_sdiff.1 hi).1).2,
      Finset.prod_const]
  have hcard : (F \ a).card + a.card = F.card := Finset.card_sdiff_add_card_eq_card ha
  have hw : (2⁻¹ : ℝ≥0∞) ^ a.card * 2⁻¹ ^ (F \ a).card * 2 ^ F.card = 1 := by
    rw [← pow_add, add_comm, hcard, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero
      ENNReal.ofNat_ne_top, one_pow]
  change prodBernoulli q A ≤ 2 ^ F.card * prodBernoulli q B
  calc prodBernoulli q A
      = prodBernoulli q A * (2⁻¹ ^ a.card * 2⁻¹ ^ (F \ a).card * 2 ^ F.card) := by
        rw [hw, mul_one]
    _ = prodBernoulli q A * (∏ i ∈ a, (unitInterval.toNNReal (q i) : ℝ≥0∞)) *
          (∏ i ∈ F \ a, (unitInterval.toNNReal (unitInterval.symm (q i)) : ℝ≥0∞)) *
          2 ^ F.card := by
        rw [hp₁, hp₂]; ring
    _ = prodBernoulli q (A ∩ {ω | ω ∩ (F : Set (Sym2 (LatticeSite 2))) = (a : Set _)}) *
          2 ^ F.card := by rw [h]
    _ ≤ prodBernoulli q B * 2 ^ F.card := by gcongr
    _ = 2 ^ F.card * prodBernoulli q B := mul_comm _ _

/-- **Finite energy for a finite block.** If every configuration of `A` is sent into the
measurable event `B` by overwriting the finite block `F` of edges of probability one half with
some pattern, then `P(A) ≤ 2^{|F|} 2^{|F|} P(B)`: a union bound over the `2^{|F|}` patterns and
`law_setOf_overwrite_mem_le`. -/
theorem law_le_of_forall_exists_overwrite {q : Sym2 (LatticeSite 2) → unitInterval}
    {F : Finset (Sym2 (LatticeSite 2))} (hF : ∀ e ∈ F, (q e : ℝ) = 1 / 2)
    {A B : Set (Config (LatticeSite 2))} (hB : MeasurableSet B)
    (h : ∀ ω ∈ A, ∃ a ∈ F.powerset,
      (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) ∈ B) :
    law q A ≤ 2 ^ F.card * 2 ^ F.card * law q B := by
  have hsub : A ⊆ ⋃ a ∈ F.powerset,
      {ω | (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) ∈ B} :=
    fun ω hω => by
      obtain ⟨a, ha, hω'⟩ := h ω hω
      exact mem_biUnion ha hω'
  calc law q A ≤ law q (⋃ a ∈ F.powerset,
        {ω | (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) ∈ B}) :=
        measure_mono hsub
    _ ≤ ∑ a ∈ F.powerset, law q
        {ω | (ω \ (F : Set (Sym2 (LatticeSite 2)))) ∪ (a : Set (Sym2 (LatticeSite 2))) ∈ B} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ F.powerset, 2 ^ F.card * law q B :=
        Finset.sum_le_sum fun a ha => law_setOf_overwrite_mem_le (Finset.mem_powerset.1 ha) hF hB
    _ = 2 ^ F.card * 2 ^ F.card * law q B := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        ring

/-- The edges of `ℤ²` with an end in a box form a finite set. -/
theorem finite_setOf_mem_edgeSet_exists_mem_Icc (lo hi : LatticeSite 2) :
    {e : Sym2 (LatticeSite 2) | e ∈ (zdGraph 2).edgeSet ∧ ∃ v ∈ e, v ∈ Icc lo hi}.Finite := by
  refine (finite_setOf_forall_mem (Set.finite_Icc (lo - 1) (hi + 1))).subset ?_
  rintro e ⟨he, v, hv, hvB⟩
  induction e using Sym2.ind with
  | h x y =>
    have hxy : (zdGraph 2).Adj x y := he
    rw [zdGraph_two_adj_iff] at hxy
    rw [mem_Icc_two_iff] at hvB
    intro w hw
    rw [mem_Icc_two_iff]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega

end FiniteEnergy

/-! ### Gluing routes to arms from a box -/

section Gluing

variable {z : LatticeSite 2}

/-- A path does not return to its first vertex. -/
theorem _root_.SimpleGraph.Walk.IsPath.ne_of_mem_tail {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support.tail) : w ≠ u := by
  rintro rfl
  have hnd := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hnd
  exact hnd.1 hw

/-- **A new start for an arm from a larger box.** Let `s` be an arm of `ω` from `B_{r'}(z)` whose
edges are open (dual-open) in `ω'`, and let `p'` be a walk to the start of `s` that starts in the
start box of `B_r(z)`, `r ≤ r'`, never returns to it, stays in the interior of the outer box and
uses open (dual-open) edges of `ω'`. Then `p'` followed by `s` is an arm of `ω'` from `B_r(z)`
(`IsArm.append_left` for two radii and two configurations). -/
theorem IsArm.append_left_of_le {c : Bool} {r r' : ℕ} (hr : r ≤ r')
    {ω ω' : Config (LatticeSite 2)} {lo hi a' x b : LatticeSite 2}
    {s : (zdGraph 2).Walk x b} {p' : (zdGraph 2).Walk a' x}
    (hs : IsArm ω c z r' lo hi s) (hs' : ∀ e ∈ s.edges, e ∈ cond c ω' (dualConfig ω'))
    (ha' : a' ∈ cond c (Icc (z - r) (z + r)) (Icc (z - r - 1) (z + r)))
    (hS : ∀ w ∈ p'.support.tail, w ∉ cond c (Icc (z - r) (z + r)) (Icc (z - r - 1) (z + r)))
    (hT : ∀ w ∈ p'.support, w ∈ cond c (Icc (lo + 1) (hi - 1)) (Icc lo (hi - 1)))
    (hE : ∀ e ∈ p'.edges, e ∈ cond c ω' (dualConfig ω')) :
    IsArm ω' c z r lo hi (p'.append s) := by
  rw [isArm_iff_cond] at hs ⊢
  obtain ⟨hc, -⟩ := hs
  have hsub : cond c (Icc (z - r) (z + r)) (Icc (z - r - 1) (z + r)) ⊆
      cond c (Icc (z - r') (z + r')) (Icc (z - r' - 1) (z + r')) := by
    cases c
    · refine Icc_subset_Icc (fun i => ?_) (fun i => ?_) <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] <;> omega
    · refine Icc_subset_Icc (fun i => ?_) (fun i => ?_) <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] <;> omega
  refine ⟨⟨ha', fun w hw => ?_, hc.end_notMem, fun w hw => ?_⟩, fun e he' => ?_⟩
  · rw [SimpleGraph.Walk.tail_support_append, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hS w hw
    · exact fun h => hc.notMem_of_mem_tail w hw (hsub h)
  · rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil s), List.mem_append] at hw
    rcases hw with hw | hw
    · exact hT w (List.dropLast_subset _ hw)
    · exact hc.mem_of_mem_dropLast w hw
  · rw [SimpleGraph.Walk.edges_append, List.mem_append] at he'
    rcases he' with he' | he'
    · exact hE e he'
    · exact hs' e he'

/-- **An open arm touches its inner box only with its first edge.** After its first vertex an
open arm from `B_r(z)` avoids `B_r(z)`, so an edge of the arm with an end in `B_r(z)` is its first
edge. -/
theorem IsOpenArm.eq_of_mem_edges_of_mem_Icc {ω : Config (LatticeSite 2)} {r : ℕ}
    {lo hi x b : LatticeSite 2} {s : (zdGraph 2).Walk x b} (hs : IsOpenArm ω z r lo hi s)
    {e : Sym2 (LatticeSite 2)} (he : e ∈ s.edges) {v : LatticeSite 2} (hv : v ∈ e)
    (hvB : v ∈ Icc (z - r) (z + r)) : e = s(x, s.snd) := by
  cases s with
  | nil => simp at he
  | cons h p =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · exfalso
      refine hs.isCrossing.notMem_of_mem_tail v ?_ hvB
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact SimpleGraph.Walk.mem_support_of_mem_edges he hv

/-- **Cutting the arms at a larger box.** Arms of the half-plane from `B_{r₀}(z)`, started at
their last vertex (face) touching `B_ρ(z)` for `r₀ < ρ < R`, form a disjoint family of arms of the
half-plane from `B_ρ(z)` with the same landing positions (`IsArm.exists_append_eq_of_le`). Since
`B_{r₀}(z)` lies in the interior of `B_ρ(z)`, the new start of an open arm lies in the tail of the
old arm, so it is not a vertex of another open arm. -/
theorem exists_isArm_of_mem_halfArmEvent {j : ℕ} {σ : Fin j → Bool} {ω : Config (LatticeSite 2)}
    {r₀ ρ R : ℕ} (hr : r₀ < ρ) (hρR : ρ < R) (hω : ω ∈ halfArmEvent σ z r₀ R) :
    ∃ (x b : Fin j → LatticeSite 2) (s : ∀ i, (zdGraph 2).Walk (x i) (b i)),
      (∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (s i)) ∧ ArmsDisjoint σ s ∧
      (∀ i, ∀ v ∈ (s i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (s i)) ∧
      ∀ i k, i ≠ k → σ i = true → σ k = true → x i ∉ (s k).support := by
  obtain ⟨a, b, γ, hγ, hd, hH, ho⟩ := mem_halfArmEvent_iff.1 hω
  choose x q s hqs hs using fun i => (hγ i).exists_append_eq_of_le hr.le
  have hsupp : ∀ i, ∀ v ∈ (s i).support, v ∈ (γ i).support := fun i v hv => by
    rw [← hqs i, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr hv
  have htail : ∀ i, ∀ v ∈ (s i).support.tail, v ∈ (γ i).support.tail := fun i v hv => by
    rw [← hqs i, SimpleGraph.Walk.tail_support_append]
    exact List.mem_append_right _ hv
  have hBR : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆ Icc (z - R + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one hρR
  have hland : ∀ i, landingPos (z - R) (z + R) (σ i) (s i) =
      landingPos (z - R) (z + R) (σ i) (γ i) := fun i => by
    rw [← hqs i, landingPos_append _ ((hs i).not_nil hBR)]
  refine ⟨x, b, s, hs, hd.mono hsupp htail, fun i v hv => hH i v (hsupp i v hv),
    fun i k hik => (hland i).trans_lt ((ho hik).trans_eq (hland k).symm),
    fun i k hik hi hk hx => ?_⟩
  -- the new start of an open arm lies in the tail of the old arm
  have hxt : x i ∈ (γ i).support.tail := by
    have hx : x i ∈ (γ i).support := hsupp i _ (s i).start_mem_support
    rcases (SimpleGraph.Walk.mem_support_iff _).1 hx with hx | hx
    · exfalso
      have h₁ := (hs i).snd_mem hBR
      have h₂ := (hγ i).snd_mem (Icc_subset_Icc_add_one_sub_one (hr.trans hρR))
      rw [hi] at h₁ h₂
      simp only [Bool.cond_true] at h₁ h₂
      have e0 := congrFun hx 0
      have e1 := congrFun hx 1
      omega
    · exact hx
  exact hd.1 i k hik hi hk _ hxt (hsupp k _ hx)

/-- **The old arms after the surgery.** Let `ω'` agree with `ω` on the edges with no end in
`B_ρ(z)`, and with a set `S` containing the first edges of the open arms on the edges of `ℤ²`
with an end in `B_ρ(z)`. Then the arms of `ω` from `B_ρ(z)` use open (dual-open) edges of `ω'`:
only the first edge of an open arm has an end in `B_ρ(z)`, and a dual arm crosses only edges with
no end in `B_ρ(z)` (`IsDualArm.exists_mem_edgeSet_of_mem_edges`). -/
theorem forall_mem_edges_of_agree {j : ℕ} {σ : Fin j → Bool} {ρ R : ℕ}
    {ω ω' : Config (LatticeSite 2)} {S : Set (Sym2 (LatticeSite 2))}
    {x b : Fin j → LatticeSite 2} {s : ∀ i, (zdGraph 2).Walk (x i) (b i)}
    (hs : ∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (s i))
    (hS : ∀ i, σ i = true → s(x i, (s i).snd) ∈ S)
    (hin : ∀ e ∈ (zdGraph 2).edgeSet, (∃ v ∈ e, v ∈ Icc (z - ρ) (z + ρ)) → (e ∈ ω' ↔ e ∈ S))
    (hout : ∀ e, (∀ v ∈ e, v ∉ Icc (z - ρ) (z + ρ)) → (e ∈ ω' ↔ e ∈ ω)) :
    ∀ i, ∀ e ∈ (s i).edges, e ∈ cond (σ i) ω' (dualConfig ω') := by
  intro i e he
  cases h : σ i
  · have hd : IsDualArm ω z ρ (z - R) (z + R) (s i) := by
      have := hs i; rw [h] at this; exact this
    obtain ⟨e', he', heω, rfl, -, hout'⟩ := hd.exists_mem_edgeSet_of_mem_edges he
    exact ⟨e', ⟨he', fun h' => heω ((hout e' hout').1 h')⟩, rfl⟩
  · have ho : IsOpenArm ω z ρ (z - R) (z + R) (s i) := by
      have := hs i; rw [h] at this; exact this
    simp only [Bool.cond_true]
    by_cases hB : ∃ v ∈ e, v ∈ Icc (z - ρ) (z + ρ)
    · obtain ⟨v, hv, hvB⟩ := hB
      have := ho.eq_of_mem_edges_of_mem_Icc he hv hvB
      subst this
      exact (hin _ ((s i).edges_subset_edgeSet he) ⟨v, hv, hvB⟩).2 (hS i h)
    · simp only [not_exists, not_and] at hB
      exact (hout e hB).2 (ho.mem_of_mem_edges e he)

/-- **Gluing routes to arms from a box.** Let `s` be a disjoint family of arms of the half-plane
from `B_ρ(z)`, `ρ < R`, landing in increasing order, whose edges are open (dual-open) in `ω'`. Let
the routes `W i` run from `z` (open) or from a face at `z` (dual) to the starts of the arms, never
return to their first vertex (face), stay in `B_ρ(z)` (in the faces touching it) and in the
half-plane, use open (dual-open) edges of `ω'`, and let two routes of one colour share no vertex
other than `z` (no face). Then the routes followed by the arms form the half-plane arm event of
`ω'` from `z`: they land where the arms land. The twelve hypotheses are those on the cut arms and
those on the routes, in the form in which the three surgeries produce them. -/
theorem mem_halfArmEvent_zero_of_routes {j : ℕ} {σ : Fin j → Bool} {ρ R : ℕ} (hρR : ρ < R)
    {ω ω' : Config (LatticeSite 2)} {x b c : Fin j → LatticeSite 2}
    {s : ∀ i, (zdGraph 2).Walk (x i) (b i)} {W : ∀ i, (zdGraph 2).Walk (c i) (x i)}
    (hs : ∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (s i))
    (hsH : ∀ i, ∀ v ∈ (s i).support, z 1 ≤ v 1) (hsd : ArmsDisjoint σ s)
    (hso : StrictMono fun i => landingPos (z - R) (z + R) (σ i) (s i))
    (hs' : ∀ i, ∀ e ∈ (s i).edges, e ∈ cond (σ i) ω' (dualConfig ω'))
    (hc : ∀ i, c i ∈ cond (σ i) {z} (Icc (z - 1) z))
    (hWt : ∀ i, ∀ v ∈ (W i).support.tail, v ∉ cond (σ i) {z} (Icc (z - 1) z))
    (hWB : ∀ i, ∀ v ∈ (W i).support,
      v ∈ cond (σ i) (Icc (z - ρ) (z + ρ)) (Icc (z - ρ - 1) (z + ρ)))
    (hWH : ∀ i, ∀ v ∈ (W i).support, z 1 ≤ v 1)
    (hWe : ∀ i, ∀ e ∈ (W i).edges, e ∈ cond (σ i) ω' (dualConfig ω'))
    (hWd : ∀ i k, i ≠ k → σ i = σ k →
      ∀ v ∈ cond (σ i) (W i).support.tail (W i).support, v ∉ (W k).support) :
    ω' ∈ halfArmEvent σ z 0 R := by
  have hBR : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆ Icc (z - R + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one hρR
  have hnil : ∀ i, ¬(s i).Nil := fun i => (hs i).not_nil hBR
  have hcr : ∀ i, ∀ v ∈ (s i).support.tail,
      v ∉ cond (σ i) (Icc (z - ρ) (z + ρ)) (Icc (z - ρ - 1) (z + ρ)) := fun i =>
    (isArm_iff_cond.1 (hs i)).1.notMem_of_mem_tail
  -- the routes followed by the old arms
  have hgl : ∀ i, IsArm ω' (σ i) z 0 (z - R) (z + R) ((W i).append (s i)) := by
    intro i
    refine IsArm.append_left_of_le (Nat.zero_le ρ) (hs i) (hs' i) ?_ ?_ ?_ (hWe i)
    · simp only [Nat.cast_zero, sub_zero, add_zero, Icc_self]
      exact hc i
    · simp only [Nat.cast_zero, sub_zero, add_zero, Icc_self]
      exact hWt i
    · intro v hv
      have h := hWB i v hv
      cases h' : σ i <;> simp only [h', Bool.cond_true, Bool.cond_false] at h ⊢
      · rw [mem_Icc_two_iff] at h ⊢
        simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at h ⊢
        omega
      · exact hBR h
  refine mem_halfArmEvent_iff.2 ⟨c, b, fun i => (W i).append (s i), hgl, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i k hik hi hk v hv hv'
    have hσ : σ i = σ k := hi.trans hk.symm
    rw [SimpleGraph.Walk.tail_support_append, List.mem_append] at hv
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hv'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact hWd i k hik hσ v (by rw [hi]; exact hv) hv'
    · exact hcr k v hv' (hσ ▸ hWB i v (List.mem_of_mem_tail hv))
    · exact hcr i v hv (hσ ▸ hWB k v hv')
    · exact (hsd.pair hik hσ).1 v (by rw [hi]; exact hv) (List.mem_of_mem_tail hv')
  · intro i k hik hi hk v hv hv'
    have hσ : σ i = σ k := hi.trans hk.symm
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hv hv'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact hWd i k hik hσ v (by rw [hi]; exact hv) hv'
    · exact hcr k v hv' (hσ ▸ hWB i v hv)
    · exact hcr i v hv (hσ ▸ hWB k v hv')
    · exact (hsd.pair hik hσ).1 v (by rw [hi]; exact List.mem_of_mem_tail hv)
        (List.mem_of_mem_tail hv')
  · intro i v hv
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hWH i v hv
    · exact hsH i v (List.mem_of_mem_tail hv)
  · intro i k hik
    simp only
    rw [landingPos_append _ (hnil i), landingPos_append _ (hnil k)]
    exact hso hik

end Gluing

/-! ### Faces and the edges they cross -/

section Faces

/-- **A dual step between two faces is open** when every edge of `ℤ²` whose ends are corners of
both faces is closed. -/
theorem mem_dualConfig_of_forall {ω : Config (LatticeSite 2)} {g g' : LatticeSite 2}
    (h : (zdGraph 2).Adj g g')
    (hω : ∀ p p' : LatticeSite 2, (zdGraph 2).Adj p p' → p ∈ Icc g (g + 1) →
      p' ∈ Icc g (g + 1) → p ∈ Icc g' (g' + 1) → p' ∈ Icc g' (g' + 1) → s(p, p') ∉ ω) :
    s(g, g') ∈ dualConfig ω := by
  have hE : s(g, g') ∈ (zdGraph 2).edgeSet := h
  obtain ⟨e, he, hee⟩ : ∃ e ∈ (zdGraph 2).edgeSet, dualEdge e = s(g, g') :=
    ⟨_, map_add_mem_edgeSet 1 (dualEdge_mem_edgeSet hE), by
      rw [dualEdge_map_add, map_add_one_dualEdge_dualEdge hE]⟩
  refine ⟨e, ⟨he, ?_⟩, hee⟩
  induction e using Sym2.ind with
  | h p p' =>
    have hg : g ∈ dualEdge s(p, p') := by rw [hee]; exact Sym2.mem_mk_left _ _
    have hg' : g' ∈ dualEdge s(p, p') := by rw [hee]; exact Sym2.mem_mk_right _ _
    exact hω p p' he (mem_Icc_of_mem_dualEdge he (Sym2.mem_mk_left _ _) hg)
      (mem_Icc_of_mem_dualEdge he (Sym2.mem_mk_right _ _) hg)
      (mem_Icc_of_mem_dualEdge he (Sym2.mem_mk_left _ _) hg')
      (mem_Icc_of_mem_dualEdge he (Sym2.mem_mk_right _ _) hg')

variable {g g' p p' : LatticeSite 2}

/-- **Faces touching a box.** Two adjacent faces touching the box `Icc lo hi` cross an edge with an
end in the box. -/
theorem mem_Icc_or_mem_Icc_of_corners {lo hi : LatticeSite 2} (hle₀ : lo 0 ≤ hi 0)
    (hle₁ : lo 1 ≤ hi 1) (hg : (zdGraph 2).Adj g g') (hp : (zdGraph 2).Adj p p')
    (h₁ : p ∈ Icc g (g + 1)) (h₂ : p' ∈ Icc g (g + 1)) (h₃ : p ∈ Icc g' (g' + 1))
    (h₄ : p' ∈ Icc g' (g' + 1)) (hgB : g ∈ Icc (lo - 1) hi) (hg'B : g' ∈ Icc (lo - 1) hi) :
    p ∈ Icc lo hi ∨ p' ∈ Icc lo hi := by
  rw [mem_Icc_two_iff] at h₁ h₂ h₃ h₄ hgB hg'B ⊢
  rw [mem_Icc_two_iff]
  rw [zdGraph_two_adj_iff] at hg hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ hgB hg'B
  omega

/-- **Faces outside the inner faces of a box.** Two adjacent faces, neither of them a face of the
box `Icc lo hi`, cross an edge with an end outside the box. -/
theorem notMem_Icc_or_notMem_Icc_of_corners {lo hi : LatticeSite 2} (h₀ : lo 0 < hi 0)
    (h₁' : lo 1 < hi 1) (hg : (zdGraph 2).Adj g g') (hp : (zdGraph 2).Adj p p')
    (h₁ : p ∈ Icc g (g + 1)) (h₂ : p' ∈ Icc g (g + 1)) (h₃ : p ∈ Icc g' (g' + 1))
    (h₄ : p' ∈ Icc g' (g' + 1)) (hgB : g ∉ Icc lo (hi - 1)) (hg'B : g' ∉ Icc lo (hi - 1)) :
    p ∉ Icc lo hi ∨ p' ∉ Icc lo hi := by
  rw [mem_Icc_two_iff] at h₁ h₂ h₃ h₄ hgB hg'B ⊢
  rw [mem_Icc_two_iff]
  rw [zdGraph_two_adj_iff] at hg hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ hgB hg'B
  omega

/-- **Faces above a line** do not cross an edge of the line. -/
theorem not_and_of_corners {y : ℤ} (hg : (zdGraph 2).Adj g g') (hp : (zdGraph 2).Adj p p')
    (h₁ : p ∈ Icc g (g + 1)) (h₂ : p' ∈ Icc g (g + 1)) (h₃ : p ∈ Icc g' (g' + 1))
    (h₄ : p' ∈ Icc g' (g' + 1)) (hg1 : y ≤ g 1) (hg'1 : y ≤ g' 1) :
    ¬(p 1 = y ∧ p' 1 = y) := by
  rw [mem_Icc_two_iff] at h₁ h₂ h₃ h₄
  rw [zdGraph_two_adj_iff] at hg hp
  simp only [Pi.add_apply, Pi.one_apply] at h₁ h₂ h₃ h₄
  omega

/-- **Inner faces** do not cross an edge of the boundary of the box. -/
theorem not_and_mem_boxBoundary_of_corners {lo hi : LatticeSite 2} (h₀ : lo 0 + 1 < hi 0)
    (h₁' : lo 1 + 1 < hi 1) (hg : (zdGraph 2).Adj g g') (hp : (zdGraph 2).Adj p p')
    (h₁ : p ∈ Icc g (g + 1)) (h₂ : p' ∈ Icc g (g + 1)) (h₃ : p ∈ Icc g' (g' + 1))
    (h₄ : p' ∈ Icc g' (g' + 1)) (hgB : g ∈ Icc lo (hi - 1)) (hg'B : g' ∈ Icc lo (hi - 1)) :
    ¬(p ∈ boxBoundary lo hi ∧ p' ∈ boxBoundary lo hi) := by
  rw [mem_boxBoundary_two_iff, mem_boxBoundary_two_iff]
  rw [mem_Icc_two_iff] at h₁ h₂ h₃ h₄ hgB hg'B
  rw [zdGraph_two_adj_iff] at hg hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ hgB hg'B
  omega

end Faces

/-! ### Positions on the boundaries -/

section Positions

variable {z : LatticeSite 2} {ρ : ℕ}

/-- **Inner positions of open starts.** For a vertex `a` of the upper half of the boundary of
`B_ρ(z)` and a neighbour `b` of it outside `B_ρ(z)` above the line, the doubled position of the
midpoint `a + b` on the boundary of the doubled box (the inner position of an open arm from
`B_ρ(z)` with first edge `{a, b}`) is twice the position of `a` on the boundary of `B_ρ(z)` plus
`3`, `5` or `7` according to the side of `a` (right half-side, top, left half-side; at a corner
both values occur). -/
theorem perimeterPos_add_of_mem_boxBoundary (hρ : 1 ≤ ρ) {a b : LatticeSite 2}
    (ha : a ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ)) (ha1 : z 1 ≤ a 1)
    (hab : (zdGraph 2).Adj a b) (hb : b ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ))
    (hb1 : z 1 ≤ b 1) :
    3 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) a ∧ perimeterPos (z - ρ) (z + ρ) a ≤ 7 * ρ ∧
      ((perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
          (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (a + b) =
            2 * perimeterPos (z - ρ) (z + ρ) a + 3 ∧ perimeterPos (z - ρ) (z + ρ) a ≤ 4 * ρ) ∨
        (perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
          (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (a + b) =
            2 * perimeterPos (z - ρ) (z + ρ) a + 5 ∧ 4 * ρ ≤ perimeterPos (z - ρ) (z + ρ) a ∧
          perimeterPos (z - ρ) (z + ρ) a ≤ 6 * ρ) ∨
        (perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
          (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (a + b) =
            2 * perimeterPos (z - ρ) (z + ρ) a + 7 ∧ 6 * ρ ≤ perimeterPos (z - ρ) (z + ρ) a)) := by
  rw [mem_boxBoundary_two_iff] at ha
  rw [mem_Icc_two_iff] at hb
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at ha hb
  unfold perimeterPos
  simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.mul_apply, Pi.ofNat_apply]
  push_cast
  rw [zdGraph_two_adj_iff] at hab
  rcases hab with ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩ <;> split_ifs <;> omega

/-- **Inner positions of dual starts.** The doubled position of the centre `2f + 1` of a face `f`
on the boundary of the doubled box is twice the position of `f` on the boundary of the faces
touching `B_ρ(z)`. -/
theorem perimeterPos_two_nsmul_add_one (z f : LatticeSite 2) (ρ : ℕ) :
    perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
        (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (2 • f + 1) =
      2 * perimeterPos (z - ρ - 1) (z + ρ) f := by
  unfold perimeterPos
  simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.mul_apply, Pi.ofNat_apply]
  push_cast
  split_ifs <;> omega

/-- **Positions of the edges between two faces of the ring.** Two consecutive faces `g`, `g'`
of the upper half of the ring of faces around `B_ρ(z)` cross the edge whose doubled midpoint has
doubled position `2 pos g + 1`, between their centres. The eleven hypotheses describe the two
faces and the two common corners `p`, `p'` of them, the ends of that edge. -/
theorem perimeterPos_add_of_corners (hρ : 1 ≤ ρ) {g g' p p' : LatticeSite 2}
    (hg : g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ))
    (hg' : g' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ))
    (hg1 : z 1 ≤ g 1) (hg'1 : z 1 ≤ g' 1)
    (hgg' : perimeterPos (z - ρ - 1) (z + ρ) g' = perimeterPos (z - ρ - 1) (z + ρ) g + 1)
    (hp : (zdGraph 2).Adj p p') (h₁ : p ∈ Icc g (g + 1)) (h₂ : p' ∈ Icc g (g + 1))
    (h₃ : p ∈ Icc g' (g' + 1)) (h₄ : p' ∈ Icc g' (g' + 1)) :
    perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
        (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (p + p') =
      2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 := by
  rw [mem_boxBoundary_two_iff] at hg hg'
  rw [mem_Icc_two_iff] at h₁ h₂ h₃ h₄
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hg hg' h₁ h₂ h₃ h₄
  unfold perimeterPos at hgg' ⊢
  simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.mul_apply, Pi.ofNat_apply] at hgg' ⊢
  push_cast at hgg' ⊢
  rw [zdGraph_two_adj_iff] at hp
  rcases hp with ⟨h0, h1 | h1⟩ | ⟨h1, h0 | h0⟩ <;> split_ifs at hgg' ⊢ <;> omega

/-- **Positions of the ring face outside an edge of the boundary.** For consecutive vertices
`w`, `w'` of the upper half of the boundary of `B_ρ(z)`, the face of the ring outside the edge
`{w, w'}` has doubled position twice the position of `w` plus `4`, `6` or `8` according to the
side of the edge. -/
theorem two_mul_perimeterPos_of_corners (hρ : 1 ≤ ρ) {w w' g : LatticeSite 2}
    (hw : w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ))
    (hw' : w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ))
    (hww' : perimeterPos (z - ρ) (z + ρ) w' = perimeterPos (z - ρ) (z + ρ) w + 1)
    (h3 : 3 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) w)
    (h7 : perimeterPos (z - ρ) (z + ρ) w' ≤ 7 * ρ)
    (hg : g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ)) (h₁ : w ∈ Icc g (g + 1))
    (h₂ : w' ∈ Icc g (g + 1)) :
    (2 * perimeterPos (z - ρ - 1) (z + ρ) g = 2 * perimeterPos (z - ρ) (z + ρ) w + 4 ∧
        perimeterPos (z - ρ) (z + ρ) w < 4 * ρ) ∨
      (2 * perimeterPos (z - ρ - 1) (z + ρ) g = 2 * perimeterPos (z - ρ) (z + ρ) w + 6 ∧
        4 * ρ ≤ perimeterPos (z - ρ) (z + ρ) w ∧ perimeterPos (z - ρ) (z + ρ) w < 6 * ρ) ∨
      (2 * perimeterPos (z - ρ - 1) (z + ρ) g = 2 * perimeterPos (z - ρ) (z + ρ) w + 8 ∧
        6 * ρ ≤ perimeterPos (z - ρ) (z + ρ) w) := by
  rw [mem_boxBoundary_two_iff] at hg hw hw'
  rw [mem_Icc_two_iff] at h₁ h₂
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hg hw hw' h₁ h₂
  unfold perimeterPos at hww' h3 h7 ⊢
  simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hww' h3 h7 ⊢
  split_ifs at hww' h3 h7 ⊢ <;> omega

/-- Positions on the two half-sides of the boundary of `B_ρ(z)`. -/
theorem perimeterPos_of_halfSide {v : LatticeSite 2} (hρ : 1 ≤ ρ) (hv1 : z 1 ≤ v 1) :
    (v 0 = z 0 + ρ → perimeterPos (z - ρ) (z + ρ) v = 3 * ρ + (v 1 - z 1)) ∧
      (v 0 = z 0 - ρ → perimeterPos (z - ρ) (z + ρ) v = 7 * ρ - (v 1 - z 1)) := by
  constructor <;> intro h <;> unfold perimeterPos <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] <;> split_ifs <;> omega

/-- Points of the upper half of the boundary of `B_ρ(z)` lie above the line. -/
theorem le_of_perimeterPos_le {v : LatticeSite 2}
    (hv : v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ))
    (h3 : 3 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) v)
    (h7 : perimeterPos (z - ρ) (z + ρ) v ≤ 7 * ρ) : z 1 ≤ v 1 := by
  rw [mem_boxBoundary_two_iff] at hv
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at hv
  unfold perimeterPos at h3 h7
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at h3 h7
  split_ifs at h3 h7 <;> omega

/-- Faces of the upper half of the ring of faces around `B_ρ(z)` lie above the line. -/
theorem le_of_perimeterPos_le_of_face {v : LatticeSite 2}
    (hv : v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ))
    (h3 : 3 * (ρ : ℤ) + 2 ≤ perimeterPos (z - ρ - 1) (z + ρ) v)
    (h7 : perimeterPos (z - ρ - 1) (z + ρ) v ≤ 7 * ρ + 3) : z 1 ≤ v 1 := by
  rw [mem_boxBoundary_two_iff] at hv
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hv
  unfold perimeterPos at h3 h7
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at h3 h7
  split_ifs at h3 h7 <;> omega

/-- Faces of the upper half of the boundary of the inner faces of `B_ρ(z)` lie above the line. -/
theorem le_of_perimeterPos_le_of_inner {v : LatticeSite 2}
    (hv : v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1))
    (h3 : 3 * (ρ : ℤ) - 1 ≤ perimeterPos (z - ρ) (z + ρ - 1) v)
    (h7 : perimeterPos (z - ρ) (z + ρ - 1) v ≤ 7 * ρ - 4) : z 1 ≤ v 1 := by
  rw [mem_boxBoundary_two_iff] at hv
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hv
  unfold perimeterPos at h3 h7
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at h3 h7
  split_ifs at h3 h7 <;> omega

end Positions

/-! ### Open dual steps after the surgery -/

section Steps

variable {z : LatticeSite 2} {ρ : ℕ}

/-- **A step along the bottom row of faces is open** after the surgery, when the edge it crosses
is not opened. -/
theorem mem_dualConfig_of_row_step {ω' : Config (LatticeSite 2)}
    {S : Set (Sym2 (LatticeSite 2))}
    (hin : ∀ e ∈ (zdGraph 2).edgeSet, (∃ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) →
      (e ∈ ω' ↔ e ∈ S))
    {t : ℤ} (ht₁ : z 0 - ρ ≤ t + 1) (ht₂ : t + 1 ≤ z 0 + ρ)
    (hnot : s(![t + 1, z 1], ![t + 1, z 1 + 1]) ∉ S) :
    s(![t, z 1], ![t + 1, z 1]) ∈ dualConfig ω' := by
  have hadj : (zdGraph 2).Adj ![t, z 1] ![t + 1, z 1] := by
    rw [zdGraph_two_adj_iff]
    simp
  refine mem_dualConfig_of_forall hadj fun p p' hpp' h₁ h₂ h₃ h₄ => ?_
  rw [mem_Icc_two_iff] at h₁ h₂ h₃ h₄
  simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h₁ h₂ h₃ h₄
  rw [zdGraph_two_adj_iff] at hpp'
  have hpe : s(p, p') = s(![t + 1, z 1], ![t + 1, z 1 + 1]) := by
    rcases (show (p 1 = z 1 ∧ p' 1 = z 1 + 1) ∨ (p 1 = z 1 + 1 ∧ p' 1 = z 1) by omega) with h | h
    · exact Sym2.eq_iff.2 (Or.inl ⟨eq_vec_two_iff.2 ⟨by omega, h.1⟩,
        eq_vec_two_iff.2 ⟨by omega, h.2⟩⟩)
    · exact Sym2.eq_iff.2 (Or.inr ⟨eq_vec_two_iff.2 ⟨by omega, h.1⟩,
        eq_vec_two_iff.2 ⟨by omega, h.2⟩⟩)
  rw [hpe, hin _ (vertical_mem_edgeSet _ _) ⟨_, Sym2.mem_mk_left _ _, by
    rw [mem_Icc_two_iff]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    omega⟩]
  exact hnot

/-- **A step along the ring of faces is open** after the surgery, when every edge opened by the
surgery lies in `B_ρ(z)` or is an edge whose doubled midpoint is not the one of the edge crossed by
the step. -/
theorem mem_dualConfig_of_ring_step (hρ : 1 ≤ ρ) {ω' : Config (LatticeSite 2)}
    {S : Set (Sym2 (LatticeSite 2))}
    (hin : ∀ e ∈ (zdGraph 2).edgeSet, (∃ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) →
      (e ∈ ω' ↔ e ∈ S))
    {g g' : LatticeSite 2} (hadj : (zdGraph 2).Adj g g')
    (hg : g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ))
    (hg' : g' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ)) (hg1 : z 1 ≤ g 1)
    (hg'1 : z 1 ≤ g' 1)
    (hgg' : perimeterPos (z - ρ - 1) (z + ρ) g' = perimeterPos (z - ρ - 1) (z + ρ) g + 1)
    (hS : ∀ e ∈ S, (∀ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) ∨
      ∃ a b, e = s(a, b) ∧ perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
        (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (a + b) ≠
          2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1) :
    s(g, g') ∈ dualConfig ω' := by
  refine mem_dualConfig_of_forall hadj fun p p' hpp' h₁ h₂ h₃ h₄ => ?_
  have hF := mem_Icc_or_mem_Icc_of_corners (lo := z - ρ) (hi := z + ρ)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
    hadj hpp' h₁ h₂ h₃ h₄ hg.1 hg'.1
  rw [hin _ hpp' (hF.elim (fun h => ⟨p, Sym2.mem_mk_left _ _, h⟩)
    fun h => ⟨p', Sym2.mem_mk_right _ _, h⟩)]
  intro he
  rcases hS _ he with hB | ⟨a, b, hab, hI⟩
  · have hin' : g ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1) ∧
        g' ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1) := by
      rw [mem_boxBoundary_two_iff] at hg hg'
      rw [mem_Icc_two_iff, mem_Icc_two_iff]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hg hg' ⊢
      omega
    have := notMem_Icc_or_notMem_Icc_of_corners
      (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
      (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
      hadj hpp' h₁ h₂ h₃ h₄ hin'.1 hin'.2
    exact this.elim (fun h => h (hB p (Sym2.mem_mk_left _ _)))
      fun h => h (hB p' (Sym2.mem_mk_right _ _))
  · have hsum : p + p' = a + b := by
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
    exact hI (hsum ▸ perimeterPos_add_of_corners hρ hg hg' hg1 hg'1 hgg' hpp' h₁ h₂ h₃ h₄)

/-- **A step between two faces of `B_ρ(z)` above the line is open** after the surgery, when every
opened edge lies on the line, on the boundary of `B_ρ(z)` or has an end outside `B_ρ(z)`. -/
theorem mem_dualConfig_of_inner_step (hρ : 1 ≤ ρ) {ω' : Config (LatticeSite 2)}
    {S : Set (Sym2 (LatticeSite 2))}
    (hin : ∀ e ∈ (zdGraph 2).edgeSet, (∃ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) →
      (e ∈ ω' ↔ e ∈ S))
    {g g' : LatticeSite 2} (hadj : (zdGraph 2).Adj g g')
    (hg : g ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1))
    (hg' : g' ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1)) (hg1 : z 1 ≤ g 1) (hg'1 : z 1 ≤ g' 1)
    (hS : ∀ e ∈ S, (∃ t : ℤ, e = s(![t, z 1], ![t + 1, z 1])) ∨
      (∃ w w', e = s(w, w') ∧ w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
        w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ)) ∨
      ∃ v ∈ e, v ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) :
    s(g, g') ∈ dualConfig ω' := by
  refine mem_dualConfig_of_forall hadj fun p p' hpp' h₁ h₂ h₃ h₄ => ?_
  have hpB : ∀ u ∈ Icc g (g + 1), u ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
    intro u hu
    rw [mem_Icc_two_iff] at hu hg ⊢
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hu hg ⊢
    omega
  rw [hin _ hpp' ⟨p, Sym2.mem_mk_left _ _, hpB p h₁⟩]
  intro he
  rcases hS _ he with ⟨t, ht⟩ | ⟨w, w', hww, hw, hw'⟩ | ⟨v, hv, hvB⟩
  · refine not_and_of_corners hadj hpp' h₁ h₂ h₃ h₄ hg1 hg'1 ?_
    rcases Sym2.eq_iff.1 ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · refine not_and_mem_boxBoundary_of_corners
      (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
      (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
      hadj hpp' h₁ h₂ h₃ h₄ hg hg' ?_
    rcases Sym2.eq_iff.1 hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hw, hw'⟩
    · exact ⟨hw', hw⟩
  · rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hvB (hpB _ h₁)
    · exact hvB (hpB _ h₂)

end Steps

/-! ### Routes -/

section Routes

/-- **Walking along an arc of the boundary of a box.** Two points of the boundary of a box of
positive width and height, the first at a position at most that of the second, are joined by a
walk along the boundary through the points of positions between theirs, each step joining
consecutive positions (`exists_walk_boundary` without the reduction modulo the perimeter). -/
theorem exists_walk_arc {lo hi u v : LatticeSite 2} (h₀ : lo 0 < hi 0) (h₁ : lo 1 < hi 1)
    (hu : u ∈ boxBoundary lo hi) (hv : v ∈ boxBoundary lo hi)
    (huv : perimeterPos lo hi u ≤ perimeterPos lo hi v) :
    ∃ q : (zdGraph 2).Walk u v,
      (∀ w ∈ q.support, w ∈ boxBoundary lo hi ∧ perimeterPos lo hi u ≤ perimeterPos lo hi w ∧
        perimeterPos lo hi w ≤ perimeterPos lo hi v) ∧
      ∀ e ∈ q.edges, ∃ w w', w ∈ boxBoundary lo hi ∧ w' ∈ boxBoundary lo hi ∧
        perimeterPos lo hi w' = perimeterPos lo hi w + 1 ∧
        perimeterPos lo hi u ≤ perimeterPos lo hi w ∧ perimeterPos lo hi w' ≤ perimeterPos lo hi v ∧
        e = s(w, w') := by
  have hne : lo ≠ hi := fun h => by rw [h] at h₀; exact lt_irrefl _ h₀
  have pu := perimeterPos_nonneg hu.1
  have pv := perimeterPos_nonneg hv.1
  have pv' := perimeterPos_lt hne hv.1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = perimeterPos lo hi v - perimeterPos lo hi u :=
    ⟨(perimeterPos lo hi v - perimeterPos lo hi u).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨w, hw, hpw, q, hqs, hqd⟩ :=
    exists_walk_boundary h₀ h₁ n u (perimeterPos lo hi u) hu (Or.inl rfl) (by omega)
  have pw := perimeterPos_nonneg hw.1
  have hwv : w = v := perimeterPos_injOn lo hi hw hv (by omega)
  subst hwv
  refine ⟨q, fun x hx => ?_, fun e he => ?_⟩
  · obtain ⟨hxb, k, hk0, hkn, hk⟩ := hqs x hx
    have := perimeterPos_nonneg hxb.1
    exact ⟨hxb, by omega, by omega⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk0, hkn, hk₁, hk₂⟩ := hqd d hd
    have hf := (hqs _ (q.dart_fst_mem_support_of_mem_darts hd)).1
    have hs := (hqs _ (q.dart_snd_mem_support_of_mem_darts hd)).1
    have := perimeterPos_nonneg hf.1
    have := perimeterPos_nonneg hs.1
    exact ⟨d.fst, d.snd, hf, hs, by omega, by omega, by omega, rfl⟩

variable {z : LatticeSite 2} {ρ : ℕ}

/-- **The open route to the right.** From `z` along the line to the right end `(z₀ + ρ, z₁)` of the
upper half of the boundary of `B_ρ(z)`, then counterclockwise along the boundary to `a`. -/
theorem exists_walk_right (hρ : 1 ≤ ρ) {a : LatticeSite 2}
    (ha : a ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ))
    (h3 : 3 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) a) :
    ∃ W : (zdGraph 2).Walk z a,
      (∀ v ∈ W.support, (v 1 = z 1 ∧ z 0 ≤ v 0 ∧ v 0 ≤ z 0 + ρ) ∨
        (v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          3 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) v ∧
          perimeterPos (z - ρ) (z + ρ) v ≤ perimeterPos (z - ρ) (z + ρ) a)) ∧
      ∀ e ∈ W.edges, (∃ t : ℤ, z 0 ≤ t ∧ t + 1 ≤ z 0 + ρ ∧ e = s(![t, z 1], ![t + 1, z 1])) ∨
        ∃ w w', w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          perimeterPos (z - ρ) (z + ρ) w' = perimeterPos (z - ρ) (z + ρ) w + 1 ∧
          3 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) w ∧
          perimeterPos (z - ρ) (z + ρ) w' ≤ perimeterPos (z - ρ) (z + ρ) a ∧ e = s(w, w') := by
  have hr : (![z 0 + ρ, z 1] : LatticeSite 2) ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) := by
    refine mem_boxBoundary_two_iff.2 ⟨?_, Or.inr (Or.inl ?_)⟩ <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    omega
  have hpr : perimeterPos (z - ρ) (z + ρ) ![z 0 + ρ, z 1] = 3 * ρ := by
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    split_ifs <;> omega
  obtain ⟨p₁, hp₁s, hp₁e⟩ := exists_walk_row (z 1) (a := z 0) (b := z 0 + ρ) (by omega)
  obtain ⟨p₂, hp₂s, hp₂e⟩ := exists_walk_arc (lo := z - ρ) (hi := z + ρ)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega) hr ha (by omega)
  refine ⟨(p₁.reverse.copy (eq_vec_two z).symm rfl).append p₂, fun v hv => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact Or.inl (hp₁s v hv)
    · obtain ⟨h₁, h₂, h₃⟩ := hp₂s v hv
      exact Or.inr ⟨h₁, by omega, h₃⟩
  · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
      SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact Or.inl (hp₁e e he)
    · obtain ⟨w, w', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp₂e e he
      exact Or.inr ⟨w, w', h₁, h₂, h₃, by omega, h₅, h₆⟩

/-- **The open route to the left.** From `z` along the line to the left end `(z₀ - ρ, z₁)`, then
clockwise along the boundary of `B_ρ(z)` to `a`. -/
theorem exists_walk_left (hρ : 1 ≤ ρ) {a : LatticeSite 2}
    (ha : a ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ))
    (h7 : perimeterPos (z - ρ) (z + ρ) a ≤ 7 * ρ) :
    ∃ W : (zdGraph 2).Walk z a,
      (∀ v ∈ W.support, (v 1 = z 1 ∧ z 0 - ρ ≤ v 0 ∧ v 0 ≤ z 0) ∨
        (v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          perimeterPos (z - ρ) (z + ρ) a ≤ perimeterPos (z - ρ) (z + ρ) v ∧
          perimeterPos (z - ρ) (z + ρ) v ≤ 7 * ρ)) ∧
      ∀ e ∈ W.edges, (∃ t : ℤ, z 0 - ρ ≤ t ∧ t + 1 ≤ z 0 ∧ e = s(![t, z 1], ![t + 1, z 1])) ∨
        ∃ w w', w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          perimeterPos (z - ρ) (z + ρ) w' = perimeterPos (z - ρ) (z + ρ) w + 1 ∧
          perimeterPos (z - ρ) (z + ρ) a ≤ perimeterPos (z - ρ) (z + ρ) w ∧
          perimeterPos (z - ρ) (z + ρ) w' ≤ 7 * ρ ∧ e = s(w, w') := by
  have hl : (![z 0 - ρ, z 1] : LatticeSite 2) ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) := by
    refine mem_boxBoundary_two_iff.2 ⟨?_, Or.inl ?_⟩ <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    omega
  have hpl : perimeterPos (z - ρ) (z + ρ) ![z 0 - ρ, z 1] = 7 * ρ := by
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    split_ifs <;> omega
  obtain ⟨p₁, hp₁s, hp₁e⟩ := exists_walk_row (z 1) (a := z 0 - ρ) (b := z 0) (by omega)
  obtain ⟨p₂, hp₂s, hp₂e⟩ := exists_walk_arc (lo := z - ρ) (hi := z + ρ)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega) ha hl (by omega)
  refine ⟨(p₁.copy (eq_vec_two z).symm rfl).append p₂.reverse, fun v hv => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact Or.inl (hp₁s v hv)
    · obtain ⟨h₁, h₂, h₃⟩ := hp₂s v hv
      exact Or.inr ⟨h₁, h₂, by omega⟩
  · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
      SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact Or.inl (hp₁e e he)
    · obtain ⟨w, w', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp₂e e he
      exact Or.inr ⟨w, w', h₁, h₂, h₃, h₄, by omega, h₆⟩

/-- **The open route upwards.** From `z` up its column to the top side of `B_ρ(z)`, then along the
boundary of `B_ρ(z)` to `a`, clockwise or counterclockwise. -/
theorem exists_walk_up (hρ : 1 ≤ ρ) {a : LatticeSite 2}
    (ha : a ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ)) :
    ∃ W : (zdGraph 2).Walk z a,
      (∀ v ∈ W.support, (v 0 = z 0 ∧ z 1 ≤ v 1 ∧ v 1 ≤ z 1 + ρ) ∨
        (v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          ((5 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) v ∧
            perimeterPos (z - ρ) (z + ρ) v ≤ perimeterPos (z - ρ) (z + ρ) a) ∨
          (perimeterPos (z - ρ) (z + ρ) a ≤ perimeterPos (z - ρ) (z + ρ) v ∧
            perimeterPos (z - ρ) (z + ρ) v ≤ 5 * ρ)))) ∧
      ∀ e ∈ W.edges, (∃ t : ℤ, z 1 ≤ t ∧ t + 1 ≤ z 1 + ρ ∧ e = s(![z 0, t], ![z 0, t + 1])) ∨
        ∃ w w', w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
          perimeterPos (z - ρ) (z + ρ) w' = perimeterPos (z - ρ) (z + ρ) w + 1 ∧
          ((5 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) w ∧
            perimeterPos (z - ρ) (z + ρ) w' ≤ perimeterPos (z - ρ) (z + ρ) a) ∨
          (perimeterPos (z - ρ) (z + ρ) a ≤ perimeterPos (z - ρ) (z + ρ) w ∧
            perimeterPos (z - ρ) (z + ρ) w' ≤ 5 * ρ)) ∧ e = s(w, w') := by
  have ht : (![z 0, z 1 + ρ] : LatticeSite 2) ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) := by
    refine mem_boxBoundary_two_iff.2 ⟨?_, Or.inr (Or.inr (Or.inr ?_))⟩ <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    omega
  have hpt : perimeterPos (z - ρ) (z + ρ) ![z 0, z 1 + ρ] = 5 * ρ := by
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    split_ifs <;> omega
  have h₀ : (z - (ρ : LatticeSite 2)) 0 < (z + ρ) 0 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega
  have h₁ : (z - (ρ : LatticeSite 2)) 1 < (z + ρ) 1 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega
  obtain ⟨p₁, hp₁s, -, -, hp₁e⟩ := exists_walk_column (z 0) (a := z 1) (b := z 1 + ρ) (by omega)
  -- the arc along the boundary, in the right direction
  obtain ⟨p₂, hp₂s, hp₂e⟩ : ∃ p₂ : (zdGraph 2).Walk ![z 0, z 1 + ρ] a,
      (∀ v ∈ p₂.support, v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
        ((5 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) v ∧
          perimeterPos (z - ρ) (z + ρ) v ≤ perimeterPos (z - ρ) (z + ρ) a) ∨
        (perimeterPos (z - ρ) (z + ρ) a ≤ perimeterPos (z - ρ) (z + ρ) v ∧
          perimeterPos (z - ρ) (z + ρ) v ≤ 5 * ρ))) ∧
      ∀ e ∈ p₂.edges, ∃ w w', w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
        w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
        perimeterPos (z - ρ) (z + ρ) w' = perimeterPos (z - ρ) (z + ρ) w + 1 ∧
        ((5 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) w ∧
          perimeterPos (z - ρ) (z + ρ) w' ≤ perimeterPos (z - ρ) (z + ρ) a) ∨
        (perimeterPos (z - ρ) (z + ρ) a ≤ perimeterPos (z - ρ) (z + ρ) w ∧
          perimeterPos (z - ρ) (z + ρ) w' ≤ 5 * ρ)) ∧ e = s(w, w') := by
    by_cases hpa : 5 * (ρ : ℤ) ≤ perimeterPos (z - ρ) (z + ρ) a
    · obtain ⟨q, hqs, hqe⟩ := exists_walk_arc h₀ h₁ ht ha (by omega)
      refine ⟨q, fun v hv => ?_, fun e he => ?_⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hqs v hv
        exact ⟨h₁, Or.inl ⟨by omega, h₃⟩⟩
      · obtain ⟨w, w', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hqe e he
        exact ⟨w, w', h₁, h₂, h₃, Or.inl ⟨by omega, h₅⟩, h₆⟩
    · obtain ⟨q, hqs, hqe⟩ := exists_walk_arc h₀ h₁ ha ht (by omega)
      refine ⟨q.reverse, fun v hv => ?_, fun e he => ?_⟩
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
        obtain ⟨h₁, h₂, h₃⟩ := hqs v hv
        exact ⟨h₁, Or.inr ⟨h₂, by omega⟩⟩
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        obtain ⟨w, w', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hqe e he
        exact ⟨w, w', h₁, h₂, h₃, Or.inr ⟨h₄, by omega⟩, h₆⟩
  refine ⟨(p₁.reverse.copy (eq_vec_two z).symm rfl).append p₂, fun v hv => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact Or.inl (hp₁s v hv)
    · exact Or.inr (hp₂s v hv)
  · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy,
      SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact Or.inl (hp₁e e he)
    · exact Or.inr (hp₂e e he)

/-- **The dual route to the right.** From the face `(z₀, z₁)` along the bottom row of faces to the
face `(z₀ + ρ, z₁)` of the ring of faces around `B_ρ(z)`, then counterclockwise along the ring to
`f`. -/
theorem exists_dualWalk_right (hρ : 1 ≤ ρ) {f : LatticeSite 2}
    (hf : f ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ))
    (hf3 : 3 * (ρ : ℤ) + 2 ≤ perimeterPos (z - ρ - 1) (z + ρ) f) :
    ∃ W : (zdGraph 2).Walk ![z 0, z 1] f,
      (∀ v ∈ W.support, (v 1 = z 1 ∧ z 0 ≤ v 0 ∧ v 0 ≤ z 0 + ρ) ∨
        (v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          3 * (ρ : ℤ) + 2 ≤ perimeterPos (z - ρ - 1) (z + ρ) v ∧
          perimeterPos (z - ρ - 1) (z + ρ) v ≤ perimeterPos (z - ρ - 1) (z + ρ) f)) ∧
      ∀ e ∈ W.edges,
        (∃ t : ℤ, z 0 ≤ t ∧ t + 1 ≤ z 0 + ρ ∧ e = s(![t, z 1], ![t + 1, z 1])) ∨
        ∃ g g', g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          g' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          perimeterPos (z - ρ - 1) (z + ρ) g' = perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
          3 * (ρ : ℤ) + 2 ≤ perimeterPos (z - ρ - 1) (z + ρ) g ∧
          perimeterPos (z - ρ - 1) (z + ρ) g' ≤ perimeterPos (z - ρ - 1) (z + ρ) f ∧
          e = s(g, g') := by
  have hr : (![z 0 + ρ, z 1] : LatticeSite 2) ∈
      boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) := by
    refine mem_boxBoundary_two_iff.2 ⟨?_, Or.inr (Or.inl ?_)⟩ <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hpr : perimeterPos (z - ρ - 1) (z + ρ) ![z 0 + ρ, z 1] = 3 * ρ + 2 := by
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> omega
  obtain ⟨p₁, hp₁s, hp₁e⟩ := exists_walk_row (z 1) (a := z 0) (b := z 0 + ρ) (by omega)
  obtain ⟨p₂, hp₂s, hp₂e⟩ := exists_walk_arc (lo := z - ρ - 1) (hi := z + ρ)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]; omega)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]; omega) hr hf
    (by omega)
  refine ⟨p₁.reverse.append p₂, fun v hv => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact Or.inl (hp₁s v hv)
    · obtain ⟨h₁, h₂, h₃⟩ := hp₂s v hv
      exact Or.inr ⟨h₁, by omega, h₃⟩
  · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append,
      List.mem_reverse] at he
    rcases he with he | he
    · exact Or.inl (hp₁e e he)
    · obtain ⟨g, g', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp₂e e he
      exact Or.inr ⟨g, g', h₁, h₂, h₃, by omega, h₅, h₆⟩

/-- **The dual route to the left.** From the face `(z₀ - 1, z₁)` along the bottom row of faces to
the face `(z₀ - ρ - 1, z₁)` of the ring of faces around `B_ρ(z)`, then clockwise along the ring to
`f`. -/
theorem exists_dualWalk_left (hρ : 1 ≤ ρ) {f : LatticeSite 2}
    (hf : f ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ))
    (hf7 : perimeterPos (z - ρ - 1) (z + ρ) f ≤ 7 * ρ + 3) :
    ∃ W : (zdGraph 2).Walk ![z 0 - 1, z 1] f,
      (∀ v ∈ W.support, (v 1 = z 1 ∧ z 0 - ρ - 1 ≤ v 0 ∧ v 0 ≤ z 0 - 1) ∨
        (v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          perimeterPos (z - ρ - 1) (z + ρ) f ≤ perimeterPos (z - ρ - 1) (z + ρ) v ∧
          perimeterPos (z - ρ - 1) (z + ρ) v ≤ 7 * ρ + 3)) ∧
      ∀ e ∈ W.edges,
        (∃ t : ℤ, z 0 - ρ - 1 ≤ t ∧ t + 1 ≤ z 0 - 1 ∧ e = s(![t, z 1], ![t + 1, z 1])) ∨
        ∃ g g', g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          g' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          perimeterPos (z - ρ - 1) (z + ρ) g' = perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
          perimeterPos (z - ρ - 1) (z + ρ) f ≤ perimeterPos (z - ρ - 1) (z + ρ) g ∧
          perimeterPos (z - ρ - 1) (z + ρ) g' ≤ 7 * ρ + 3 ∧ e = s(g, g') := by
  have hl : (![z 0 - ρ - 1, z 1] : LatticeSite 2) ∈
      boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) := by
    refine mem_boxBoundary_two_iff.2 ⟨?_, Or.inl ?_⟩ <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hpl : perimeterPos (z - ρ - 1) (z + ρ) ![z 0 - ρ - 1, z 1] = 7 * ρ + 3 := by
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> omega
  obtain ⟨p₁, hp₁s, hp₁e⟩ := exists_walk_row (z 1) (a := z 0 - ρ - 1) (b := z 0 - 1) (by omega)
  obtain ⟨p₂, hp₂s, hp₂e⟩ := exists_walk_arc (lo := z - ρ - 1) (hi := z + ρ)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]; omega)
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]; omega) hf hl
    (by omega)
  refine ⟨p₁.append p₂.reverse, fun v hv => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact Or.inl (hp₁s v hv)
    · obtain ⟨h₁, h₂, h₃⟩ := hp₂s v hv
      exact Or.inr ⟨h₁, h₂, by omega⟩
  · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append,
      List.mem_reverse] at he
    rcases he with he | he
    · exact Or.inl (hp₁e e he)
    · obtain ⟨g, g', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp₂e e he
      exact Or.inr ⟨g, g', h₁, h₂, h₃, h₄, by omega, h₆⟩

/-- **The dual route through the inner faces.** From the face `(z₀, z₁)` up its column to the top
row of the faces of `B_ρ(z)`, then along the boundary of these faces to a face `h` of it above the
line. All its dual edges join two faces of `B_ρ(z)` above the line. -/
theorem exists_dualWalk_up (hρ : 2 ≤ ρ) {h : LatticeSite 2}
    (hh : h ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1)) (hh1 : z 1 ≤ h 1) :
    ∃ W : (zdGraph 2).Walk ![z 0, z 1] h,
      (∀ v ∈ W.support, (v 0 = z 0 ∧ z 1 ≤ v 1 ∧ v 1 ≤ z 1 + ρ - 1) ∨
        (v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) ∧ z 1 ≤ v 1)) ∧
      ∀ e ∈ W.edges, ∃ g g', g ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1) ∧
        g' ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1) ∧ z 1 ≤ g 1 ∧ z 1 ≤ g' 1 ∧
        e = s(g, g') := by
  have ht : (![z 0, z 1 + ρ - 1] : LatticeSite 2) ∈
      boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) := by
    refine mem_boxBoundary_two_iff.2 ⟨?_, Or.inr (Or.inr (Or.inr ?_))⟩ <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hpt : perimeterPos (z - ρ) (z + ρ - 1) ![z 0, z 1 + ρ - 1] = 5 * ρ - 3 := by
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> omega
  have hph : 3 * (ρ : ℤ) - 1 ≤ perimeterPos (z - ρ) (z + ρ - 1) h ∧
      perimeterPos (z - ρ) (z + ρ - 1) h ≤ 7 * ρ - 4 := by
    rw [mem_boxBoundary_two_iff] at hh
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hh
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
    split_ifs <;> omega
  have h₀ : (z - (ρ : LatticeSite 2)) 0 < (z + ρ - 1) 0 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]; omega
  have h₁ : (z - (ρ : LatticeSite 2)) 1 < (z + ρ - 1) 1 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]; omega
  obtain ⟨p₁, hp₁s, -, -, hp₁e⟩ :=
    exists_walk_column (z 0) (a := z 1) (b := z 1 + ρ - 1) (by omega)
  -- the arc along the boundary of the inner faces, in the right direction
  obtain ⟨p₂, hp₂s, hp₂e⟩ : ∃ p₂ : (zdGraph 2).Walk ![z 0, z 1 + ρ - 1] h,
      (∀ v ∈ p₂.support, v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) ∧
        3 * (ρ : ℤ) - 1 ≤ perimeterPos (z - ρ) (z + ρ - 1) v ∧
        perimeterPos (z - ρ) (z + ρ - 1) v ≤ 7 * ρ - 4) ∧
      ∀ e ∈ p₂.edges, ∃ w w', w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) ∧
        w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) ∧
        3 * (ρ : ℤ) - 1 ≤ perimeterPos (z - ρ) (z + ρ - 1) w ∧
        perimeterPos (z - ρ) (z + ρ - 1) w ≤ 7 * ρ - 4 ∧
        3 * (ρ : ℤ) - 1 ≤ perimeterPos (z - ρ) (z + ρ - 1) w' ∧
        perimeterPos (z - ρ) (z + ρ - 1) w' ≤ 7 * ρ - 4 ∧ e = s(w, w') := by
    by_cases hpa : 5 * (ρ : ℤ) - 3 ≤ perimeterPos (z - ρ) (z + ρ - 1) h
    · obtain ⟨q, hqs, hqe⟩ := exists_walk_arc h₀ h₁ ht hh (by omega)
      refine ⟨q, fun v hv => ?_, fun e he => ?_⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hqs v hv
        exact ⟨h₁, by omega, by omega⟩
      · obtain ⟨w, w', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hqe e he
        exact ⟨w, w', h₁, h₂, by omega, by omega, by omega, by omega, h₆⟩
    · obtain ⟨q, hqs, hqe⟩ := exists_walk_arc h₀ h₁ hh ht (by omega)
      refine ⟨q.reverse, fun v hv => ?_, fun e he => ?_⟩
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
        obtain ⟨h₁, h₂, h₃⟩ := hqs v hv
        exact ⟨h₁, by omega, by omega⟩
      · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        obtain ⟨w, w', h₁, h₂, h₃, h₄, h₅, h₆⟩ := hqe e he
        exact ⟨w, w', h₁, h₂, by omega, by omega, by omega, by omega, h₆⟩
  refine ⟨p₁.reverse.append p₂, fun v hv => ?_, fun e he => ?_⟩
  · rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact Or.inl (hp₁s v hv)
    · obtain ⟨h₁, h₂, h₃⟩ := hp₂s v hv
      exact Or.inr ⟨h₁, le_of_perimeterPos_le_of_inner h₁ h₂ h₃⟩
  · rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append,
      List.mem_reverse] at he
    rcases he with he | he
    · obtain ⟨t, ht1, ht2, rfl⟩ := hp₁e e he
      refine ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩ <;>
        simp only [mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
    · obtain ⟨w, w', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hp₂e e he
      exact ⟨w, w', h₁.1, h₂.1, le_of_perimeterPos_le_of_inner h₁ h₃ h₄,
        le_of_perimeterPos_le_of_inner h₂ h₅ h₆, h₇⟩

/-- **The exit from the inner faces to a face of the ring.** For a face `f` of the upper half of
the ring of faces around `B_ρ(z)`, and two integers `A < 2 pos f < B` (the doubled positions of the
neighbouring open arms), there is a face `h` of the boundary of the inner faces and a walk from `h`
to `f` through a face `h'` of the ring, whose dual edges are the step from `h` to `h'`, crossing an
edge of the boundary of `B_ρ(z)` at a doubled position strictly between `A` and `B`, and at most one
step along the ring, crossing an edge at a doubled position strictly between `A` and `B`. At the two
corners of the ring this needs a choice, which `hcR` and `hcL` allow. -/
theorem exists_walk_exit (hρ : 2 ≤ ρ) {f : LatticeSite 2}
    (hf : f ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ))
    (hf3 : 3 * (ρ : ℤ) + 2 ≤ perimeterPos (z - ρ - 1) (z + ρ) f)
    (hf7 : perimeterPos (z - ρ - 1) (z + ρ) f ≤ 7 * ρ + 3) {A B : ℤ}
    (hA : A < 2 * perimeterPos (z - ρ - 1) (z + ρ) f)
    (hB : 2 * perimeterPos (z - ρ - 1) (z + ρ) f < B)
    (hcR : perimeterPos (z - ρ - 1) (z + ρ) f = 4 * ρ + 2 → A ≤ 8 * ρ + 1 ∨ 8 * ρ + 7 ≤ B)
    (hcL : perimeterPos (z - ρ - 1) (z + ρ) f = 6 * ρ + 3 → A ≤ 12 * ρ + 3 ∨ 12 * ρ + 9 ≤ B) :
    ∃ (h h' : LatticeSite 2) (q : (zdGraph 2).Walk h f),
      h ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) ∧ z 1 ≤ h 1 ∧
      h' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ h' 1 ∧
      (zdGraph 2).Adj h h' ∧ A < 2 * perimeterPos (z - ρ - 1) (z + ρ) h' ∧
      2 * perimeterPos (z - ρ - 1) (z + ρ) h' < B ∧
      (∀ v ∈ q.support, v = h ∨
        (v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ v 1)) ∧
      ∀ E ∈ q.edges, E = s(h, h') ∨ ∃ g g', E = s(g, g') ∧
        g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
        g' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ g 1 ∧ z 1 ≤ g' 1 ∧
        (zdGraph 2).Adj g g' ∧
        perimeterPos (z - ρ - 1) (z + ρ) g' = perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
        A < 2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
        2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 < B := by
  -- positions of explicit faces of the ring
  have hpos : ∀ u w : ℤ, (![u, w] : LatticeSite 2) ∈ boxBoundary (z - ρ - 1 : LatticeSite 2)
      (z + ρ) → z 1 ≤ w →
      (u = z 0 + ρ → perimeterPos (z - ρ - 1) (z + ρ) ![u, w] = 3 * ρ + 2 + (w - z 1)) ∧
      (w = z 1 + ρ → u ≠ z 0 + ρ →
        perimeterPos (z - ρ - 1) (z + ρ) ![u, w] = 5 * ρ + 2 - (u - z 0)) ∧
      (u = z 0 - ρ - 1 → w ≠ z 1 + ρ →
        perimeterPos (z - ρ - 1) (z + ρ) ![u, w] = 7 * ρ + 3 - (w - z 1)) := by
    intro u w hb hw
    rw [mem_boxBoundary_two_iff] at hb
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hb
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩ <;> unfold perimeterPos <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> split_ifs <;> omega
  have hring : ∀ u w : ℤ, ((u = z 0 + ρ ∨ u = z 0 - ρ - 1) ∧ z 1 ≤ w ∧ w ≤ z 1 + ρ) ∨
      (w = z 1 + ρ ∧ z 0 - ρ - 1 ≤ u ∧ u ≤ z 0 + ρ) →
      (![u, w] : LatticeSite 2) ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) := by
    intro u w h
    rw [mem_boxBoundary_two_iff]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hinner : ∀ u w : ℤ, ((u = z 0 + ρ - 1 ∨ u = z 0 - ρ) ∧ z 1 ≤ w ∧ w ≤ z 1 + ρ - 1) ∨
      (w = z 1 + ρ - 1 ∧ z 0 - ρ ≤ u ∧ u ≤ z 0 + ρ - 1) →
      (![u, w] : LatticeSite 2) ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) := by
    intro u w h
    rw [mem_boxBoundary_two_iff]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hadj : ∀ u w u' w' : ℤ, (u = u' ∧ (w + 1 = w' ∨ w' + 1 = w)) ∨
      (w = w' ∧ (u + 1 = u' ∨ u' + 1 = u)) → (zdGraph 2).Adj ![u, w] ![u', w'] := by
    intro u w u' w' h
    rw [zdGraph_two_adj_iff]
    simpa using h
  have hadjf : ∀ u w : ℤ, (u = f 0 ∧ (w + 1 = f 1 ∨ f 1 + 1 = w)) ∨
      (w = f 1 ∧ (u + 1 = f 0 ∨ f 0 + 1 = u)) → (zdGraph 2).Adj ![u, w] f := by
    intro u w h
    rw [zdGraph_two_adj_iff]
    simpa using h
  -- the coordinates of `f`
  have hf1 := le_of_perimeterPos_le_of_face hf hf3 hf7
  have hfc := mem_boxBoundary_two_iff.1 hf
  simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hfc
  have hfe : f = ![f 0, f 1] := eq_vec_two f
  have hpf := hpos (f 0) (f 1) (hfe ▸ hf) hf1
  rw [← hfe] at hpf
  -- a single step out of the inner faces
  have one : ∀ u w : ℤ, (![u, w] : LatticeSite 2) ∈
      boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) → z 1 ≤ w →
      (zdGraph 2).Adj ![u, w] f →
      ∃ (h h' : LatticeSite 2) (q : (zdGraph 2).Walk h f),
        h ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) ∧ z 1 ≤ h 1 ∧
        h' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ h' 1 ∧
        (zdGraph 2).Adj h h' ∧ A < 2 * perimeterPos (z - ρ - 1) (z + ρ) h' ∧
        2 * perimeterPos (z - ρ - 1) (z + ρ) h' < B ∧
        (∀ v ∈ q.support, v = h ∨
          (v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ v 1)) ∧
        ∀ E ∈ q.edges, E = s(h, h') ∨ ∃ g g', E = s(g, g') ∧
          g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          g' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ g 1 ∧ z 1 ≤ g' 1 ∧
          (zdGraph 2).Adj g g' ∧
          perimeterPos (z - ρ - 1) (z + ρ) g' = perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
          A < 2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
          2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 < B := by
    intro u w hh hw hadj'
    refine ⟨![u, w], f, .cons hadj' .nil, hh, hw, hf, hf1, hadj', hA, hB, fun v hv => ?_,
      fun E hE => ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨hf, hf1⟩
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hE
      exact Or.inl hE
  -- two steps, round a corner
  have two : ∀ u w u' w' : ℤ, (![u, w] : LatticeSite 2) ∈
      boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) → z 1 ≤ w →
      (![u', w'] : LatticeSite 2) ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) →
      z 1 ≤ w' → (zdGraph 2).Adj ![u, w] ![u', w'] → (zdGraph 2).Adj ![u', w'] f →
      A < 2 * perimeterPos (z - ρ - 1) (z + ρ) ![u', w'] →
      2 * perimeterPos (z - ρ - 1) (z + ρ) ![u', w'] < B →
      (perimeterPos (z - ρ - 1) (z + ρ) f = perimeterPos (z - ρ - 1) (z + ρ) ![u', w'] + 1 ∧
        A < 2 * perimeterPos (z - ρ - 1) (z + ρ) ![u', w'] + 1 ∧
        2 * perimeterPos (z - ρ - 1) (z + ρ) ![u', w'] + 1 < B) ∨
      (perimeterPos (z - ρ - 1) (z + ρ) ![u', w'] = perimeterPos (z - ρ - 1) (z + ρ) f + 1 ∧
        A < 2 * perimeterPos (z - ρ - 1) (z + ρ) f + 1 ∧
        2 * perimeterPos (z - ρ - 1) (z + ρ) f + 1 < B) →
      ∃ (h h' : LatticeSite 2) (q : (zdGraph 2).Walk h f),
        h ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ - 1) ∧ z 1 ≤ h 1 ∧
        h' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ h' 1 ∧
        (zdGraph 2).Adj h h' ∧ A < 2 * perimeterPos (z - ρ - 1) (z + ρ) h' ∧
        2 * perimeterPos (z - ρ - 1) (z + ρ) h' < B ∧
        (∀ v ∈ q.support, v = h ∨
          (v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ v 1)) ∧
        ∀ E ∈ q.edges, E = s(h, h') ∨ ∃ g g', E = s(g, g') ∧
          g ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
          g' ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧ z 1 ≤ g 1 ∧ z 1 ≤ g' 1 ∧
          (zdGraph 2).Adj g g' ∧
          perimeterPos (z - ρ - 1) (z + ρ) g' = perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
          A < 2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 ∧
          2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 < B := by
    intro u w u' w' hh hw hh' hw' had₁ had₂ hA' hB' hst
    refine ⟨![u, w], ![u', w'], .cons had₁ (.cons had₂ .nil), hh, hw, hh', hw', had₁, hA', hB',
      fun v hv => ?_, fun E hE => ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨hh', hw'⟩
      · exact Or.inr ⟨hf, hf1⟩
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl
      · exact Or.inl rfl
      · rcases hst with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
        · exact Or.inr ⟨_, _, rfl, hh', hf, hw', hf1, had₂, h₁, h₂, h₃⟩
        · exact Or.inr ⟨_, _, Sym2.eq_swap, hf, hh', hf1, hw', had₂.symm, h₁, h₂, h₃⟩
  rcases (show (f 0 = z 0 + ρ ∧ f 1 < z 1 + ρ) ∨ (f 0 = z 0 + ρ ∧ f 1 = z 1 + ρ) ∨
      (f 1 = z 1 + ρ ∧ z 0 - ρ - 1 < f 0 ∧ f 0 < z 0 + ρ) ∨
      (f 1 = z 1 + ρ ∧ f 0 = z 0 - ρ - 1) ∨ (f 0 = z 0 - ρ - 1 ∧ f 1 < z 1 + ρ) by omega) with
    h | h | h | h | h
  · -- the right half-side
    exact one (f 0 - 1) (f 1) (hinner _ _ (by omega)) hf1 (hadjf _ _ (by omega))
  · -- the upper right corner
    have hP := hpf.1 h.1
    rcases hcR (by omega) with hc | hc
    · have hp' := (hpos (z 0 + ρ) (z 1 + ρ - 1) (hring _ _ (by omega)) (by omega)).1 rfl
      exact two (z 0 + ρ - 1) (z 1 + ρ - 1) (z 0 + ρ) (z 1 + ρ - 1) (hinner _ _ (by omega))
        (by omega) (hring _ _ (by omega)) (by omega) (hadj _ _ _ _ (by omega))
        (hadjf _ _ (by omega)) (by omega) (by omega) (Or.inl ⟨by omega, by omega,
          by omega⟩)
    · have hp' := (hpos (z 0 + ρ - 1) (z 1 + ρ) (hring _ _ (by omega)) (by omega)).2.1 rfl
        (by omega)
      exact two (z 0 + ρ - 1) (z 1 + ρ - 1) (z 0 + ρ - 1) (z 1 + ρ) (hinner _ _ (by omega))
        (by omega) (hring _ _ (by omega)) (by omega) (hadj _ _ _ _ (by omega))
        (hadjf _ _ (by omega)) (by omega) (by omega) (Or.inr ⟨by omega, by omega,
          by omega⟩)
  · -- the top side
    exact one (f 0) (f 1 - 1) (hinner _ _ (by omega)) (by omega) (hadjf _ _ (by omega))
  · -- the upper left corner
    have hP := hpf.2.1 h.1 (by omega)
    rcases hcL (by omega) with hc | hc
    · have hp' := (hpos (z 0 - ρ) (z 1 + ρ) (hring _ _ (by omega)) (by omega)).2.1 rfl
        (by omega)
      exact two (z 0 - ρ) (z 1 + ρ - 1) (z 0 - ρ) (z 1 + ρ) (hinner _ _ (by omega))
        (by omega) (hring _ _ (by omega)) (by omega) (hadj _ _ _ _ (by omega))
        (hadjf _ _ (by omega)) (by omega) (by omega) (Or.inl ⟨by omega, by omega,
          by omega⟩)
    · have hp' := (hpos (z 0 - ρ - 1) (z 1 + ρ - 1) (hring _ _ (by omega)) (by omega)).2.2 rfl
        (by omega)
      exact two (z 0 - ρ) (z 1 + ρ - 1) (z 0 - ρ - 1) (z 1 + ρ - 1) (hinner _ _ (by omega))
        (by omega) (hring _ _ (by omega)) (by omega) (hadj _ _ _ _ (by omega))
        (hadjf _ _ (by omega)) (by omega) (by omega) (Or.inr ⟨by omega, by omega,
          by omega⟩)
  · -- the left half-side
    exact one (f 0 + 1) (f 1) (hinner _ _ (by omega)) hf1 (hadjf _ _ (by omega))

end Routes

/-! ### The surgeries -/

section Surgery

variable {z : LatticeSite 2} {ρ : ℕ}

/-- **The surgery for two arms, open and dual.** For `r₀ < ρ < R` and two arms of the half-plane
from `B_{r₀}(z)`, open and dual, there is a set `S` of edges such that every configuration that
agrees with `ω` on the edges with no end in `B_ρ(z)` and with `S` on the other edges of `ℤ²` has
the two arms from `z`. The open route runs along the line to the right and counterclockwise along
the boundary of `B_ρ(z)` to the cut open arm; the dual route runs along the bottom row of faces to
the left and clockwise along the ring of faces to the cut dual arm, which starts after the open
arm. -/
theorem exists_forall_mem_halfArmEvent_two {ω : Config (LatticeSite 2)} {r₀ R : ℕ}
    (hr : r₀ < ρ) (hρ : 1 ≤ ρ) (hρR : ρ < R) (hω : ω ∈ halfArmEvent ![true, false] z r₀ R) :
    ∃ S : Set (Sym2 (LatticeSite 2)), ∀ ω' : Config (LatticeSite 2),
      (∀ e ∈ (zdGraph 2).edgeSet, (∃ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) →
        (e ∈ ω' ↔ e ∈ S)) →
      (∀ e, (∀ v ∈ e, v ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) → (e ∈ ω' ↔ e ∈ ω)) →
      ω' ∈ halfArmEvent ![true, false] z 0 R := by
  obtain ⟨x, b, s, hs, hsd, hsH, hso, -⟩ := exists_isArm_of_mem_halfArmEvent hr hρR hω
  have hBR : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆ Icc (z - R + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one hρR
  have hlt := strictMono_innerPos_of_half hρR hs hsd hsH hso (show (0 : Fin 2) < 1 by decide)
  have hIf := (hs 1).innerPos_mem_Icc_of_half hBR (hsH 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, innerPos_true, innerPos_false] at hlt hIf
  have hs0 : IsOpenArm ω z ρ (z - R) (z + R) (s 0) := hs 0
  have hs1 : IsDualArm ω z ρ (z - R) (z + R) (s 1) := hs 1
  have hn0 : ¬(s 0).Nil := hs0.not_nil hBR
  have hn1 : ¬(s 1).Nil := hs1.not_nil hBR
  have ha := hs0.start_mem_boxBoundary hn0
  have ha1 : z 1 ≤ x 0 1 := hsH 0 _ (s 0).start_mem_support
  have hab : (zdGraph 2).Adj (x 0) (s 0).snd := (s 0).adj_snd hn0
  have hb : (s 0).snd ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := hs0.isCrossing.snd_notMem hn0
  have hb1 : z 1 ≤ (s 0).snd 1 :=
    hsH 0 _ (List.mem_of_mem_tail ((s 0).snd_mem_tail_support hn0))
  have hf := hs1.start_mem_boxBoundary hn1
  obtain ⟨hpa3, hpa7, hI⟩ := perimeterPos_add_of_mem_boxBoundary hρ ha ha1 hab hb hb1
  have hDf := perimeterPos_two_nsmul_add_one z (x 1) ρ
  -- the routes
  obtain ⟨W₀, hW₀s, hW₀e⟩ := exists_walk_right hρ ha hpa3
  obtain ⟨W₁, hW₁s, hW₁e⟩ := exists_dualWalk_left hρ hf (by omega)
  refine ⟨{e | e ∈ W₀.edges ∨ e = s(x 0, (s 0).snd)}, fun ω' hin hout => ?_⟩
  have hold := forall_mem_edges_of_agree hs (fun i hi => by
    fin_cases i
    · exact Or.inr rfl
    · exact absurd hi (by decide)) hin hout
  have hL : perimeterPos (z - ρ - 1) (z + ρ) ![z 0 - ρ - 1, z 1] = 7 * ρ + 3 := by
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> omega
  have hfam : ∀ i : Fin 2, ∃ (c : LatticeSite 2) (W : (zdGraph 2).Walk c (x i)),
      c ∈ cond (![true, false] i) {z} (Icc (z - 1) z) ∧
      (∀ v ∈ W.support.tail, v ∉ cond (![true, false] i) {z} (Icc (z - 1) z)) ∧
      (∀ v ∈ W.support, v ∈ cond (![true, false] i) (Icc (z - ρ) (z + ρ))
        (Icc (z - ρ - 1) (z + ρ))) ∧
      (∀ v ∈ W.support, z 1 ≤ v 1) ∧
      ∀ e ∈ W.edges, e ∈ cond (![true, false] i) ω' (dualConfig ω') := by
    intro i
    fin_cases i
    · -- the open route
      refine ⟨z, W₀.bypass, mem_singleton z, fun v hv h =>
        W₀.bypass_isPath.ne_of_mem_tail hv (mem_singleton_iff.1 h), fun v hv => ?_,
        fun v hv => ?_, fun e he => ?_⟩
      · rcases hW₀s v (W₀.support_bypass_subset_support hv) with ⟨h1, h2, h3⟩ | ⟨hvb, -, -⟩
        · change v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)
          rw [mem_Icc_two_iff]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
          omega
        · exact hvb.1
      · rcases hW₀s v (W₀.support_bypass_subset_support hv) with ⟨h1, -, -⟩ | ⟨hvb, h3, h7⟩
        · exact h1.ge
        · exact le_of_perimeterPos_le hvb h3 (by omega)
      · have he' := W₀.edges_bypass_subset_edges he
        have hF : ∃ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
          rcases hW₀e e he' with ⟨t, ht1, ht2, rfl⟩ | ⟨w, w', hw, -, -, -, -, rfl⟩
          · refine ⟨_, Sym2.mem_mk_left _ _, ?_⟩
            rw [mem_Icc_two_iff]
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            omega
          · exact ⟨w, Sym2.mem_mk_left _ _, hw.1⟩
        exact (hin e (W₀.edges_subset_edgeSet he') hF).2 (Or.inl he')
    · -- the dual route
      refine ⟨![z 0 - 1, z 1], W₁.bypass, ?_, fun v hv hvB => ?_, fun v hv => ?_,
        fun v hv => ?_, fun E hE => ?_⟩
      · change ![z 0 - 1, z 1] ∈ Icc (z - 1) z
        rw [mem_Icc_two_iff]
        simp only [Pi.sub_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · have hne := W₁.bypass_isPath.ne_of_mem_tail hv
        change v ∈ Icc (z - 1) z at hvB
        rw [mem_Icc_two_iff] at hvB
        simp only [Pi.sub_apply, Pi.one_apply] at hvB
        rcases hW₁s v (W₁.support_bypass_subset_support (List.mem_of_mem_tail hv)) with
          ⟨h1, h2, h3⟩ | ⟨hvb, h3, h7⟩
        · exact hne (eq_vec_two_iff.2 ⟨by omega, h1⟩)
        · have hv1 := le_of_perimeterPos_le_of_face hvb (by omega) h7
          rw [mem_boxBoundary_two_iff] at hvb
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hvb
          omega
      · change v ∈ Icc (z - (ρ : LatticeSite 2) - 1) (z + ρ)
        rcases hW₁s v (W₁.support_bypass_subset_support hv) with ⟨h1, h2, h3⟩ | ⟨hvb, -, -⟩
        · rw [mem_Icc_two_iff]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
          omega
        · exact hvb.1
      · rcases hW₁s v (W₁.support_bypass_subset_support hv) with ⟨h1, -, -⟩ | ⟨hvb, h3, h7⟩
        · exact h1.ge
        · exact le_of_perimeterPos_le_of_face hvb (by omega) h7
      · have hE' := W₁.edges_bypass_subset_edges hE
        rcases hW₁e E hE' with ⟨t, ht1, ht2, rfl⟩ | ⟨g, g', hg, hg', hgg', hfg, hg'7, rfl⟩
        · -- a step along the bottom row of faces
          have hadj : (zdGraph 2).Adj ![t, z 1] ![t + 1, z 1] := W₁.edges_subset_edgeSet hE'
          refine mem_dualConfig_of_forall hadj fun p p' hpp' h₁ h₂ h₃ h₄ => ?_
          have c₁ := mem_Icc_two_iff.1 h₁
          have c₂ := mem_Icc_two_iff.1 h₂
          have c₃ := mem_Icc_two_iff.1 h₃
          have c₄ := mem_Icc_two_iff.1 h₄
          simp only [Pi.add_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            at c₁ c₂ c₃ c₄
          have hpB : p ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
            rw [mem_Icc_two_iff]
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
            omega
          have hp'B : p' ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
            rw [mem_Icc_two_iff]
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
            omega
          rw [hin _ hpp' ⟨p, Sym2.mem_mk_left _ _, hpB⟩]
          rintro (he | he)
          · rcases hW₀e _ he with ⟨t', -, -, he'⟩ | ⟨w, w', hw, hw', hww', hw3, hwa, he'⟩
            · refine not_and_of_corners hadj hpp' h₁ h₂ h₃ h₄ (y := z 1)
                (by simp only [Matrix.cons_val_one]; exact le_rfl)
                (by simp only [Matrix.cons_val_one]; exact le_rfl) ?_
              rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
            · have hpp : (p ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
                  p' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ)) := by
                rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hw, hw'⟩
                · exact ⟨hw', hw⟩
              by_cases ht : t = z 0 - ρ - 1
              · subst ht
                have hgL : (![z 0 - ρ - 1, z 1] : LatticeSite 2) ∈
                    boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) := by
                  refine mem_boxBoundary_two_iff.2 ⟨?_, Or.inl ?_⟩ <;>
                    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
                      Matrix.cons_val_zero, Matrix.cons_val_one]
                  omega
                have hwL : w ∈ Icc (![z 0 - ρ - 1, z 1] : LatticeSite 2)
                    (![z 0 - ρ - 1, z 1] + 1) ∧ w' ∈ Icc (![z 0 - ρ - 1, z 1] : LatticeSite 2)
                    (![z 0 - ρ - 1, z 1] + 1) := by
                  rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨h₁, h₂⟩
                  · exact ⟨h₂, h₁⟩
                have hc := two_mul_perimeterPos_of_corners hρ hw hw' hww' hw3 (by omega) hgL
                  hwL.1 hwL.2
                rw [hL] at hc
                omega
              · rw [mem_boxBoundary_two_iff, mem_boxBoundary_two_iff] at hpp
                simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at hpp
                omega
          · rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨rfl, -⟩
            · exact hb hp'B
            · exact hb hpB
        · -- a step along the ring of faces
          have hadj : (zdGraph 2).Adj g g' := W₁.edges_subset_edgeSet hE'
          have hg1 := le_of_perimeterPos_le_of_face hg (by omega) (by omega)
          have hg'1 := le_of_perimeterPos_le_of_face hg' (by omega) hg'7
          refine mem_dualConfig_of_forall hadj fun p p' hpp' h₁ h₂ h₃ h₄ => ?_
          have hF := mem_Icc_or_mem_Icc_of_corners (lo := z - ρ) (hi := z + ρ)
            (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
            (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
            hadj hpp' h₁ h₂ h₃ h₄ hg.1 hg'.1
          rw [hin _ hpp' (hF.elim (fun h => ⟨p, Sym2.mem_mk_left _ _, h⟩)
            fun h => ⟨p', Sym2.mem_mk_right _ _, h⟩)]
          rintro (he | he)
          · rcases hW₀e _ he with ⟨t', -, -, he'⟩ | ⟨w, w', hw, hw', -, -, -, he'⟩
            · refine not_and_of_corners hadj hpp' h₁ h₂ h₃ h₄ hg1 hg'1 ?_
              rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
            · have hin' : g ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1) ∧
                  g' ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ - 1) := by
                rw [mem_boxBoundary_two_iff] at hg hg'
                rw [mem_Icc_two_iff, mem_Icc_two_iff]
                simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hg hg' ⊢
                omega
              have := notMem_Icc_or_notMem_Icc_of_corners
                (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
                (by simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]; omega)
                hadj hpp' h₁ h₂ h₃ h₄ hin'.1 hin'.2
              rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact this.elim (fun h => h hw.1) fun h => h hw'.1
              · exact this.elim (fun h => h hw'.1) fun h => h hw.1
          · have hsum : p + p' = x 0 + (s 0).snd := by
              rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact add_comm _ _
            have hP := perimeterPos_add_of_corners hρ hg hg' hg1 hg'1 hgg' hpp' h₁ h₂ h₃ h₄
            rw [hsum] at hP
            omega
  choose c W hc hWt hWB hWH hWe using hfam
  refine mem_halfArmEvent_zero_of_routes hρR hs hsH hsd hso hold hc hWt hWB hWH hWe ?_
  intro i k hik hσ
  fin_cases i <;> fin_cases k <;> simp at hik hσ

/-- **The surgery for three arms, dual, open and dual.** As `exists_forall_mem_halfArmEvent_two`:
the open route runs up the column of `z` and along the boundary of `B_ρ(z)` to the cut open arm;
the dual routes run along the bottom row of faces, to the right and to the left, and along the ring
of faces outside `B_ρ(z)`, counterclockwise and clockwise, to the cut dual arms. -/
theorem exists_forall_mem_halfArmEvent_three {ω : Config (LatticeSite 2)} {r₀ R : ℕ}
    (hr : r₀ < ρ) (hρ : 1 ≤ ρ) (hρR : ρ < R)
    (hω : ω ∈ halfArmEvent ![false, true, false] z r₀ R) :
    ∃ S : Set (Sym2 (LatticeSite 2)), ∀ ω' : Config (LatticeSite 2),
      (∀ e ∈ (zdGraph 2).edgeSet, (∃ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) →
        (e ∈ ω' ↔ e ∈ S)) →
      (∀ e, (∀ v ∈ e, v ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) → (e ∈ ω' ↔ e ∈ ω)) →
      ω' ∈ halfArmEvent ![false, true, false] z 0 R := by
  obtain ⟨x, b, s, hs, hsd, hsH, hso, -⟩ := exists_isArm_of_mem_halfArmEvent hr hρR hω
  have hBR : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆ Icc (z - R + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one hρR
  have hmono := strictMono_innerPos_of_half hρR hs hsd hsH hso
  have h01 := hmono (show (0 : Fin 3) < 1 by decide)
  have h12 := hmono (show (1 : Fin 3) < 2 by decide)
  have hI0 := (hs 0).innerPos_mem_Icc_of_half hBR (hsH 0)
  have hI2 := (hs 2).innerPos_mem_Icc_of_half hBR (hsH 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, innerPos_true, innerPos_false] at h01 h12 hI0 hI2
  have hs0 : IsDualArm ω z ρ (z - R) (z + R) (s 0) := hs 0
  have hs1 : IsOpenArm ω z ρ (z - R) (z + R) (s 1) := hs 1
  have hs2 : IsDualArm ω z ρ (z - R) (z + R) (s 2) := hs 2
  have hf0 := hs0.start_mem_boxBoundary (hs0.not_nil hBR)
  have hf2 := hs2.start_mem_boxBoundary (hs2.not_nil hBR)
  have hn1 : ¬(s 1).Nil := hs1.not_nil hBR
  have ha := hs1.start_mem_boxBoundary hn1
  have ha1 : z 1 ≤ x 1 1 := hsH 1 _ (s 1).start_mem_support
  have hab : (zdGraph 2).Adj (x 1) (s 1).snd := (s 1).adj_snd hn1
  have hb : (s 1).snd ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := hs1.isCrossing.snd_notMem hn1
  have hb1 : z 1 ≤ (s 1).snd 1 :=
    hsH 1 _ (List.mem_of_mem_tail ((s 1).snd_mem_tail_support hn1))
  obtain ⟨hpa3, hpa7, hI⟩ := perimeterPos_add_of_mem_boxBoundary hρ ha ha1 hab hb hb1
  have hD0 := perimeterPos_two_nsmul_add_one z (x 0) ρ
  have hD2 := perimeterPos_two_nsmul_add_one z (x 2) ρ
  -- the routes
  obtain ⟨W₀, hW₀s, hW₀e⟩ := exists_dualWalk_right hρ hf0 (by omega)
  obtain ⟨W₁, hW₁s, hW₁e⟩ := exists_walk_up hρ ha
  obtain ⟨W₂, hW₂s, hW₂e⟩ := exists_dualWalk_left hρ hf2 (by omega)
  have hW₁B : ∀ e ∈ W₁.edges, ∀ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
    intro e he v hv
    rcases hW₁e e he with ⟨t, ht1, ht2, rfl⟩ | ⟨w, w', hw, hw', -, -, rfl⟩
    · rw [mem_Icc_two_iff]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact hw.1
      · exact hw'.1
  refine ⟨{e | e ∈ W₁.edges ∨ e = s(x 1, (s 1).snd)}, fun ω' hin hout => ?_⟩
  have hold := forall_mem_edges_of_agree hs (fun i hi => by
    fin_cases i
    · exact absurd hi (by decide)
    · exact Or.inr rfl
    · exact absurd hi (by decide)) hin hout
  have hSring : ∀ g : LatticeSite 2,
      perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
        (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (x 1 + (s 1).snd) ≠
          2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 →
      ∀ e ∈ {e | e ∈ W₁.edges ∨ e = s(x 1, (s 1).snd)},
        (∀ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) ∨
        ∃ a b, e = s(a, b) ∧ perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
          (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (a + b) ≠
            2 * perimeterPos (z - ρ - 1) (z + ρ) g + 1 := by
    rintro g hg e (he | rfl)
    · exact Or.inl (hW₁B e he)
    · exact Or.inr ⟨_, _, rfl, hg⟩
  -- the edges crossed by the bottom rows of faces are not opened
  have hrow : ∀ t : ℤ, z 0 - ρ ≤ t ∧ t ≤ z 0 + ρ ∧ t ≠ z 0 →
      s(![t, z 1], ![t, z 1 + 1]) ∉ {e | e ∈ W₁.edges ∨ e = s(x 1, (s 1).snd)} := by
    rintro t ⟨ht1, ht2, ht3⟩ (he | he)
    · rcases hW₁e _ he with ⟨t', -, -, he'⟩ | ⟨w, w', hw, hw', hww', hpos, he'⟩
      · rcases Sym2.eq_iff.1 he' with ⟨h, -⟩ | ⟨h, -⟩
        · exact ht3 (by simpa using congrFun h 0)
        · exact ht3 (by simpa using congrFun h 0)
      · have hw1 := mem_boxBoundary_two_iff.1 hw
        have hw'1 := mem_boxBoundary_two_iff.1 hw'
        simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at hw1 hw'1
        have hc : (w 0 = t ∧ w 1 = z 1 ∧ w' 0 = t ∧ w' 1 = z 1 + 1) ∨
            (w 0 = t ∧ w 1 = z 1 + 1 ∧ w' 0 = t ∧ w' 1 = z 1) := by
          rcases Sym2.eq_iff.1 he' with ⟨h, h'⟩ | ⟨h, h'⟩
          · left
            exact ⟨by simpa using (congrFun h 0).symm, by simpa using (congrFun h 1).symm,
              by simpa using (congrFun h' 0).symm, by simpa using (congrFun h' 1).symm⟩
          · right
            exact ⟨by simpa using (congrFun h' 0).symm, by simpa using (congrFun h' 1).symm,
              by simpa using (congrFun h 0).symm, by simpa using (congrFun h 1).symm⟩
        have hsw := perimeterPos_of_halfSide (z := z) (v := w) hρ (by omega)
        have hsw' := perimeterPos_of_halfSide (z := z) (v := w') hρ (by omega)
        rcases (show t = z 0 + ρ ∨ t = z 0 - ρ by omega) with h | h
        · rw [hsw.1 (by omega)] at hww' hpos
          rw [hsw'.1 (by omega)] at hww' hpos
          omega
        · rw [hsw.2 (by omega)] at hww' hpos
          rw [hsw'.2 (by omega)] at hww' hpos
          omega
    · rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩
      · refine hb (h ▸ ?_)
        rw [mem_Icc_two_iff]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        omega
      · refine hb (h ▸ ?_)
        rw [mem_Icc_two_iff]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        omega
  have hR0 : ∀ v : LatticeSite 2, v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) →
      v 1 = z 1 → (v 0 = z 0 + ρ ∧ perimeterPos (z - ρ - 1) (z + ρ) v = 3 * ρ + 2) ∨
        (v 0 = z 0 - ρ - 1 ∧ perimeterPos (z - ρ - 1) (z + ρ) v = 7 * ρ + 3) := by
    intro v hv hv1
    rw [mem_boxBoundary_two_iff] at hv
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hv
    unfold perimeterPos
    simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
    split_ifs <;> omega
  have hfam : ∀ i : Fin 3, ∃ (c : LatticeSite 2) (W : (zdGraph 2).Walk c (x i)),
      c ∈ cond (![false, true, false] i) {z} (Icc (z - 1) z) ∧
      (∀ v ∈ W.support.tail, v ∉ cond (![false, true, false] i) {z} (Icc (z - 1) z)) ∧
      (∀ v ∈ W.support, v ∈ cond (![false, true, false] i) (Icc (z - ρ) (z + ρ))
        (Icc (z - ρ - 1) (z + ρ))) ∧
      (∀ v ∈ W.support, z 1 ≤ v 1) ∧
      (∀ e ∈ W.edges, e ∈ cond (![false, true, false] i) ω' (dualConfig ω')) ∧
      ∀ v ∈ W.support, (i = 0 → (v 1 = z 1 ∧ z 0 ≤ v 0) ∨
          (v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
            perimeterPos (z - ρ - 1) (z + ρ) v ≤ perimeterPos (z - ρ - 1) (z + ρ) (x 0))) ∧
        (i = 2 → (v 1 = z 1 ∧ v 0 ≤ z 0 - 1) ∨
          (v ∈ boxBoundary (z - ρ - 1 : LatticeSite 2) (z + ρ) ∧
            perimeterPos (z - ρ - 1) (z + ρ) (x 2) ≤ perimeterPos (z - ρ - 1) (z + ρ) v)) := by
    intro i
    fin_cases i
    · -- the dual route to the right
      refine ⟨![z 0, z 1], W₀.bypass, ?_, fun v hv hvB => ?_, fun v hv => ?_,
        fun v hv => ?_, fun E hE => ?_, fun v hv => ⟨fun _ => ?_, fun h => absurd h (by decide)⟩⟩
      · change ![z 0, z 1] ∈ Icc (z - 1) z
        rw [mem_Icc_two_iff]
        simp only [Pi.sub_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · have hne := W₀.bypass_isPath.ne_of_mem_tail hv
        change v ∈ Icc (z - 1) z at hvB
        rw [mem_Icc_two_iff] at hvB
        simp only [Pi.sub_apply, Pi.one_apply] at hvB
        rcases hW₀s v (W₀.support_bypass_subset_support (List.mem_of_mem_tail hv)) with
          ⟨h1, h2, h3⟩ | ⟨hvb, h3, h7⟩
        · exact hne (eq_vec_two_iff.2 ⟨by omega, h1⟩)
        · have hv1 := le_of_perimeterPos_le_of_face hvb h3 (by omega)
          rw [mem_boxBoundary_two_iff] at hvb
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hvb
          omega
      · change v ∈ Icc (z - (ρ : LatticeSite 2) - 1) (z + ρ)
        rcases hW₀s v (W₀.support_bypass_subset_support hv) with ⟨h1, h2, h3⟩ | ⟨hvb, -, -⟩
        · rw [mem_Icc_two_iff]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
          omega
        · exact hvb.1
      · rcases hW₀s v (W₀.support_bypass_subset_support hv) with ⟨h1, -, -⟩ | ⟨hvb, h3, h7⟩
        · exact h1.ge
        · exact le_of_perimeterPos_le_of_face hvb h3 (by omega)
      · have hE' := W₀.edges_bypass_subset_edges hE
        rcases hW₀e E hE' with ⟨t, ht1, ht2, rfl⟩ | ⟨g, g', hg, hg', hgg', hg3, hgf, rfl⟩
        · exact mem_dualConfig_of_row_step hin (by omega) (by omega) (hrow (t + 1) ⟨by omega,
            by omega, by omega⟩)
        · exact mem_dualConfig_of_ring_step hρ hin (W₀.edges_subset_edgeSet hE') hg hg'
            (le_of_perimeterPos_le_of_face hg hg3 (by omega))
            (le_of_perimeterPos_le_of_face hg' (by omega) (by omega)) hgg'
            (hSring g (by omega))
      · rcases hW₀s v (W₀.support_bypass_subset_support hv) with ⟨h1, h2, -⟩ | ⟨hvb, -, h7⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨hvb, h7⟩
    · -- the open route upwards
      refine ⟨z, W₁.bypass, mem_singleton z, fun v hv h =>
        W₁.bypass_isPath.ne_of_mem_tail hv (mem_singleton_iff.1 h), fun v hv => ?_,
        fun v hv => ?_, fun e he => ?_, fun v _ => ⟨fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩⟩
      · rcases hW₁s v (W₁.support_bypass_subset_support hv) with ⟨h1, h2, h3⟩ | ⟨hvb, -⟩
        · change v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)
          rw [mem_Icc_two_iff]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
          omega
        · exact hvb.1
      · rcases hW₁s v (W₁.support_bypass_subset_support hv) with ⟨-, h1, -⟩ | ⟨hvb, h⟩
        · exact h1
        · rcases h with ⟨h3, h7⟩ | ⟨h3, h7⟩
          · exact le_of_perimeterPos_le hvb (by omega) (by omega)
          · exact le_of_perimeterPos_le hvb (by omega) (by omega)
      · have he' := W₁.edges_bypass_subset_edges he
        exact (hin e (W₁.edges_subset_edgeSet he') ⟨_, Sym2.out_fst_mem e,
          hW₁B e he' _ (Sym2.out_fst_mem e)⟩).2 (Or.inl he')
    · -- the dual route to the left
      refine ⟨![z 0 - 1, z 1], W₂.bypass, ?_, fun v hv hvB => ?_, fun v hv => ?_,
        fun v hv => ?_, fun E hE => ?_, fun v hv => ⟨fun h => absurd h (by decide), fun _ => ?_⟩⟩
      · change ![z 0 - 1, z 1] ∈ Icc (z - 1) z
        rw [mem_Icc_two_iff]
        simp only [Pi.sub_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · have hne := W₂.bypass_isPath.ne_of_mem_tail hv
        change v ∈ Icc (z - 1) z at hvB
        rw [mem_Icc_two_iff] at hvB
        simp only [Pi.sub_apply, Pi.one_apply] at hvB
        rcases hW₂s v (W₂.support_bypass_subset_support (List.mem_of_mem_tail hv)) with
          ⟨h1, h2, h3⟩ | ⟨hvb, h3, h7⟩
        · exact hne (eq_vec_two_iff.2 ⟨by omega, h1⟩)
        · have hv1 := le_of_perimeterPos_le_of_face hvb (by omega) h7
          rw [mem_boxBoundary_two_iff] at hvb
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hvb
          omega
      · change v ∈ Icc (z - (ρ : LatticeSite 2) - 1) (z + ρ)
        rcases hW₂s v (W₂.support_bypass_subset_support hv) with ⟨h1, h2, h3⟩ | ⟨hvb, -, -⟩
        · rw [mem_Icc_two_iff]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
          omega
        · exact hvb.1
      · rcases hW₂s v (W₂.support_bypass_subset_support hv) with ⟨h1, -, -⟩ | ⟨hvb, h3, h7⟩
        · exact h1.ge
        · exact le_of_perimeterPos_le_of_face hvb (by omega) h7
      · have hE' := W₂.edges_bypass_subset_edges hE
        rcases hW₂e E hE' with ⟨t, ht1, ht2, rfl⟩ | ⟨g, g', hg, hg', hgg', hfg, hg'7, rfl⟩
        · exact mem_dualConfig_of_row_step hin (by omega) (by omega) (hrow (t + 1) ⟨by omega,
            by omega, by omega⟩)
        · exact mem_dualConfig_of_ring_step hρ hin (W₂.edges_subset_edgeSet hE') hg hg'
            (le_of_perimeterPos_le_of_face hg (by omega) (by omega))
            (le_of_perimeterPos_le_of_face hg' (by omega) hg'7) hgg'
            (hSring g (by omega))
      · rcases hW₂s v (W₂.support_bypass_subset_support hv) with ⟨h1, -, h3⟩ | ⟨hvb, h3, -⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨hvb, h3⟩
  choose c W hc hWt hWB hWH hWe hWr using hfam
  refine mem_halfArmEvent_zero_of_routes hρR hs hsH hsd hso hold hc hWt hWB hWH hWe ?_
  -- the two dual routes share no face
  have hdisj : ∀ v, v ∈ (W 0).support → v ∉ (W 2).support := by
    intro v h0 h2
    rcases (hWr 0 v h0).1 rfl with ⟨h01, h02⟩ | ⟨hb0, hp0⟩ <;>
      rcases (hWr 2 v h2).2 rfl with ⟨h21, h22⟩ | ⟨hb2, hp2⟩
    · omega
    · rcases hR0 v hb2 h01 with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
    · rcases hR0 v hb0 h21 with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
    · omega
  intro i k hik hσ v hv hv'
  fin_cases i <;> fin_cases k
  all_goals first
    | exact absurd rfl hik
    | exact absurd hσ (by decide)
    | exact hdisj v hv hv'
    | exact hdisj v hv' hv

/-- **The surgery for three arms, open, dual and open.** As `exists_forall_mem_halfArmEvent_two`,
for `ρ ≥ 2`: the open routes run along the line to the right and to the left and along the boundary
of `B_ρ(z)`, counterclockwise and clockwise, to the cut open arms; the dual route runs up the column
of faces at `z`, along the boundary of the faces of `B_ρ(z)` and out to the cut dual arm, between
the two open arms (`exists_walk_exit`). -/
theorem exists_forall_mem_halfArmEvent_three_open {ω : Config (LatticeSite 2)} {r₀ R : ℕ}
    (hr : r₀ < ρ) (hρ : 2 ≤ ρ) (hρR : ρ < R)
    (hω : ω ∈ halfArmEvent ![true, false, true] z r₀ R) :
    ∃ S : Set (Sym2 (LatticeSite 2)), ∀ ω' : Config (LatticeSite 2),
      (∀ e ∈ (zdGraph 2).edgeSet, (∃ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) →
        (e ∈ ω' ↔ e ∈ S)) →
      (∀ e, (∀ v ∈ e, v ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ)) → (e ∈ ω' ↔ e ∈ ω)) →
      ω' ∈ halfArmEvent ![true, false, true] z 0 R := by
  have hρ1 : 1 ≤ ρ := by omega
  obtain ⟨x, b, s, hs, hsd, hsH, hso, hxs⟩ := exists_isArm_of_mem_halfArmEvent hr hρR hω
  have hBR : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆ Icc (z - R + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one hρR
  have hmono := strictMono_innerPos_of_half hρR hs hsd hsH hso
  have h01 := hmono (show (0 : Fin 3) < 1 by decide)
  have h12 := hmono (show (1 : Fin 3) < 2 by decide)
  have hI1 := (hs 1).innerPos_mem_Icc_of_half hBR (hsH 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, innerPos_true, innerPos_false] at h01 h12 hI1
  have hs0 : IsOpenArm ω z ρ (z - R) (z + R) (s 0) := hs 0
  have hs1 : IsDualArm ω z ρ (z - R) (z + R) (s 1) := hs 1
  have hs2 : IsOpenArm ω z ρ (z - R) (z + R) (s 2) := hs 2
  have hf1 := hs1.start_mem_boxBoundary (hs1.not_nil hBR)
  have hD1 := perimeterPos_two_nsmul_add_one z (x 1) ρ
  -- the two open starts
  have hn0 : ¬(s 0).Nil := hs0.not_nil hBR
  have hn2 : ¬(s 2).Nil := hs2.not_nil hBR
  have ha0 := hs0.start_mem_boxBoundary hn0
  have ha2 := hs2.start_mem_boxBoundary hn2
  have hb0 : (s 0).snd ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := hs0.isCrossing.snd_notMem hn0
  have hb2 : (s 2).snd ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := hs2.isCrossing.snd_notMem hn2
  obtain ⟨hp03, hp07, hP0⟩ := perimeterPos_add_of_mem_boxBoundary hρ1 ha0
    (hsH 0 _ (s 0).start_mem_support) ((s 0).adj_snd hn0) hb0
    (hsH 0 _ (List.mem_of_mem_tail ((s 0).snd_mem_tail_support hn0)))
  obtain ⟨hp23, hp27, hP2⟩ := perimeterPos_add_of_mem_boxBoundary hρ1 ha2
    (hsH 2 _ (s 2).start_mem_support) ((s 2).adj_snd hn2) hb2
    (hsH 2 _ (List.mem_of_mem_tail ((s 2).snd_mem_tail_support hn2)))
  have hne : perimeterPos (z - ρ) (z + ρ) (x 0) ≠ perimeterPos (z - ρ) (z + ρ) (x 2) :=
    fun h => hxs 0 2 (by decide) rfl rfl (by
      rw [perimeterPos_injOn _ _ ha0 ha2 h]
      exact (s 2).start_mem_support)
  -- the routes
  obtain ⟨W₀, hW₀s, hW₀e⟩ := exists_walk_right hρ1 ha0 hp03
  obtain ⟨W₂, hW₂s, hW₂e⟩ := exists_walk_left hρ1 ha2 hp27
  obtain ⟨h, h', q, hh, hh1, hh', hh'1, hhh', hA', hB', hqs, hqe⟩ := exists_walk_exit hρ hf1
    (by omega) (by omega) (A := perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
      (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (x 0 + (s 0).snd))
    (B := perimeterPos (2 • z - ((2 * ρ + 1 : ℕ) : LatticeSite 2))
      (2 • z + ((2 * ρ + 1 : ℕ) : LatticeSite 2)) (x 2 + (s 2).snd))
    (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
  obtain ⟨W, hWs, hWe⟩ := exists_dualWalk_up hρ hh hh1
  have hW₀B : ∀ e ∈ W₀.edges, ∀ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
    intro e he v hv
    rcases hW₀e e he with ⟨t, ht1, ht2, rfl⟩ | ⟨w, w', hw, hw', -, -, -, rfl⟩
    · rw [mem_Icc_two_iff]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact hw.1
      · exact hw'.1
  have hW₂B : ∀ e ∈ W₂.edges, ∀ v ∈ e, v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
    intro e he v hv
    rcases hW₂e e he with ⟨t, ht1, ht2, rfl⟩ | ⟨w, w', hw, hw', -, -, -, rfl⟩
    · rw [mem_Icc_two_iff]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact hw.1
      · exact hw'.1
  refine ⟨{e | e ∈ W₀.edges ∨ e ∈ W₂.edges ∨ e = s(x 0, (s 0).snd) ∨
    e = s(x 2, (s 2).snd)}, fun ω' hin hout => ?_⟩
  have hold := forall_mem_edges_of_agree hs (fun i hi => by
    fin_cases i
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hi (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))) hin hout
  have hSinner : ∀ e ∈ {e | e ∈ W₀.edges ∨ e ∈ W₂.edges ∨ e = s(x 0, (s 0).snd) ∨
      e = s(x 2, (s 2).snd)}, (∃ t : ℤ, e = s(![t, z 1], ![t + 1, z 1])) ∨
      (∃ w w', e = s(w, w') ∧ w ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
        w' ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ)) ∨
      ∃ v ∈ e, v ∉ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
    rintro e (he | he | rfl | rfl)
    · rcases hW₀e e he with ⟨t, -, -, rfl⟩ | ⟨w, w', hw, hw', -, -, -, rfl⟩
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr (Or.inl ⟨w, w', rfl, hw, hw'⟩)
    · rcases hW₂e e he with ⟨t, -, -, rfl⟩ | ⟨w, w', hw, hw', -, -, -, rfl⟩
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr (Or.inl ⟨w, w', rfl, hw, hw'⟩)
    · exact Or.inr (Or.inr ⟨_, Sym2.mem_mk_right _ _, hb0⟩)
    · exact Or.inr (Or.inr ⟨_, Sym2.mem_mk_right _ _, hb2⟩)
  have hfam : ∀ i : Fin 3, ∃ (c : LatticeSite 2) (V : (zdGraph 2).Walk c (x i)),
      c ∈ cond (![true, false, true] i) {z} (Icc (z - 1) z) ∧
      (∀ v ∈ V.support.tail, v ∉ cond (![true, false, true] i) {z} (Icc (z - 1) z)) ∧
      (∀ v ∈ V.support, v ∈ cond (![true, false, true] i) (Icc (z - ρ) (z + ρ))
        (Icc (z - ρ - 1) (z + ρ))) ∧
      (∀ v ∈ V.support, z 1 ≤ v 1) ∧
      (∀ e ∈ V.edges, e ∈ cond (![true, false, true] i) ω' (dualConfig ω')) ∧
      ∀ v ∈ V.support, (i = 0 → (v 1 = z 1 ∧ z 0 ≤ v 0 ∧ v 0 ≤ z 0 + ρ) ∨
          (v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
            perimeterPos (z - ρ) (z + ρ) v ≤ perimeterPos (z - ρ) (z + ρ) (x 0))) ∧
        (i = 2 → (v 1 = z 1 ∧ z 0 - ρ ≤ v 0 ∧ v 0 ≤ z 0) ∨
          (v ∈ boxBoundary (z - ρ : LatticeSite 2) (z + ρ) ∧
            perimeterPos (z - ρ) (z + ρ) (x 2) ≤ perimeterPos (z - ρ) (z + ρ) v)) := by
    intro i
    fin_cases i
    · -- the open route to the right
      refine ⟨z, W₀.bypass, mem_singleton z, fun v hv h =>
        W₀.bypass_isPath.ne_of_mem_tail hv (mem_singleton_iff.1 h), fun v hv => ?_,
        fun v hv => ?_, fun e he => ?_, fun v hv => ⟨fun _ => ?_, fun h => absurd h (by decide)⟩⟩
      · rcases hW₀s v (W₀.support_bypass_subset_support hv) with ⟨h1, h2, h3⟩ | ⟨hvb, -, -⟩
        · change v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)
          rw [mem_Icc_two_iff]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
          omega
        · exact hvb.1
      · rcases hW₀s v (W₀.support_bypass_subset_support hv) with ⟨h1, -, -⟩ | ⟨hvb, h3, h7⟩
        · exact h1.ge
        · exact le_of_perimeterPos_le hvb h3 (by omega)
      · have he' := W₀.edges_bypass_subset_edges he
        exact (hin e (W₀.edges_subset_edgeSet he') ⟨_, Sym2.out_fst_mem e,
          hW₀B e he' _ (Sym2.out_fst_mem e)⟩).2 (Or.inl he')
      · rcases hW₀s v (W₀.support_bypass_subset_support hv) with h | ⟨hvb, -, h7⟩
        · exact Or.inl h
        · exact Or.inr ⟨hvb, h7⟩
    · -- the dual route through the inner faces
      refine ⟨![z 0, z 1], (W.append q).bypass, ?_, fun v hv hvB => ?_, fun v hv => ?_,
        fun v hv => ?_, fun E hE => ?_, fun v _ => ⟨fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩⟩
      · change ![z 0, z 1] ∈ Icc (z - 1) z
        rw [mem_Icc_two_iff]
        simp only [Pi.sub_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · have hne' := (W.append q).bypass_isPath.ne_of_mem_tail hv
        change v ∈ Icc (z - 1) z at hvB
        rw [mem_Icc_two_iff] at hvB
        simp only [Pi.sub_apply, Pi.one_apply] at hvB
        have hv' := (W.append q).support_bypass_subset_support (List.mem_of_mem_tail hv)
        rw [SimpleGraph.Walk.mem_support_append_iff] at hv'
        rcases hv' with hv' | hv'
        · rcases hWs v hv' with ⟨h1, h2, h3⟩ | ⟨hvb, hv1⟩
          · exact hne' (eq_vec_two_iff.2 ⟨h1, by omega⟩)
          · rw [mem_boxBoundary_two_iff] at hvb
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hvb
            omega
        · rcases hqs v hv' with rfl | ⟨hvb, hv1⟩
          · rw [mem_boxBoundary_two_iff] at hh
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hh
            omega
          · rw [mem_boxBoundary_two_iff] at hvb
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at hvb
            omega
      · change v ∈ Icc (z - (ρ : LatticeSite 2) - 1) (z + ρ)
        have hv' := (W.append q).support_bypass_subset_support hv
        rw [SimpleGraph.Walk.mem_support_append_iff] at hv'
        rcases hv' with hv' | hv'
        · rcases hWs v hv' with ⟨h1, h2, h3⟩ | ⟨hvb, -⟩
          · rw [mem_Icc_two_iff]
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
            omega
          · have := hvb.1
            rw [mem_Icc_two_iff] at this ⊢
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at this ⊢
            omega
        · rcases hqs v hv' with rfl | ⟨hvb, -⟩
          · have := hh.1
            rw [mem_Icc_two_iff] at this ⊢
            simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply] at this ⊢
            omega
          · exact hvb.1
      · have hv' := (W.append q).support_bypass_subset_support hv
        rw [SimpleGraph.Walk.mem_support_append_iff] at hv'
        rcases hv' with hv' | hv'
        · rcases hWs v hv' with ⟨-, h2, -⟩ | ⟨-, hv1⟩
          · exact h2
          · exact hv1
        · rcases hqs v hv' with rfl | ⟨-, hv1⟩
          · exact hh1
          · exact hv1
      · have hE' := (W.append q).edges_bypass_subset_edges hE
        rw [SimpleGraph.Walk.edges_append, List.mem_append] at hE'
        rcases hE' with hE' | hE'
        · obtain ⟨g, g', hg, hg', hg1, hg'1, rfl⟩ := hWe E hE'
          exact mem_dualConfig_of_inner_step hρ1 hin (W.edges_subset_edgeSet hE') hg hg' hg1
            hg'1 hSinner
        · rcases hqe E hE' with rfl | ⟨g, g', rfl, hg, hg', hg1, hg'1, hadj, hgg', hAg, hgB⟩
          · -- the step out of the inner faces
            refine mem_dualConfig_of_forall hhh' fun p p' hpp' h₁ h₂ h₃ h₄ => ?_
            have hpB : ∀ u ∈ Icc h (h + 1), u ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ) := by
              intro u hu
              have := hh.1
              rw [mem_Icc_two_iff] at hu this ⊢
              simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, Pi.one_apply] at hu this ⊢
              omega
            rw [hin _ hpp' ⟨p, Sym2.mem_mk_left _ _, hpB p h₁⟩]
            have hcorner : ∀ w w', s(p, p') = s(w, w') → w ∈ Icc h' (h' + 1) ∧
                w' ∈ Icc h' (h' + 1) := by
              intro w w' hw
              rcases Sym2.eq_iff.1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨h₃, h₄⟩
              · exact ⟨h₄, h₃⟩
            rintro (he | he | he | he)
            · rcases hW₀e _ he with ⟨t, -, -, he'⟩ | ⟨w, w', hw, hw', hww', hw3, hwa, he'⟩
              · refine not_and_of_corners hhh' hpp' h₁ h₂ h₃ h₄ hh1 hh'1 ?_
                rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
              · obtain ⟨hc₁, hc₂⟩ := hcorner w w' he'
                have := two_mul_perimeterPos_of_corners hρ1 hw hw' hww' hw3 (by omega) hh' hc₁ hc₂
                omega
            · rcases hW₂e _ he with ⟨t, -, -, he'⟩ | ⟨w, w', hw, hw', hww', hw3, hwa, he'⟩
              · refine not_and_of_corners hhh' hpp' h₁ h₂ h₃ h₄ hh1 hh'1 ?_
                rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
              · obtain ⟨hc₁, hc₂⟩ := hcorner w w' he'
                have := two_mul_perimeterPos_of_corners hρ1 hw hw' hww' (by omega) hwa hh' hc₁ hc₂
                omega
            · rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩
              · exact hb0 (h ▸ hpB p' h₂)
              · exact hb0 (h ▸ hpB p h₁)
            · rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩
              · exact hb2 (h ▸ hpB p' h₂)
              · exact hb2 (h ▸ hpB p h₁)
          · -- a step along the ring
            refine mem_dualConfig_of_ring_step hρ1 hin hadj hg hg' hg1 hg'1 hgg' ?_
            rintro e (he | he | rfl | rfl)
            · exact Or.inl (hW₀B e he)
            · exact Or.inl (hW₂B e he)
            · exact Or.inr ⟨_, _, rfl, by omega⟩
            · exact Or.inr ⟨_, _, rfl, by omega⟩
    · -- the open route to the left
      refine ⟨z, W₂.bypass, mem_singleton z, fun v hv h =>
        W₂.bypass_isPath.ne_of_mem_tail hv (mem_singleton_iff.1 h), fun v hv => ?_,
        fun v hv => ?_, fun e he => ?_, fun v hv => ⟨fun h => absurd h (by decide), fun _ => ?_⟩⟩
      · rcases hW₂s v (W₂.support_bypass_subset_support hv) with ⟨h1, h2, h3⟩ | ⟨hvb, -, -⟩
        · change v ∈ Icc (z - (ρ : LatticeSite 2)) (z + ρ)
          rw [mem_Icc_two_iff]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
          omega
        · exact hvb.1
      · rcases hW₂s v (W₂.support_bypass_subset_support hv) with ⟨h1, -, -⟩ | ⟨hvb, h3, h7⟩
        · exact h1.ge
        · exact le_of_perimeterPos_le hvb (by omega) h7
      · have he' := W₂.edges_bypass_subset_edges he
        exact (hin e (W₂.edges_subset_edgeSet he') ⟨_, Sym2.out_fst_mem e,
          hW₂B e he' _ (Sym2.out_fst_mem e)⟩).2 (Or.inr (Or.inl he'))
      · rcases hW₂s v (W₂.support_bypass_subset_support hv) with h | ⟨hvb, h3, -⟩
        · exact Or.inl h
        · exact Or.inr ⟨hvb, h3⟩
  choose c V hc hVt hVB hVH hVe hVr using hfam
  refine mem_halfArmEvent_zero_of_routes hρR hs hsH hsd hso hold hc hVt hVB hVH hVe ?_
  -- the two open routes meet only at `z`
  have hdisj : ∀ v, v ≠ z → v ∈ (V 0).support → v ∉ (V 2).support := by
    intro v hvz h0 h2
    have hz : ¬(v 0 = z 0 ∧ v 1 = z 1) := fun h =>
      hvz (funext (Fin.forall_fin_two.2 ⟨h.1, h.2⟩))
    rcases (hVr 0 v h0).1 rfl with ⟨h01, h02, h03⟩ | ⟨hb0', hp0⟩ <;>
      rcases (hVr 2 v h2).2 rfl with ⟨h21, h22, h23⟩ | ⟨hb2', hp2⟩
    · omega
    · have hv := hb2'
      rw [mem_boxBoundary_two_iff] at hv
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at hv
      rw [(perimeterPos_of_halfSide (z := z) hρ1 h01.ge).1 (by omega)] at hp2
      omega
    · have hv := hb0'
      rw [mem_boxBoundary_two_iff] at hv
      simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply] at hv
      rw [(perimeterPos_of_halfSide (z := z) hρ1 h21.ge).2 (by omega)] at hp0
      omega
    · omega
  intro i k hik hσ v hv hv'
  fin_cases i <;> fin_cases k
  · exact absurd rfl hik
  · exact absurd hσ (by decide)
  · have hv0 : v ∈ (V 0).support.tail := hv
    exact hdisj v (by simpa using hVt 0 v hv0) (List.mem_of_mem_tail hv0) hv'
  · exact absurd hσ (by decide)
  · exact absurd rfl hik
  · exact absurd hσ (by decide)
  · have hv2 : v ∈ (V 2).support.tail := hv
    exact hdisj v (by simpa using hVt 2 v hv2) hv' (List.mem_of_mem_tail hv2)
  · exact absurd hσ (by decide)
  · exact absurd rfl hik

end Surgery

/-! ### Probability -/

/-- **From the surgery to the comparison of probabilities.** Let the half-plane arm event with
colours `σ` from a point have probability at least `c / R^k` at `1/2`, and let every configuration
of the event from `B_{r₀}(0)` to distance `R > ρ` be turned into one of the event from `0` by
overwriting the edges with an end in `B_ρ(0)`. Then the event from `B_{r₀}(z)` is at most a
constant times as likely as the event from `z`, for every centre and every `R > r₀`. -/
theorem exists_law_halfArmEvent_le_mul_of_forall {j : ℕ} {σ : Fin j → Bool} {r₀ ρ k : ℕ}
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ R : ℕ, 1 ≤ R →
        c / (R : ℝ) ^ k ≤ (law q).real (halfArmEvent σ 0 0 R))
    (hsurg : ∀ (ω : Config (LatticeSite 2)) (R : ℕ), ρ < R → ω ∈ halfArmEvent σ 0 r₀ R →
      ∃ S : Set (Sym2 (LatticeSite 2)), ∀ ω' : Config (LatticeSite 2),
        (∀ e ∈ (zdGraph 2).edgeSet,
          (∃ v ∈ e, v ∈ Icc ((0 : LatticeSite 2) - ρ) (0 + ρ)) → (e ∈ ω' ↔ e ∈ S)) →
        (∀ e, (∀ v ∈ e, v ∉ Icc ((0 : LatticeSite 2) - ρ) (0 + ρ)) → (e ∈ ω' ↔ e ∈ ω)) →
        ω' ∈ halfArmEvent σ 0 0 R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), r₀ < R →
        law q (halfArmEvent σ z r₀ R) ≤ C * law q (halfArmEvent σ z 0 R) := by
  classical
  set F := (finite_setOf_mem_edgeSet_exists_mem_Icc ((0 : LatticeSite 2) - ρ) (0 + ρ)).toFinset
    with hFdef
  have hF : ∀ e, e ∈ F ↔ e ∈ (zdGraph 2).edgeSet ∧
      ∃ v ∈ e, v ∈ Icc ((0 : LatticeSite 2) - ρ) (0 + ρ) := fun e => by
    rw [hFdef, Set.Finite.mem_toFinset]
    rfl
  refine ⟨2 ^ F.card * 2 ^ F.card + ENNReal.ofReal ((ρ : ℝ) ^ k / c), by
    simp [ENNReal.mul_eq_top, ENNReal.pow_eq_top_iff], fun q hq z R hR => ?_⟩
  rw [law_halfArmEvent_eq_law_halfArmEvent_zero hq σ z r₀ R,
    law_halfArmEvent_eq_law_halfArmEvent_zero hq σ z 0 R]
  by_cases hρR : ρ < R
  · calc law q (halfArmEvent σ 0 r₀ R)
        ≤ 2 ^ F.card * 2 ^ F.card * law q (halfArmEvent σ 0 0 R) := by
          refine law_le_of_forall_exists_overwrite (fun e he => hq e ((hF e).1 he).1)
            (measurableSet_halfArmEvent _ _ _ _) fun ω hω => ?_
          obtain ⟨S, hS⟩ := hsurg ω R hρR hω
          refine ⟨F.filter (· ∈ S), Finset.mem_powerset.2 (Finset.filter_subset _ _),
            hS _ (fun e he hev => ?_) fun e hev => ?_⟩
          · have heF : e ∈ F := (hF e).2 ⟨he, hev⟩
            simp [heF]
          · have heF : e ∉ F := fun h => by
              obtain ⟨v, hv, hvB⟩ := ((hF e).1 h).2
              exact hev v hv hvB
            simp [heF]
      _ ≤ (2 ^ F.card * 2 ^ F.card + ENNReal.ofReal ((ρ : ℝ) ^ k / c)) *
          law q (halfArmEvent σ 0 0 R) := by gcongr; exact le_self_add
  · have hR1 : 1 ≤ R := by omega
    have hRρ : (R : ℝ) ≤ ρ := by exact_mod_cast (show R ≤ ρ by omega)
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hlow' : ENNReal.ofReal (c / (R : ℝ) ^ k) ≤ law q (halfArmEvent σ 0 0 R) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (law q) (halfArmEvent σ 0 0 R))]
      exact ENNReal.ofReal_le_ofReal (hlow q hq R hR1)
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((ρ : ℝ) ^ k / c) * ENNReal.ofReal (c / (R : ℝ) ^ k) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_div_comm, mul_comm c, ← div_mul_div_comm, div_self hc.ne', mul_one,
        le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hRpos.le hRρ k
    calc law q (halfArmEvent σ 0 r₀ R) ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal ((ρ : ℝ) ^ k / c) * ENNReal.ofReal (c / (R : ℝ) ^ k) := h1
      _ ≤ ENNReal.ofReal ((ρ : ℝ) ^ k / c) * law q (halfArmEvent σ 0 0 R) := by gcongr
      _ ≤ (2 ^ F.card * 2 ^ F.card + ENNReal.ofReal ((ρ : ℝ) ^ k / c)) *
          law q (halfArmEvent σ 0 0 R) := by gcongr; exact le_add_self

/-! ### Main results -/

/-- **Two arms from a box and from a point** (Nolin, Section 4.5). At `1/2`, for every `r₀` there
is `C < ∞` such that for every `R > r₀` and every centre `z`, an open arm and, counterclockwise
after it, a dual arm in the upper half-plane through `z` from `B_{r₀}(z)` to the boundary of
`B_R(z)` are at most `C` times as likely as such arms from `z`. -/
theorem exists_law_halfArmEvent_two_le_mul_law_halfArmEvent_zero (r₀ : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), r₀ < R →
        law q (halfArmEvent ![true, false] z r₀ R) ≤
          C * law q (halfArmEvent ![true, false] z 0 R) := by
  obtain ⟨c, C, hc, -, h⟩ := exists_halfArmEvent_two_bounds
  exact exists_law_halfArmEvent_le_mul_of_forall (ρ := r₀ + 1) (k := 1) hc
    (fun q hq R hR => by rw [pow_one]; exact (h q hq R hR).1)
    fun ω R hρR hω => exists_forall_mem_halfArmEvent_two (Nat.lt_succ_self r₀)
      (Nat.succ_pos r₀) hρR hω

/-- **Three arms from a box and from a point, dual–open–dual** (Nolin, Section 4.5). At `1/2`, for
every `r₀` there is `C < ∞` such that for every `R > r₀` and every centre `z`, a dual arm,
counterclockwise after it an open arm and after that a dual arm in the upper half-plane through `z`
from `B_{r₀}(z)` to the boundary of `B_R(z)` are at most `C` times as likely as such arms from
`z`. -/
theorem exists_law_halfArmEvent_three_le_mul_law_halfArmEvent_zero (r₀ : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), r₀ < R →
        law q (halfArmEvent ![false, true, false] z r₀ R) ≤
          C * law q (halfArmEvent ![false, true, false] z 0 R) := by
  obtain ⟨c, C, hc, -, h⟩ := exists_halfArmEvent_three_bounds
  exact exists_law_halfArmEvent_le_mul_of_forall (ρ := r₀ + 1) (k := 2) hc
    (fun q hq R hR => (h q hq R hR).1)
    fun ω R hρR hω => exists_forall_mem_halfArmEvent_three (Nat.lt_succ_self r₀)
      (Nat.succ_pos r₀) hρR hω

/-- **Three arms from a box and from a point, open–dual–open** (Nolin, Section 4.5). At `1/2`, for
every `r₀` there is `C < ∞` such that for every `R > r₀` and every centre `z`, an open arm,
counterclockwise after it a dual arm and after that an open arm in the upper half-plane through `z`
from `B_{r₀}(z)` to the boundary of `B_R(z)` are at most `C` times as likely as such arms from
`z`. -/
theorem exists_law_halfArmEvent_three_open_le_mul_law_halfArmEvent_zero (r₀ : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), r₀ < R →
        law q (halfArmEvent ![true, false, true] z r₀ R) ≤
          C * law q (halfArmEvent ![true, false, true] z 0 R) := by
  obtain ⟨c, C, hc, -, h⟩ := exists_halfArmEvent_open_dual_open_bounds
  exact exists_law_halfArmEvent_le_mul_of_forall (ρ := r₀ + 2) (k := 2) hc
    (fun q hq R hR => (h q hq R hR).1)
    fun ω R hρR hω => exists_forall_mem_halfArmEvent_three_open (by omega) (by omega) hρR hω

end PercLib.Models.Planar
