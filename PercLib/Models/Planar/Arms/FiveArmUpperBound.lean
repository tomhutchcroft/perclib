/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-05. No upstream proof is copied.
Mathematical reference: W. Werner, Lectures on two-dimensional critical percolation,
arXiv:0710.0856, first exercise sheet; H. Kesten, V. Sidoravicius, Y. Zhang, Almost all words
are seen in critical site percolation on the triangular lattice, Electron. J. Probab. 3 (1998),
for the five-arm exponent.
-/
module

public import PercLib.Models.Planar.Arms.FiveArmCounting
public import PercLib.Models.Planar.Arms.FiveArmPairs
public import PercLib.Models.Planar.Arms.FiveArmSubfamilies

/-!
# The five-arm exponent at one half: upper bound

At `1/2`, the probability `π₅(R)` that the origin has five disjoint arms to distance `R`, with
colours `(open, dual, open, open, dual)` (`![true, false, true, true, false]`) in
counterclockwise order, is at most `C / R²` (Werner's count).

* **The count.** In the box `Λ = [-(3s + 3), 3s + 3]²`, call a point `x` of `B_s(0)` a five-arm
  point when it has the five arms to the boundary of `Λ`. For a configuration with `m` five-arm
  points, the first faces of their dual arms `1` and `4` touch dual clusters of `Λ`, and two
  five-arm points never touch the same ordered pair of clusters
  (`eq_of_isArm_five_of_mem_localConn`); so at least `⌊√m⌋` of these faces are pairwise not
  dual-joined in `Λ`. Each of them lies in `B_{s+1}(0)` and is dual-joined in `Λ` to the last
  face of its arm, at sup-norm at least `3 (s + 1)`; so the dual configuration has `⌊√m⌋`
  disjoint occurrences of the event that `B_{s+1}(0)` is joined to sup-norm `3 (s + 1)`. By
  self-duality, BK and a dual circuit (`sum_law_le_sum_pow_of_forall_dualConfig_mem_foldl`,
  `exists_law_setOf_exists_inter_mem_localConn_le_one_sub`), the expected number of five-arm
  points of `B_s(0)` is at most `2 β⁻²`, uniformly in `s`.
* **From the count to `π₅`.** For `R ≥ 4s + 3` the five arms of `x ∈ B_s(0)` to distance `R`
  give five arms to the boundary of `Λ`; by translation invariance,
  `(2s + 1)² π₅(R) ≤ 2 β⁻²`. Taking `s = ⌊(R - 3) / 4⌋` gives `R² π₅(R) ≤ C`.
* **Six alternating arms.** Six arms of colours `(open, dual, open, dual, open, dual)` contain five
  arms of colours `(open, dual, open, open, dual)` (`multiArmEvent_six_subset_multiArmEvent_five`),
  so the probability `π₆(R)` of six alternating arms is also at most `C / R²`.

## Main results

* `exists_sum_law_multiArmEventTo_five_le`: the expected number of five-arm points of `B_s(0)`
  in the box `[-(3s + 3), 3s + 3]²` is bounded uniformly in `s`.
* `exists_mul_sq_law_multiArmEvent_five_le`: `R² π₅(R) ≤ C`.
* `exists_law_multiArmEvent_five_le_div_sq`: `π₅(R) ≤ C / R²` at every point, in real form.
* `exists_mul_sq_law_multiArmEvent_six_le`, `exists_law_multiArmEvent_six_le_div_sq`: the same
  bounds for six alternating arms.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site PercLib.Probability
open scoped ENNReal

namespace PercLib.Models.Planar

/-- **The count of five-arm points.** There is `C < ∞` such that, for every profile equal to
`1/2` on the edges of `ℤ²` and every `s`, the expected number of points `x` of `B_s(0)` with five
disjoint arms of colours `(open, dual, open, open, dual)` in counterclockwise order from `x` to
the boundary of the box `[-(3s + 3), 3s + 3]²` is at most `C`. -/
theorem exists_sum_law_multiArmEventTo_five_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ s : ℕ,
        ∑ x ∈ Finset.Icc (-(s : LatticeSite 2)) s,
          law q (multiArmEventTo ![true, false, true, true, false] x 0
            (-((3 * s + 3 : ℕ) : LatticeSite 2)) ((3 * s + 3 : ℕ) : LatticeSite 2)
            (fun _ => univ) fun _ => univ) ≤ C := by
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_law_setOf_exists_inter_mem_localConn_le_one_sub
  refine ⟨2 * β⁻¹ ^ 2, ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hβ0)), fun q hq s => ?_⟩
  set hi : LatticeSite 2 := ((3 * s + 3 : ℕ) : LatticeSite 2) with hhi
  set lo : LatticeSite 2 := -hi with hlo
  have hhi' : ∀ i, hi i = 3 * (s : ℤ) + 3 := fun i => by
    rw [hhi, Pi.natCast_apply]
    push_cast
    ring
  have hlo' : ∀ i, lo i = -(3 * (s : ℤ) + 3) := fun i => by
    rw [hlo, Pi.neg_apply, hhi']
  -- the event that `B_{s+1}(0)` is joined to sup-norm `3 (s + 1)`
  set Cs := {η : Config (LatticeSite 2) | ∃ u v : LatticeSite 2,
      (|u 0| ≤ ((s + 1 : ℕ) : ℤ) ∧ |u 1| ≤ ((s + 1 : ℕ) : ℤ)) ∧
        (3 * ((s + 1 : ℕ) : ℤ) ≤ |v 0| ∨ 3 * ((s + 1 : ℕ) : ℤ) ≤ |v 1|) ∧
        η ∩ (zdGraph 2).edgeSet ∈ localConn univ u v}
  have hCup : IsUpperSet Cs := isUpperSet_setOf_exists_pred_inter_mem_localConn _ _ _ _
  have hCL : ∀ ω, ω ∩ (zdGraph 2).edgeSet ∈ Cs ↔ ω ∈ Cs :=
    inter_mem_setOf_exists_pred_inter_mem_localConn_iff _ _ _ _
  have hlam : law q Cs ≤ 1 - β := hβ q hq (s + 1) (by omega) univ
  refine (sum_law_le_sum_pow_of_forall_dualConfig_mem_foldl hq hCup hCL _ _
    (fun x _ => measurableSet_multiArmEventTo _ _ _ _ _ _ _) Nat.sqrt
    fun ω T hT _ hTF => ?_).trans (ENNReal.sum_range_pow_sqrt_succ_le hβ1 hlam _)
  -- the dual configuration crossing edges of the box, and dual-joinedness in the box
  set D := dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧ ∀ v ∈ e, v ∈ Icc lo hi}
  set H := Icc (lo - 1) hi
  have hTs : ∀ x ∈ T, -(s : ℤ) ≤ x 0 ∧ x 0 ≤ s ∧ -(s : ℤ) ≤ x 1 ∧ x 1 ≤ s := fun x hx => by
    have h := Finset.mem_Icc.1 (hT hx)
    have h0 := h.1 0
    have h1 := h.1 1
    have h2 := h.2 0
    have h3 := h.2 1
    simp only [Pi.neg_apply, Pi.natCast_apply] at h0 h1 h2 h3
    omega
  -- a dual arm from a point of `T`: its first face is in `B_{s+1}(0)` and is dual-joined in the
  -- box to itself and to its last face, at sup-norm at least `3 (s + 1)`
  have key : ∀ x ∈ T, ∀ {c d : LatticeSite 2} {δ : (zdGraph 2).Walk c d},
      IsDualArm ω x 0 lo hi δ → D ∈ localConn H c c ∧
        (|c 0| ≤ ((s + 1 : ℕ) : ℤ) ∧ |c 1| ≤ ((s + 1 : ℕ) : ℤ)) ∧
        ∃ v : LatticeSite 2, (3 * ((s + 1 : ℕ) : ℤ) ≤ |v 0| ∨ 3 * ((s + 1 : ℕ) : ℤ) ≤ |v 1|) ∧
          D ∈ localConn H c v := by
    intro x hx c d δ hδ
    have hxs := hTs x hx
    have hxI : x ∈ Icc (lo + 1) (hi - 1) := by
      rw [mem_Icc_two_iff]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, hlo', hhi']
      omega
    have hB : Icc (x - ((0 : ℕ) : LatticeSite 2)) (x + ((0 : ℕ) : LatticeSite 2)) ⊆
        Icc (lo + 1) (hi - 1) := by
      simpa using hxI
    have hn := hδ.not_nil hB
    have hc : c ∈ Icc (x - 1) x := by simpa using hδ.isCrossing.start_mem
    have hcv := hδ.mem_localConn hn δ.end_mem_support
    have hd := hδ.isCrossing.end_notMem
    rw [mem_Icc_two_iff] at hc hd
    simp only [Pi.sub_apply, Pi.one_apply, hlo', hhi'] at hc hd
    refine ⟨hδ.mem_localConn hn δ.start_mem_support, ⟨?_, ?_⟩, d, ?_, hcv⟩
    · rw [abs_le]
      omega
    · rw [abs_le]
      omega
    · rw [le_abs, le_abs]
      omega
  -- arms of the points of `T`
  simp only [multiArmEventTo, mem_ofPred_eq] at hTF
  choose! a ha using hTF
  obtain ⟨U, hUT, hUd, hUc⟩ := Finset.exists_pairwise_not_rel_card_eq_sqrt_of_forall_eq
    (fun u v => D ∈ localConn H u v) (fun u v h => by rwa [localConn_comm])
    (fun u v w h₁ h₂ => localConn_trans h₁ h₂) T (fun x => a x 1) (fun x => a x 4)
    (fun x hx => by
      obtain ⟨b, γ, hγ, -, -, -⟩ := ha x hx
      have h1 : IsDualArm ω x 0 lo hi (γ 1) := hγ 1
      have h4 : IsDualArm ω x 0 lo hi (γ 4) := hγ 4
      exact ⟨(key x hx h1).1, (key x hx h4).1⟩)
    (fun x hx y hy h₁ h₄ => by
      obtain ⟨b, γ, hγ, hd, -, ho⟩ := ha x hx
      obtain ⟨b', γ', hγ', hd', -, ho'⟩ := ha y hy
      exact eq_of_isArm_five_of_mem_localConn hγ hd ho hγ' hd' ho' h₁ h₄)
  -- the faces of `U` give disjoint occurrences for `D`
  have hDE : D ∩ (zdGraph 2).edgeSet = D :=
    inter_eq_left.2 (inter_subset_left.trans (dualConfig_subset_edgeSet ω))
  have hface : ∀ u ∈ U, D ∈ localConn H u u ∧
      (|u 0| ≤ ((s + 1 : ℕ) : ℤ) ∧ |u 1| ≤ ((s + 1 : ℕ) : ℤ)) ∧
      ∃ v : LatticeSite 2, (3 * ((s + 1 : ℕ) : ℤ) ≤ |v 0| ∨ 3 * ((s + 1 : ℕ) : ℤ) ≤ |v 1|) ∧
        D ∈ localConn H u v := by
    intro u hu
    rcases hUT (Finset.mem_coe.2 hu) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨b, γ, hγ, -, -, -⟩ := ha x hx
      have h1 : IsDualArm ω x 0 lo hi (γ 1) := hγ 1
      exact key x hx h1
    · obtain ⟨b, γ, hγ, -, -, -⟩ := ha x hx
      have h4 : IsDualArm ω x 0 lo hi (γ 4) := hγ 4
      exact key x hx h4
  have hmem : D ∈ (List.replicate U.card Cs).foldl disjointOccurrence univ := by
    refine mem_foldl_of_pairwise_notMem_localConn (H := H) (s := s + 1) U id
      (fun u hu => (hface u hu).2.1) (fun u hu => ?_) fun u hu v hv huv => ?_
    · obtain ⟨v, hv, h⟩ := (hface u hu).2.2
      exact ⟨v, hv, by rwa [hDE]⟩
    · rw [hDE]
      exact hUd u hu v hv huv
  rw [hUc] at hmem
  exact isUpperSet_foldl_disjointOccurrence (fun B hB => (List.eq_of_mem_replicate hB) ▸ hCup)
    isUpperSet_univ inter_subset_left hmem

/-- **Five arms at one half, upper bound** (Werner's count). There is `C < ∞` such that
`R² π₅(R) ≤ C` for every profile equal to `1/2` on the edges of `ℤ²`, where `π₅(R)` is the
probability of five disjoint arms of colours `(open, dual, open, open, dual)` in counterclockwise
order from the origin to the boundary of `B_R(0)`. -/
theorem exists_mul_sq_law_multiArmEvent_five_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ R : ℕ,
        (R : ℝ≥0∞) ^ 2 * law q (multiArmEvent ![true, false, true, true, false] 0 0 R) ≤ C := by
  obtain ⟨C, hC, hcount⟩ := exists_sum_law_multiArmEventTo_five_le
  refine ⟨36 * C + 4, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC,
    ENNReal.ofNat_ne_top⟩, fun q hq R => ?_⟩
  by_cases hR3 : R < 3
  · have hR : (R : ℝ≥0∞) ^ 2 ≤ 4 := by
      have h : R ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact_mod_cast h.trans (by norm_num)
    calc (R : ℝ≥0∞) ^ 2 * law q (multiArmEvent ![true, false, true, true, false] 0 0 R)
        ≤ 4 * 1 := mul_le_mul' hR prob_le_one
      _ ≤ 36 * C + 4 := by rw [mul_one]; exact le_add_self
  set s := (R - 3) / 4 with hs
  -- five arms to distance `R` from a point of `B_s(0)` give five arms to the boundary of the box
  have hsub : ∀ x ∈ Finset.Icc (-(s : LatticeSite 2)) s,
      multiArmEvent ![true, false, true, true, false] x 0 R ⊆
        multiArmEventTo ![true, false, true, true, false] x 0
          (-((3 * s + 3 : ℕ) : LatticeSite 2)) ((3 * s + 3 : ℕ) : LatticeSite 2)
          (fun _ => univ) fun _ => univ := by
    intro x hx
    have h := Finset.mem_Icc.1 hx
    have hxi : ∀ i, -(s : ℤ) ≤ x i ∧ x i ≤ s := fun i => by
      have h₁ := h.1 i
      have h₂ := h.2 i
      simp only [Pi.neg_apply, Pi.natCast_apply] at h₁ h₂
      exact ⟨h₁, h₂⟩
    refine multiArmEventTo_subset_of_le_of_le (fun i => ?_) (fun i => ?_) ?_
    · have := hxi i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.natCast_apply]
      push_cast
      omega
    · have := hxi i
      simp only [Pi.add_apply, Pi.natCast_apply]
      push_cast
      omega
    · have hxI : x ∈ Icc (-((3 * s + 3 : ℕ) : LatticeSite 2) + 1)
          (((3 * s + 3 : ℕ) : LatticeSite 2) - 1) := by
        have h0 := hxi 0
        have h1 := hxi 1
        rw [mem_Icc_two_iff]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.one_apply, Pi.natCast_apply]
        push_cast
        omega
      simpa using hxI
  have hcard : (Finset.Icc (-(s : LatticeSite 2)) s).card = (2 * s + 1) ^ 2 := by
    rw [Pi.card_Icc, Fin.prod_univ_two]
    simp only [Pi.neg_apply, Pi.natCast_apply, Int.card_Icc]
    rw [show ((s : ℤ) + 1 - -(s : ℤ)).toNat = 2 * s + 1 by omega]
    ring
  -- translation invariance and the count
  have hsum : ((2 * s + 1 : ℕ) : ℝ≥0∞) ^ 2 *
      law q (multiArmEvent ![true, false, true, true, false] 0 0 R) ≤ C := by
    calc ((2 * s + 1 : ℕ) : ℝ≥0∞) ^ 2 *
          law q (multiArmEvent ![true, false, true, true, false] 0 0 R)
        = ∑ x ∈ Finset.Icc (-(s : LatticeSite 2)) s,
            law q (multiArmEvent ![true, false, true, true, false] x 0 R) := by
          rw [Finset.sum_congr rfl fun x _ =>
            law_multiArmEvent_eq_law_multiArmEvent_zero hq _ x 0 R, Finset.sum_const,
            nsmul_eq_mul, hcard]
          push_cast
          ring
      _ ≤ ∑ x ∈ Finset.Icc (-(s : LatticeSite 2)) s,
            law q (multiArmEventTo ![true, false, true, true, false] x 0
              (-((3 * s + 3 : ℕ) : LatticeSite 2)) ((3 * s + 3 : ℕ) : LatticeSite 2)
              (fun _ => univ) fun _ => univ) :=
          Finset.sum_le_sum fun x hx => measure_mono (hsub x hx)
      _ ≤ C := hcount q hq s
  have hR : (R : ℝ≥0∞) ^ 2 ≤ 36 * ((2 * s + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
    have h : R ^ 2 ≤ 36 * (2 * s + 1) ^ 2 := by
      calc R ^ 2 ≤ (6 * (2 * s + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 36 * (2 * s + 1) ^ 2 := by ring
    exact_mod_cast h
  calc (R : ℝ≥0∞) ^ 2 * law q (multiArmEvent ![true, false, true, true, false] 0 0 R)
      ≤ 36 * ((2 * s + 1 : ℕ) : ℝ≥0∞) ^ 2 *
          law q (multiArmEvent ![true, false, true, true, false] 0 0 R) :=
        mul_le_mul' hR le_rfl
    _ = 36 * (((2 * s + 1 : ℕ) : ℝ≥0∞) ^ 2 *
          law q (multiArmEvent ![true, false, true, true, false] 0 0 R)) := mul_assoc _ _ _
    _ ≤ 36 * C := mul_le_mul_right hsum _
    _ ≤ 36 * C + 4 := le_self_add

/-- **Five arms at one half, upper bound, real form**: `π₅(R) ≤ C / R²` for `R ≥ 1`, at every
point `z`, for every profile equal to `1/2` on the edges of `ℤ²`. -/
theorem exists_law_multiArmEvent_five_le_div_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), 1 ≤ R →
        (law q).real (multiArmEvent ![true, false, true, true, false] z 0 R) ≤
          C / (R : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_mul_sq_law_multiArmEvent_five_le
  refine ⟨C.toReal + 1, by positivity, fun q hq z R hR => ?_⟩
  have hR0 : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  rw [measureReal_def, law_multiArmEvent_eq_law_multiArmEvent_zero hq, le_div_iff₀ hR0]
  have h₁ := ENNReal.toReal_mono hC (h q hq R)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h₁
  linarith


/-- **Six alternating arms at one half, upper bound.** There is `C < ∞` such that `R² π₆(R) ≤ C`
for every profile equal to `1/2` on the edges of `ℤ²`, where `π₆(R)` is the probability of six
disjoint arms of colours `(open, dual, open, dual, open, dual)` in counterclockwise order from the
origin to the boundary of `B_R(0)`: they contain five arms of colours
`(open, dual, open, open, dual)`. -/
theorem exists_mul_sq_law_multiArmEvent_six_le :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ R : ℕ,
        (R : ℝ≥0∞) ^ 2 *
          law q (multiArmEvent ![true, false, true, false, true, false] 0 0 R) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_mul_sq_law_multiArmEvent_five_le
  exact ⟨C, hC, fun q hq R => (mul_le_mul' le_rfl
    (measure_mono (multiArmEvent_six_subset_multiArmEvent_five 0 0 R))).trans (h q hq R)⟩

/-- **Six alternating arms at one half, upper bound, real form**: `π₆(R) ≤ C / R²` for `R ≥ 1`,
at every point `z`, for every profile equal to `1/2` on the edges of `ℤ²`. -/
theorem exists_law_multiArmEvent_six_le_div_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Sym2 (LatticeSite 2) → unitInterval,
      (∀ e ∈ (zdGraph 2).edgeSet, (q e : ℝ) = 1 / 2) → ∀ (z : LatticeSite 2) (R : ℕ), 1 ≤ R →
        (law q).real (multiArmEvent ![true, false, true, false, true, false] z 0 R) ≤
          C / (R : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_law_multiArmEvent_five_le_div_sq
  exact ⟨C, hC, fun q hq z R hR =>
    (measureReal_mono (multiArmEvent_six_subset_multiArmEvent_five z 0 R)).trans
      (h q hq z R hR)⟩

end PercLib.Models.Planar
