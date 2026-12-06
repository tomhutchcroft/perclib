/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-12-04. No upstream proof is copied.
Mathematical reference: P. Nolin, Near-critical percolation in two dimensions, Electron. J.
Probab. 13 (2008), paper no. 55, Sections 4.4 to 4.6.
-/
module

public import PercLib.Models.Planar.Arms.HalfCapGluing
public import PercLib.Models.Planar.Arms.HalfGluing
public import PercLib.Models.Planar.Arms.InnerGluing

/-!
# Order and barrier at the inner boundary in a half-plane

The facts about a disjoint family of arms of the half-plane `{v | z₁ ≤ v₁}`, landing in increasing
order, read at the *inner* box `B_r(z)`, that the inner separation and the gluing at the inner
boundary need in the half-plane. They mirror those of `InnerGluing.lean` and of the inner
separation step for the plane, where the arms are in cyclic order without packs. In the half-plane
the order is linear and the first and the last arm may have one colour (`σ i ≠ σ (i + 1)`).

The device is the virtual arm below the line (`exists_isArm_virtual`): in the configuration that
agrees with `ω` above the line and carries the virtual arm below it, the arms of the half-plane are
arms (`IsArm.of_agree_of_le`), and the virtual arm starts below every arm of the half-plane (inner
positions of arms of the half-plane lie in `[6r + 3, 14r + 7]`, `IsArm.innerPos_mem_Icc_of_half`)
and lands below all of them (`IsArm.landingPos_mem_Icc_of_half`). The order invariance for three
arms (`sbtw_innerPos_iff_sbtw_landingPos_three`) then says that two arms of the half-plane start in
the order in which they land.

## Main results

* `IsArm.innerPos_mem_Icc_of_half`: inner positions of arms of the half-plane lie in
  `[6r + 3, 14r + 7]`.
* `exists_agree_isArm_virtual`: the virtual arm below the line, with its configuration.
* `innerPos_lt_iff_landingPos_lt_of_half`: two arms of the half-plane start in the order in which
  they land.
* `strictMono_innerPos_of_half`: a disjoint family of arms of the half-plane landing in increasing
  order starts in increasing order.
* `exists_separators_half`: two arms of the other colour separating two arms of one colour.
* `ArmsDisjoint.of_landingPos_eq_half`: the barrier for new starts.
* `false_of_landingPos_eq_of_abs_lt_half`: an arm landing where arm `k` lands does not start closer
  to arm `i` of its colour than every arm of the other colour.
* `notMem_support_of_subset_Icc_start_half`: the barrier at the inner boundary.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site
open scoped ENNReal

namespace PercLib.Models.Planar

variable {ω : Config (LatticeSite 2)} {z : LatticeSite 2} {r : ℕ}

/-! ### Inner positions and the order in the half-plane -/

/-- **Inner positions of arms of the half-plane.** An arm from `B_r(z)` whose vertices (faces) lie
in the half-plane `{v | z₁ ≤ v₁}` starts on the right half-side, the top side or the left half-side
of `B_r(z)`, with its first step in the half-plane: its inner position lies in `[6r + 3, 14r + 7]`,
between the points `2z + (2r + 1, 0)` and `2z - (2r + 1, 0)` of the line on the boundary of the
doubled box. -/
theorem IsArm.innerPos_mem_Icc_of_half {c : Bool} {lo hi a b : LatticeSite 2}
    {γ : (zdGraph 2).Walk a b} (h : IsArm ω c z r lo hi γ)
    (hB : Icc (z - r) (z + r) ⊆ Icc (lo + 1) (hi - 1)) (hH : ∀ v ∈ γ.support, z 1 ≤ v 1) :
    6 * (r : ℤ) + 3 ≤ innerPos z r c γ ∧ innerPos z r c γ ≤ 14 * r + 7 := by
  obtain ⟨hadj, h₁, h₂, h₃, h₄, -⟩ := h.snd_mem hB
  have ha := hH a γ.start_mem_support
  have hs := hH _ (List.mem_of_mem_tail (γ.snd_mem_tail_support (h.not_nil hB)))
  cases c
  · simp only [Bool.cond_false] at h₁ h₂ h₃ h₄
    rw [innerPos_false]
    unfold perimeterPos
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Pi.mul_apply, Pi.ofNat_apply]
    push_cast
    split_ifs <;> omega
  · simp only [Bool.cond_true, sub_zero] at h₁ h₂ h₃ h₄
    rw [innerPos_true]
    unfold perimeterPos
    simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Pi.mul_apply, Pi.ofNat_apply]
    push_cast
    split_ifs <;> omega

/-- **The virtual arm below the line, with its configuration.** For a colour `cV` and `r < R`,
there are a configuration `ω'` that agrees with `ω` on the edges with both ends at height at least
`z₁` and an arm `V` of `ω'` of colour `cV` from `B_r(z)` to the boundary of `B_R(z)`
(`exists_isArm_virtual`), landing at a doubled position at most `2R + 1`, with inner position at
most `2r + 2`, and disjoint, in the sense of `ArmsDisjoint`, from every arm of `ω` of colour `cV`
in the half-plane `{v | z₁ ≤ v₁}`. -/
theorem exists_agree_isArm_virtual (cV : Bool) {R : ℕ} (hrR : r < R)
    (ω : Config (LatticeSite 2)) :
    ∃ ω' : Config (LatticeSite 2),
      (∀ e ∈ (zdGraph 2).edgeSet, (∀ v ∈ e, z 1 ≤ v 1) → (e ∈ ω ↔ e ∈ ω')) ∧
      ∃ (aV bV : LatticeSite 2) (V : (zdGraph 2).Walk aV bV),
        IsArm ω' cV z r (z - R) (z + R) V ∧
        landingPos (z - R) (z + R) cV V ≤ 2 * R + 1 ∧ innerPos z r cV V ≤ 2 * r + 2 ∧
        ∀ {x y : LatticeSite 2} (W : (zdGraph 2).Walk x y),
          IsArm ω cV z r (z - R) (z + R) W → (∀ v ∈ W.support, z 1 ≤ v 1) →
          (∀ v ∈ cond cV W.support.tail W.support, v ∉ V.support) ∧
            ∀ v ∈ cond cV V.support.tail V.support, v ∉ W.support := by
  obtain ⟨aV, bV, V, hV, hVs, hVt, hLV, hIV⟩ := exists_isArm_virtual (z := z) cV hrR ω
  refine ⟨(ω ∩ {e | ∀ v ∈ e, z 1 ≤ v 1}) ∪
      cond cV {e | ∃ t : ℤ, t + 1 ≤ z 1 - r ∧ e = s(![z 0, t], ![z 0, t + 1])} ∅,
    fun e _ he => ?_, aV, bV, V, hV, ?_, ?_, fun W hW hWH => ?_⟩
  · refine ⟨fun h => Or.inl ⟨h, he⟩, fun h => ?_⟩
    rcases h with ⟨h, -⟩ | h
    · exact h
    · cases cV
      · exact absurd h (Set.notMem_empty e)
      · obtain ⟨t, ht, rfl⟩ := h
        have := he _ (Sym2.mem_mk_left _ _)
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
        omega
  · rw [hLV]
    cases cV <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  · rw [hIV]
    cases cV <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  · cases cV
    · refine ⟨fun v hv hv' => ?_, fun v hv hv' => ?_⟩
      · have h₁ := hWH v hv
        have h₂ := (hVs v hv').2
        simp only [Bool.cond_false] at h₂
        omega
      · have h₁ := hWH v hv'
        have h₂ := (hVs v hv).2
        simp only [Bool.cond_false] at h₂
        omega
    · refine ⟨fun v hv hv' => ?_, fun v hv hv' => ?_⟩
      · have h₁ := hWH v (List.mem_of_mem_tail hv)
        obtain ⟨h₂, h₃⟩ := hVs v hv'
        simp only [Bool.cond_true] at h₃
        have hW' : IsOpenArm ω z r (z - R) (z + R) W := hW
        refine hW'.isCrossing.notMem_of_mem_tail v hv ?_
        rw [mem_Icc_two_iff]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.natCast_apply]
        omega
      · have h₁ := hWH v hv'
        have h₂ := hVt v hv
        simp only [Bool.cond_true] at h₂
        omega

/-- **Two arms of the half-plane start in the order in which they land.** Let `W₁`, `W₂` be arms
from `B_r(z)` to the boundary of `B_R(z)`, `r < R`, in the half-plane `{v | z₁ ≤ v₁}`, disjoint in
the sense of `ArmsDisjoint` if they have one colour. Then `W₁` starts before `W₂` if and only if it
lands before `W₂`: the virtual arm below the line starts and lands before both, and the three arms
are in the same cyclic order at both ends (`sbtw_innerPos_iff_sbtw_landingPos_three`). -/
theorem innerPos_lt_iff_landingPos_lt_of_half {R : ℕ} (hrR : r < R) {c₁ c₂ : Bool}
    {a₁ b₁ a₂ b₂ : LatticeSite 2} {W₁ : (zdGraph 2).Walk a₁ b₁} {W₂ : (zdGraph 2).Walk a₂ b₂}
    (h₁ : IsArm ω c₁ z r (z - R) (z + R) W₁) (h₂ : IsArm ω c₂ z r (z - R) (z + R) W₂)
    (hH₁ : ∀ v ∈ W₁.support, z 1 ≤ v 1) (hH₂ : ∀ v ∈ W₂.support, z 1 ≤ v 1)
    (h₁₂ : c₁ = c₂ → (∀ v ∈ cond c₁ W₁.support.tail W₁.support, v ∉ W₂.support) ∧
      ∀ v ∈ cond c₁ W₂.support.tail W₂.support, v ∉ W₁.support) :
    innerPos z r c₁ W₁ < innerPos z r c₂ W₂ ↔
      landingPos (z - R) (z + R) c₁ W₁ < landingPos (z - R) (z + R) c₂ W₂ := by
  have hB : Icc (z - (r : LatticeSite 2)) (z + r) ⊆ Icc (z - R + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one hrR
  obtain ⟨ω', hagree, aV, bV, V, hV, hLV, hIV, hVd⟩ :=
    exists_agree_isArm_virtual (z := z) true hrR ω
  have hVW : ∀ {c : Bool} {x y : LatticeSite 2} {W : (zdGraph 2).Walk x y},
      IsArm ω c z r (z - R) (z + R) W → (∀ v ∈ W.support, z 1 ≤ v 1) → true = c →
      (∀ v ∈ cond true V.support.tail V.support, v ∉ W.support) ∧
        ∀ v ∈ cond true W.support.tail W.support, v ∉ V.support := by
    intro c x y W hW hWH hc
    subst hc
    exact ⟨(hVd W hW hWH).2, (hVd W hW hWH).1⟩
  have e := sbtw_innerPos_iff_sbtw_landingPos_three hB hV (h₁.of_agree_of_le hH₁ hagree)
    (h₂.of_agree_of_le hH₂ hagree) (hVW h₁ hH₁) (hVW h₂ hH₂) h₁₂
  have hI₁ := h₁.innerPos_mem_Icc_of_half hB hH₁
  have hI₂ := h₂.innerPos_mem_Icc_of_half hB hH₂
  have hL₁ := h₁.landingPos_mem_Icc_of_half hrR hH₁
  have hL₂ := h₂.landingPos_mem_Icc_of_half hrR hH₂
  rw [Int.sbtw_iff, Int.sbtw_iff] at e
  constructor
  · intro h
    have := e.1 (by omega)
    omega
  · intro h
    have := e.2 (by omega)
    omega

/-- **A family of arms of the half-plane starts in the order in which it lands.** A disjoint family
of arms of the half-plane `{v | z₁ ≤ v₁}` from `B_r(z)` to the boundary of `B_R(z)`, `r < R`,
landing in increasing order, starts in increasing order (no hypothesis on the colours). -/
theorem strictMono_innerPos_of_half {j : ℕ} {σ : Fin j → Bool} {R : ℕ} (hrR : r < R)
    {a b : Fin j → LatticeSite 2} {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    (hγ : ∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) (hd : ArmsDisjoint σ γ)
    (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (ho : StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) :
    StrictMono fun i => innerPos z r (σ i) (γ i) := fun i k hik =>
  (innerPos_lt_iff_landingPos_lt_of_half hrR (hγ i) (hγ k) (hH i) (hH k)
    (fun h => hd.pair (ne_of_lt hik) h)).2 (ho hik)

/-! ### Separators and the barrier in the half-plane -/

section Barrier

variable {j : ℕ} {σ : Fin j → Bool} {a b : Fin j → LatticeSite 2}
  {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}

/-- **Separators in the half-plane.** Let `γ` be a disjoint family of arms of the half-plane
`{v | z₁ ≤ v₁}` from `B_r(z)` to the boundary of `B_R(z)`, `r < R`, landing in increasing order,
with no two consecutive arms of one colour. In the configuration `ω'` that agrees with `ω` above
the line and carries the virtual arm of the colour opposite to the first arm below it, every two
arms `i < i'` of one colour are separated by two disjoint arms of `ω'` of the other colour: the
landing positions of `γ i` and `γ i'` lie on different sides of theirs. The separators are the
right neighbours of `i` and `i'`, the left and the right neighbour of `i`, or, for the first and
the last arm, the second arm and the virtual arm. -/
theorem exists_separators_half (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {R : ℕ}
    (hrR : r < R) (hγ : ∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) (hd : ArmsDisjoint σ γ)
    (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (ho : StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) :
    ∃ ω' : Config (LatticeSite 2),
      (∀ e ∈ (zdGraph 2).edgeSet, (∀ v ∈ e, z 1 ≤ v 1) → (e ∈ ω ↔ e ∈ ω')) ∧
      ∀ i i' : Fin j, i < i' → σ i = σ i' → ∃ cS : Bool, cS ≠ σ i ∧
        ∃ (x₁ y₁ : LatticeSite 2) (S₁ : (zdGraph 2).Walk x₁ y₁) (x₂ y₂ : LatticeSite 2)
          (S₂ : (zdGraph 2).Walk x₂ y₂),
          IsArm ω' cS z r (z - R) (z + R) S₁ ∧ IsArm ω' cS z r (z - R) (z + R) S₂ ∧
          ((∀ v ∈ cond cS S₁.support.tail S₁.support, v ∉ S₂.support) ∧
            ∀ v ∈ cond cS S₂.support.tail S₂.support, v ∉ S₁.support) ∧
          (sbtw (landingPos (z - R) (z + R) (σ i) (γ i)) (landingPos (z - R) (z + R) cS S₁)
              (landingPos (z - R) (z + R) cS S₂) ↔
            ¬sbtw (landingPos (z - R) (z + R) (σ i') (γ i')) (landingPos (z - R) (z + R) cS S₁)
              (landingPos (z - R) (z + R) cS S₂)) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    exact ⟨ω, fun _ _ _ => Iff.rfl, fun i => i.elim0⟩
  -- the virtual arm below the line, of the colour opposite to the first arm
  obtain ⟨cV, hcV⟩ : ∃ cV : Bool, cV = !σ ⟨0, hj⟩ := ⟨_, rfl⟩
  obtain ⟨ω', hagree, aV, bV, V, hV, hLV, -, hVd⟩ := exists_agree_isArm_virtual (z := z) cV hrR ω
  have hup : ∀ {c : Bool} {x y : LatticeSite 2} {W : (zdGraph 2).Walk x y},
      IsArm ω c z r (z - R) (z + R) W → (∀ v ∈ W.support, z 1 ≤ v 1) →
      IsArm ω' c z r (z - R) (z + R) W := fun h hW => h.of_agree_of_le hW hagree
  have hL := fun i => (hγ i).landingPos_mem_Icc_of_half hrR (hH i)
  refine ⟨ω', hagree, fun i i' hii' hσii' => ?_⟩
  have hii'v : i.val < i'.val := hii'
  have hi1 : i.val + 1 < j := by have := i'.2; omega
  obtain ⟨k, hk⟩ : ∃ k : Fin j, k.val = i.val + 1 := ⟨⟨i.val + 1, hi1⟩, rfl⟩
  have hσk : σ k ≠ σ i := (hσ i k hk.symm).symm
  have hki' : k.val < i'.val := by
    rcases Nat.lt_or_ge k.val i'.val with h | h
    · exact h
    · exfalso
      have : k = i' := Fin.ext (by omega)
      exact hσk (by rw [this]; exact hσii'.symm)
  have hik : i < k := by rw [Fin.lt_def]; omega
  have hki'' : k < i' := hki'
  have hLik : landingPos (z - R) (z + R) (σ i) (γ i) <
      landingPos (z - R) (z + R) (σ k) (γ k) := ho hik
  have hLki' : landingPos (z - R) (z + R) (σ k) (γ k) <
      landingPos (z - R) (z + R) (σ i') (γ i') := ho hki''
  by_cases hlast : i'.val + 1 < j
  · -- the right neighbours of `i` and `i'`
    obtain ⟨l, hl⟩ : ∃ l : Fin j, l.val = i'.val + 1 := ⟨⟨i'.val + 1, hlast⟩, rfl⟩
    have hσl : σ l ≠ σ i := fun h => hσ i' l hl.symm (hσii'.symm.trans h.symm)
    have hσkl : σ k = σ l := by
      revert hσk hσl
      generalize σ k = x
      generalize σ l = y
      generalize σ i = w
      cases x <;> cases y <;> cases w <;> simp
    have hkl : k ≠ l := fun h => by rw [h] at hk; omega
    have hi'l : i' < l := by rw [Fin.lt_def]; omega
    have hLi'l : landingPos (z - R) (z + R) (σ i') (γ i') <
        landingPos (z - R) (z + R) (σ l) (γ l) := ho hi'l
    refine ⟨σ k, hσk, _, _, γ k, _, _, γ l, hup (hγ k) (hH k), hσkl ▸ hup (hγ l) (hH l),
      hd.pair hkl hσkl, ?_⟩
    rw [← hσkl] at hLi'l
    rw [Int.sbtw_iff, Int.sbtw_iff]
    omega
  · by_cases hi0 : 0 < i.val
    · -- the left and the right neighbour of `i`
      obtain ⟨l, hl⟩ : ∃ l : Fin j, l.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
      have hσl : σ l ≠ σ i := hσ l i (by omega)
      have hσkl : σ l = σ k := by
        revert hσk hσl
        generalize σ k = x
        generalize σ l = y
        generalize σ i = w
        cases x <;> cases y <;> cases w <;> simp
      have hkl : l ≠ k := fun h => by rw [h] at hl; omega
      have hli : l < i := by rw [Fin.lt_def]; omega
      have hLli : landingPos (z - R) (z + R) (σ l) (γ l) <
          landingPos (z - R) (z + R) (σ i) (γ i) := ho hli
      refine ⟨σ k, hσk, _, _, γ l, _, _, γ k, hσkl ▸ hup (hγ l) (hH l), hup (hγ k) (hH k),
        ?_, ?_⟩
      · have := hd.pair hkl hσkl
        rw [hσkl] at this
        exact this
      · rw [hσkl] at hLli
        rw [Int.sbtw_iff, Int.sbtw_iff]
        omega
    · -- the first and the last arm: the second arm and the virtual arm
      have hi0' : i = ⟨0, hj⟩ := Fin.ext (by simp; omega)
      have hσkV : σ k = cV := by
        rw [hcV, ← hi0']
        revert hσk
        generalize σ k = x
        generalize σ i = w
        cases x <;> cases w <;> simp
      refine ⟨σ k, hσk, _, _, γ k, _, _, V, hup (hγ k) (hH k), hσkV ▸ hV, ?_, ?_⟩
      · rw [hσkV]
        exact hVd (γ k) (hσkV ▸ hγ k) (hH k)
      · have hLV' : landingPos (z - R) (z + R) (σ k) V ≤ 2 * R + 1 := hσkV ▸ hLV
        have h₁ := (hL i).1
        rw [Int.sbtw_iff, Int.sbtw_iff]
        omega

/-- **The barrier for new starts in the half-plane** (`ArmsDisjoint.of_landingPos_eq` for the arms
of a half-plane, without two consecutive arms of one colour in the linear order). Every family of
arms of the half-plane with the colours and the landing positions of a disjoint family of arms of
the half-plane landing in increasing order is disjoint. Two arms of one colour sharing a point
would give an arm with the inner position of one landing where the other lands; the separators of
`exists_separators_half` and the order invariance for three arms forbid it. -/
theorem ArmsDisjoint.of_landingPos_eq_half (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k)
    {R : ℕ} (hrR : r < R) (hγ : ∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i))
    (hd : ArmsDisjoint σ γ) (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (ho : StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i))
    {a' b' : Fin j → LatticeSite 2} {γ' : ∀ i, (zdGraph 2).Walk (a' i) (b' i)}
    (hγ' : ∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ' i))
    (hH' : ∀ i, ∀ v ∈ (γ' i).support, z 1 ≤ v 1)
    (hlan : ∀ i, landingPos (z - R) (z + R) (σ i) (γ' i) =
      landingPos (z - R) (z + R) (σ i) (γ i)) : ArmsDisjoint σ γ' := by
  have hB : Icc (z - (r : LatticeSite 2)) (z + r) ⊆ Icc (z - R + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one hrR
  obtain ⟨ω', hagree, hsep⟩ := exists_separators_half hσ hrR hγ hd hH ho
  have hup : ∀ {c : Bool} {x y : LatticeSite 2} {W : (zdGraph 2).Walk x y},
      IsArm ω c z r (z - R) (z + R) W → (∀ v ∈ W.support, z 1 ≤ v 1) →
      IsArm ω' c z r (z - R) (z + R) W := fun h hW => h.of_agree_of_le hW hagree
  -- an arm of the half-plane with the inner position of `γ' i'` does not land where `γ i` lands,
  -- for `i ≠ i'` of one colour
  have key : ∀ i i', i ≠ i' → σ i = σ i' → ∀ {x y : LatticeSite 2} (W : (zdGraph 2).Walk x y),
      IsArm ω (σ i) z r (z - R) (z + R) W → (∀ v ∈ W.support, z 1 ≤ v 1) →
      innerPos z r (σ i) W = innerPos z r (σ i) (γ' i') →
      landingPos (z - R) (z + R) (σ i) W ≠ landingPos (z - R) (z + R) (σ i) (γ i) := by
    intro i i' hii' hσii' x y W hW hWH hWin heq
    obtain ⟨cS, hcS, x₁, y₁, S₁, x₂, y₂, S₂, hS₁, hS₂, hS₁₂, hside⟩ : ∃ cS : Bool, cS ≠ σ i ∧
        ∃ (x₁ y₁ : LatticeSite 2) (S₁ : (zdGraph 2).Walk x₁ y₁) (x₂ y₂ : LatticeSite 2)
          (S₂ : (zdGraph 2).Walk x₂ y₂),
          IsArm ω' cS z r (z - R) (z + R) S₁ ∧ IsArm ω' cS z r (z - R) (z + R) S₂ ∧
          ((∀ v ∈ cond cS S₁.support.tail S₁.support, v ∉ S₂.support) ∧
            ∀ v ∈ cond cS S₂.support.tail S₂.support, v ∉ S₁.support) ∧
          (sbtw (landingPos (z - R) (z + R) (σ i) (γ i)) (landingPos (z - R) (z + R) cS S₁)
              (landingPos (z - R) (z + R) cS S₂) ↔
            ¬sbtw (landingPos (z - R) (z + R) (σ i') (γ i')) (landingPos (z - R) (z + R) cS S₁)
              (landingPos (z - R) (z + R) cS S₂)) := by
      rcases lt_or_gt_of_ne hii' with h | h
      · exact hsep i i' h hσii'
      · obtain ⟨cS, hcS, x₁, y₁, S₁, x₂, y₂, S₂, hS₁, hS₂, hS₁₂, hside⟩ :=
          hsep i' i h hσii'.symm
        exact ⟨cS, fun h' => hcS (h'.trans hσii'), x₁, y₁, S₁, x₂, y₂, S₂, hS₁, hS₂, hS₁₂,
          fun hA hB => hside.1 hB hA, fun hnB => Classical.byContradiction fun hA =>
            hnB (hside.2 hA)⟩
    have hγi' : IsArm ω (σ i) z r (z - R) (z + R) (γ' i') := hσii' ▸ hγ' i'
    have e₁ := sbtw_innerPos_iff_sbtw_landingPos_three hB (hup hW hWH) hS₁ hS₂
      (fun h => absurd h.symm hcS) (fun h => absurd h.symm hcS) (fun _ => hS₁₂)
    have e₂ := sbtw_innerPos_iff_sbtw_landingPos_three hB (hup hγi' (hH' i')) hS₁ hS₂
      (fun h => absurd h.symm hcS) (fun h => absurd h.symm hcS) (fun _ => hS₁₂)
    rw [hWin] at e₁
    have hW' := e₁.symm.trans e₂
    have hL : landingPos (z - R) (z + R) (σ i) (γ' i') =
        landingPos (z - R) (z + R) (σ i') (γ i') := by
      rw [hσii']
      exact hlan i'
    rw [heq, hL] at hW'
    by_cases hA : sbtw (landingPos (z - R) (z + R) (σ i) (γ i))
      (landingPos (z - R) (z + R) cS S₁) (landingPos (z - R) (z + R) cS S₂)
    · exact hside.1 hA (hW'.1 hA)
    · exact hA (hside.2 fun hB => hA (hW'.2 hB))
  refine ⟨fun i i' hii' hσi hσi' v hv hv' => ?_, fun i i' hii' hσi hσi' v hv hv' => ?_⟩
  · -- open arms: join `γ' i'` up to `v` to `γ' i` from `v`
    have hσ' : σ i = σ i' := hσi.trans hσi'.symm
    have hvs := List.mem_of_mem_tail hv
    have hc : IsOpenArm ω z r (z - R) (z + R) (γ' i) := by
      have := hγ' i
      rw [hσi] at this
      exact this
    have hc' : IsOpenArm ω z r (z - R) (z + R) (γ' i') := by
      have := hγ' i'
      rw [hσi'] at this
      exact this
    have h₁ := hγ' i
    have h₂ := hγ' i'
    rw [← SimpleGraph.Walk.take_spec (γ' i) hvs] at h₁
    rw [← SimpleGraph.Walk.take_spec (γ' i') hv', ← hσ'] at h₂
    have hW := IsArm.append_of_append h₂ h₁
    have hq : ¬((γ' i').takeUntil v hv').Nil := fun hn =>
      hc.isCrossing.notMem_of_mem_tail v hv (hn.eq ▸ hc'.isCrossing.start_mem)
    refine key i i' hii' hσ' _ hW ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.Walk.mem_support_append_iff] at hu
      rcases hu with hu | hu
      · exact hH' i' u ((γ' i').support_takeUntil_subset_support hv' hu)
      · exact hH' i u ((γ' i).support_dropUntil_subset_support hvs hu)
    · rw [innerPos_append _ hq]
      conv_rhs => rw [← SimpleGraph.Walk.take_spec (γ' i') hv', innerPos_append _ hq]
    · rw [← hlan i, hσi, landingPos_true, landingPos_true]
  · -- dual arms
    have hσ' : σ i = σ i' := hσi.trans hσi'.symm
    have hc : IsDualArm ω z r (z - R) (z + R) (γ' i) := by
      have := hγ' i
      rw [hσi] at this
      exact this
    have hc' : IsDualArm ω z r (z - R) (z + R) (γ' i') := by
      have := hγ' i'
      rw [hσi'] at this
      exact this
    by_cases hvb : v = b' i
    · -- both arms end at the face `v`, so they end with the same dual edge
      have hvb' : v = b' i' := hc'.isCrossing.eq_end_of_notMem hv'
        (by rw [hvb]; exact hc.isCrossing.end_notMem)
      have hpen := hc.penultimate_eq hc' ((hγ' i).not_nil hB) ((hγ' i').not_nil hB)
        (hvb.symm.trans hvb')
      refine key i i' hii' hσ' (γ' i') (hσ' ▸ hγ' i') (hH' i') rfl ?_
      rw [← hlan i, hσi, landingPos_false, landingPos_false, hpen]
      exact congrArg (fun t => perimeterPos (2 • (z - (R : LatticeSite 2)))
        (2 • (z + (R : LatticeSite 2))) ((γ' i').penultimate + t + 1)) (hvb'.symm.trans hvb)
    · -- join `γ' i'` up to `v` to `γ' i` from `v`
      have h₁ := hγ' i
      have h₂ := hγ' i'
      rw [← SimpleGraph.Walk.take_spec (γ' i) hv] at h₁
      rw [← SimpleGraph.Walk.take_spec (γ' i') hv', ← hσ'] at h₂
      have hW := IsArm.append_of_append h₂ h₁
      have hs : ¬((γ' i).dropUntil v hv).Nil := fun hn => hvb hn.eq
      refine key i i' hii' hσ' _ hW ?_ ?_ ?_
      · intro u hu
        rw [SimpleGraph.Walk.mem_support_append_iff] at hu
        rcases hu with hu | hu
        · exact hH' i' u ((γ' i').support_takeUntil_subset_support hv' hu)
        · exact hH' i u ((γ' i).support_dropUntil_subset_support hv hu)
      · rw [hσi, innerPos_false, innerPos_false]
      · rw [landingPos_append _ hs, ← hlan i]
        conv_rhs => rw [← SimpleGraph.Walk.take_spec (γ' i) hv, landingPos_append _ hs]

/-- **An arm stays in its sector, read at the inner boundary** (half-plane; the mirror of
`false_of_innerPos_eq_of_abs_lt_half`). Let `γ` be a disjoint family of arms of the half-plane
from `B_r(z)` to the boundary of `B_R(z)`, landing in increasing order, with no two consecutive
arms of one colour, and `i ≠ k` two arms of one colour. An arm of the half-plane landing where
`γ k` lands cannot start closer to `γ i` (in inner position) than every arm of the other colour
does: an arm `l` of the other colour lands between `γ i` and `γ k`, so it starts between `γ i` and
that arm (`innerPos_lt_iff_landingPos_lt_of_half`). -/
theorem false_of_landingPos_eq_of_abs_lt_half
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {R : ℕ} (hrR : r < R)
    (hγ : ∀ i, IsArm ω (σ i) z r (z - R) (z + R) (γ i)) (hd : ArmsDisjoint σ γ)
    (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (ho : StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i))
    {i k : Fin j} (hik : i ≠ k) (hσik : σ i = σ k) {a' b' : LatticeSite 2}
    {W : (zdGraph 2).Walk a' b'} (hW : IsArm ω (σ i) z r (z - R) (z + R) W)
    (hWH : ∀ v ∈ W.support, z 1 ≤ v 1)
    (hland : landingPos (z - R) (z + R) (σ i) W = landingPos (z - R) (z + R) (σ k) (γ k))
    (hnear : ∀ l, σ l ≠ σ i → |innerPos z r (σ i) W - innerPos z r (σ i) (γ i)| <
      |innerPos z r (σ l) (γ l) - innerPos z r (σ i) (γ i)|) : False := by
  have hI := strictMono_innerPos_of_half hrR hγ hd hH ho
  rcases lt_or_gt_of_ne (fun h : landingPos (z - R) (z + R) (σ i) (γ i) =
      landingPos (z - R) (z + R) (σ k) (γ k) => hik (ho.injective h)) with hlt | hlt
  · -- `γ i` lands before `γ k`: an arm `l` of the other colour lands between them
    obtain ⟨l, hl, hil, hlk⟩ := exists_lt_lt_of_eq_half hσ ho hσik.symm hlt
    have hσl : σ l ≠ σ i := fun h => hl (h.trans hσik)
    have h₁ : innerPos z r (σ i) (γ i) < innerPos z r (σ l) (γ l) := hI (ho.lt_iff_lt.1 hil)
    have h₂ : landingPos (z - R) (z + R) (σ l) (γ l) < landingPos (z - R) (z + R) (σ i) W := by
      rw [hland]
      exact hlk
    have h₃ : innerPos z r (σ l) (γ l) < innerPos z r (σ i) W :=
      (innerPos_lt_iff_landingPos_lt_of_half hrR (hγ l) hW (hH l) hWH
        (fun h => absurd h hσl)).2 h₂
    have h₄ := hnear l hσl
    rw [abs_of_pos (sub_pos.2 (h₁.trans h₃)), abs_of_pos (sub_pos.2 h₁)] at h₄
    omega
  · -- `γ k` lands before `γ i`
    obtain ⟨l, hl, hkl, hli⟩ := exists_lt_lt_of_eq_half hσ ho hσik hlt
    have h₁ : innerPos z r (σ l) (γ l) < innerPos z r (σ i) (γ i) := hI (ho.lt_iff_lt.1 hli)
    have h₂ : landingPos (z - R) (z + R) (σ i) W < landingPos (z - R) (z + R) (σ l) (γ l) := by
      rw [hland]
      exact hkl
    have h₃ : innerPos z r (σ i) W < innerPos z r (σ l) (γ l) :=
      (innerPos_lt_iff_landingPos_lt_of_half hrR hW (hγ l) hWH (hH l)
        (fun h => absurd h.symm hl)).2 h₂
    have h₄ := hnear l hl
    rw [abs_of_neg (sub_neg.2 (h₃.trans h₁)), abs_of_neg (sub_neg.2 h₁)] at h₄
    omega

/-- **The barrier at the inner boundary in the half-plane** (`notMem_support_of_subset_Icc_start`
for the arms of a half-plane, without two consecutive arms of one colour in the linear order). Let
`γ` be a disjoint family of arms of the half-plane from `B_r(z)` to the boundary of `B_{R₃}(z)`,
landing in increasing order, with inner positions more than `2M` apart and more than `2M + 1` from
the doubled corners of the inner box, and `r + M + 1 < R₃`. Let `P` be a walk of the half-plane of
the colour of arm `i`, starting at a vertex (face) of arm `i`, all of whose points lie within
sup-distance `M` of the start of arm `i`. Then `P` meets no other arm of the colour of `i`. -/
theorem notMem_support_of_subset_Icc_start_half
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {M R₃ : ℕ} (hrM : r + M + 1 < R₃)
    (hγ : ∀ i, IsArm ω (σ i) z r (z - R₃) (z + R₃) (γ i)) (hd : ArmsDisjoint σ γ)
    (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (ho : StrictMono fun i => landingPos (z - R₃) (z + R₃) (σ i) (γ i))
    (hsep : ∀ i k, i ≠ k → 2 * (M : ℤ) < |innerPos z r (σ i) (γ i) - innerPos z r (σ k) (γ k)|)
    (hcor : ∀ i (m : ℕ), 2 * (M : ℤ) + 1 < |innerPos z r (σ i) (γ i) - m * (4 * r + 2)|)
    {i k : Fin j} (hik : i ≠ k) (hσik : σ i = σ k) {x y : LatticeSite 2}
    (P : (zdGraph 2).Walk x y) (hx : x ∈ (γ i).support)
    (hP : ∀ e ∈ P.edges, e ∈ cond (σ i) ω (dualConfig ω)) (hPH : ∀ v ∈ P.support, z 1 ≤ v 1)
    (hloc : ∀ v ∈ P.support, v ∈ Icc (a i - (M : LatticeSite 2)) (a i + M)) :
    ∀ v ∈ P.support, v ∉ (γ k).support := by
  intro v hvP hvk
  have hrR : r < R₃ := by omega
  have hB := Icc_subset_Icc_add_one_sub_one (z := z) hrR
  obtain ⟨hcri, hEi⟩ := isArm_iff_cond.1 (hγ i)
  have hγk : IsArm ω (σ i) z r (z - R₃) (z + R₃) (γ k) := hσik ▸ hγ k
  obtain ⟨hcrk, hEk⟩ := isArm_iff_cond.1 hγk
  have hboxT := Icc_sub_add_subset_cond_Icc (c := σ i) (hγ i).start_mem_Icc hrM
  have hST := cond_Icc_subset_cond_Icc (c := σ i) (z := z) hrR
  -- split the arms and the walk
  obtain ⟨q', s', hq's'⟩ : ∃ (q' : (zdGraph 2).Walk (a i) x) (s' : (zdGraph 2).Walk x (b i)),
      q'.append s' = γ i := ⟨_, _, SimpleGraph.Walk.take_spec _ hx⟩
  obtain ⟨P₁, P₂, hP₁₂⟩ : ∃ (P₁ : (zdGraph 2).Walk x v) (P₂ : (zdGraph 2).Walk v y),
      P₁.append P₂ = P := ⟨_, _, SimpleGraph.Walk.take_spec _ hvP⟩
  obtain ⟨Qk, Sk, hQS⟩ : ∃ (Qk : (zdGraph 2).Walk (a k) v) (Sk : (zdGraph 2).Walk v (b k)),
      Qk.append Sk = γ k := ⟨_, _, SimpleGraph.Walk.take_spec _ hvk⟩
  have hP₁ : ∀ w ∈ P₁.support, w ∈ P.support := fun w hw => by
    rw [← hP₁₂, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl hw
  -- the walk from the start of arm `i` to the end of arm `k`, in the half-plane
  set W := q'.append (P₁.append Sk) with hW
  have hWE : ∀ e ∈ W.edges, e ∈ cond (σ i) ω (dualConfig ω) := by
    intro e he
    rw [hW, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, List.mem_append,
      List.mem_append] at he
    rcases he with he | he | he
    · refine hEi e ?_
      rw [← hq's', SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    · refine hP e ?_
      rw [← hP₁₂, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    · refine hEk e ?_
      rw [← hQS, SimpleGraph.Walk.edges_append]
      exact List.mem_append_right _ he
  have hWH : ∀ w ∈ W.support, z 1 ≤ w 1 := by
    intro w hw
    rw [hW, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.mem_support_append_iff] at hw
    rcases hw with hw | hw | hw
    · refine hH i w ?_
      rw [← hq's', SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl hw
    · exact hPH w (hP₁ w hw)
    · refine hH k w ?_
      rw [← hQS, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr hw
  -- its last visit to the start box
  obtain ⟨e, heS, W₁, A, hW₁A, hAt⟩ := SimpleGraph.Walk.exists_append_eq_of_exists_mem W
    ⟨a i, W.start_mem_support, hcri.start_mem⟩
  -- that visit is next to the start of arm `i`
  have heM : e ∈ Icc (a i - (M : LatticeSite 2)) (a i + M) := by
    have heW : e ∈ W.support := by
      rw [← hW₁A, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr A.start_mem_support
    rw [hW, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at heW
    rcases heW with h | h | h
    · have h' : e ∈ (γ i).support := by
        rw [← hq's', SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inl h
      rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at h'
      rcases h' with rfl | h'
      · rw [mem_Icc_two_iff]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.natCast_apply]
        omega
      · exact absurd heS (hcri.notMem_of_mem_tail _ h')
    · exact hloc e (hP₁ e h)
    · rw [← SimpleGraph.Walk.cons_tail_support, List.mem_cons] at h
      rcases h with rfl | h
      · exact hloc _ hvP
      · refine absurd heS (hcrk.notMem_of_mem_tail _ ?_)
        rw [← hQS, SimpleGraph.Walk.tail_support_append]
        exact List.mem_append_right _ h
  -- the last part is an arm of the half-plane
  have hAcr : A.IsCrossing (cond (σ i) (Icc (z - (r : LatticeSite 2)) (z + r))
      (Icc (z - (r : LatticeSite 2) - 1) (z + r)))
      (cond (σ i) (Icc (z - (R₃ : LatticeSite 2) + 1) (z + R₃ - 1))
        (Icc (z - (R₃ : LatticeSite 2)) (z + R₃ - 1))) := by
    refine ⟨heS, hAt, hcrk.end_notMem, fun w hw => ?_⟩
    have hw' : w ∈ W.support.dropLast := by
      rw [← hW₁A]
      exact SimpleGraph.Walk.mem_support_dropLast_append_of_right W₁ hw
    rw [hW] at hw'
    rcases SimpleGraph.Walk.mem_support_dropLast_append hw' with h | h
    · by_contra hwT
      have hwx : w = x := by
        rw [← hq's'] at hcri
        exact hcri.eq_of_mem_support_left h hwT
      exact hwT (hboxT (hwx ▸ hloc x P.start_mem_support))
    · rcases SimpleGraph.Walk.mem_support_dropLast_append h with h | h
      · exact hboxT (hloc w (hP₁ w h))
      · refine hcrk.mem_of_mem_dropLast w ?_
        rw [← hQS]
        exact SimpleGraph.Walk.mem_support_dropLast_append_of_right Qk h
  have hAarm : IsArm ω (σ i) z r (z - R₃) (z + R₃) A := isArm_iff_cond.2 ⟨hAcr, fun e' he' =>
    hWE e' (by rw [← hW₁A, SimpleGraph.Walk.edges_append]; exact List.mem_append_right _ he')⟩
  have hAH : ∀ w ∈ A.support, z 1 ≤ w 1 := fun w hw => hWH w (by
    rw [← hW₁A, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr hw)
  -- it lands where arm `k` lands
  have hAnil : ¬A.Nil := fun h => hcrk.end_notMem (h.eq ▸ hST heS)
  have hSknil : ¬Sk.Nil := fun h => hcrk.end_notMem (h.eq ▸ hboxT (hloc v hvP))
  have hland : landingPos (z - R₃) (z + R₃) (σ i) A =
      landingPos (z - R₃) (z + R₃) (σ k) (γ k) := by
    have hW' : W = (q'.append P₁).append Sk := by
      rw [hW, SimpleGraph.Walk.append_assoc]
    calc landingPos (z - R₃) (z + R₃) (σ i) A
        = landingPos (z - R₃) (z + R₃) (σ i) (W₁.append A) := (landingPos_append W₁ hAnil).symm
      _ = landingPos (z - R₃) (z + R₃) (σ i) Sk := by
          rw [hW₁A, hW', landingPos_append _ hSknil]
      _ = landingPos (z - R₃) (z + R₃) (σ i) (γ k) := by
          rw [← hQS, landingPos_append _ hSknil]
      _ = landingPos (z - R₃) (z + R₃) (σ k) (γ k) := by rw [hσik]
  -- and starts next to arm `i`: a contradiction with the sectors
  have hnear := abs_innerPos_sub_le hAarm (hγ i) hB hB heM (hcor i)
  refine false_of_landingPos_eq_of_abs_lt_half hσ hrR hγ hd hH ho hik hσik hAarm hAH hland
    fun l hl => ?_
  exact lt_of_le_of_lt hnear (hsep l i fun h => hl (h ▸ rfl))

end Barrier

end PercLib.Models.Planar
