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

public import PercLib.Models.Planar.Arms.InnerSeparation

/-!
# Rerouting half-plane arms at the inner boundary

Let `z` lie on the line and let `γ` be a disjoint family of arms from `B_ρ(z)` to the boundary of
`B_R(z)` in the half-plane `{v | z₁ ≤ v₁}`. Such an arm starts on the top side of `B_ρ(z)` or on
one of the two **half-sides**, the parts of the right and the left sides above the line. As in the
plane (`exists_reroute_inner_top`, `exists_reroute_inner_right`, `exists_reroute_inner_left`), the
initial pieces of the arms starting on one side are rerouted through a frame of the dual lattice
with the separation property in a strip of depth `N` along that side
(`exists_reroute_of_frame_of_mem`); here the region of the rerouting is the half-plane, so the new
arms stay in the half-plane.

* On the top side the strip is the plane's; its points lie above `B_ρ(z)`, hence above the line.
* On a half-side the strip covers only the heights `[z₁ + d, z₁ + ρ]` of the side, for some
  `d < N`: its points lie above the line, and it ends at the top corner as in the plane. The two
  points `(z₀ ± ρ, z₁)` where the half-sides meet the line act as corners: an arm of the half-plane
  that stays `N` away from them starts on a half-side at height above `z₁ + N`, inside the strip,
  and its initial piece does not leave the strip through its lower end.

The inner positions of the new arms are at least `4 √η N` apart and at least `4 √η N` from the two
ends of the part of the side the strip covers: `[2 (4ρ + 2), 3 (4ρ + 2)]` on the top side,
`[6ρ + 4 + 2d, 2 (4ρ + 2)]` on the right half-side and `[3 (4ρ + 2), 14ρ + 6 - 2d]` on the left
half-side (`6ρ + 3` and `14ρ + 7` are the positions of the two points of the line).

## Main results

* `exists_reroute_inner_top_half`: rerouting on the top side, inside the half-plane.
* `exists_reroute_inner_right_half`: rerouting on the right half-side, inside the half-plane.
* `exists_reroute_inner_left_half`: rerouting on the left half-side, inside the half-plane.
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site

open scoped ENNReal

namespace PercLib.Models.Planar

variable {ω : Config (LatticeSite 2)} {z : LatticeSite 2}

/-- **Rerouting the half-plane arms starting on the top side of `B_ρ(z)`.** Let `F` be the frame of
the top side (its coordinates are given by `hF0`, `hF1`) and let the frame configuration `Y` have
the separation property in the strip of depth `N` along the top side. Let `γ` be a disjoint family
of arms from `B_ρ(z)` to the boundary of `B_R(z)` in the half-plane `{v | z₁ ≤ v₁}`, none of which
comes within `N` of a top corner or of a point `(z₀ ± ρ, z₁)` of the line (the faces of a dual arm
touching that box). Then each arm starting on the top side can be replaced by an arm in the
half-plane with the same colour and landing position, with inner positions `P i` at least `4 √η N`
apart and at least `4 √η N` inside the top side (`[m (4ρ + 2), (m + 1)(4ρ + 2)]` with `m = 2`),
carrying an inner fence of depth `⌊√η N⌋` and half-length `⌊η N⌋`. Only the top corners are used. -/
theorem exists_reroute_inner_top_half {η : ℝ} {N ρ R : ℕ} (hN : 1 ≤ N) (hρ : 1 ≤ ρ)
    (hρR : ρ + N + 2 ≤ R) (hsN : 1 ≤ Real.sqrt η * N)
    (F : Bool → zdGraph 2 ≃g zdGraph 2)
    (hF0 : ∀ (c : Bool) (v : LatticeSite 2), F c v 0 = v 0 - cond c 1 0)
    (hF1 : ∀ (c : Bool) (v : LatticeSite 2), F c v 1 = -v 1) {lo hi : LatticeSite 2}
    (hlo : lo = ![z 0 - ρ - 1, -z 1 - ρ - N]) (hhi : hi = ![z 0 + ρ, -z 1 - ρ])
    {Y : Config (LatticeSite 2)}
    (hY : Y ∩ (zdGraph 2).edgeSet = Sym2.map (F false) '' dualConfig ω)
    (hYd : dualConfig Y = Sym2.map (F true) '' (ω ∩ (zdGraph 2).edgeSet))
    (hE : Y ∈ {ω | ∀ (ι : Type) [Finite ι] (σ : ι → Bool) (a b : ι → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, cond (σ i)
        (a i 1 = lo 1 ∧ b i 1 = hi 1 ∧ (∀ x ∈ (γ i).support, x ∈ Icc lo hi) ∧
          ∀ e ∈ (γ i).edges, e ∈ ω)
        (a i 1 = lo 1 - 1 ∧ b i 1 = hi 1 ∧
          (∀ x ∈ (γ i).support, x ∈ Icc (![lo 0, lo 1 - 1] : LatticeSite 2)
            ![hi 0 - 1, hi 1]) ∧
          ∀ e ∈ (γ i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
            ∀ x ∈ e, x ∈ Icc lo hi})) →
      (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ i).support, x ∉ (γ k).support) →
      ∃ (b' : ι → LatticeSite 2) (γ' : ∀ i, (zdGraph 2).Walk (a i) (b' i)),
        (∀ i, cond (σ i)
          (a i 1 = lo 1 ∧ b' i 1 = hi 1 ∧ (∀ x ∈ (γ' i).support, x ∈ Icc lo hi) ∧
            ∀ e ∈ (γ' i).edges, e ∈ ω)
          (a i 1 = lo 1 - 1 ∧ b' i 1 = hi 1 ∧
            (∀ x ∈ (γ' i).support, x ∈ Icc (![lo 0, lo 1 - 1] : LatticeSite 2)
              ![hi 0 - 1, hi 1]) ∧
            ∀ e ∈ (γ' i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
              ∀ x ∈ e, x ∈ Icc lo hi})) ∧
        (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ' i).support, x ∉ (γ' k).support) ∧
        (∀ i, ∀ x ∈ (γ' i).support.dropLast, x 1 ≠ hi 1) ∧
        (∀ i k, i ≠ k → 4 * Real.sqrt η * N ≤
          |((2 * b' i 0 + cond (σ i) 0 1 : ℤ) : ℝ) - ((2 * b' k 0 + cond (σ k) 0 1 : ℤ) : ℝ)|) ∧
        (∀ i, 4 * Real.sqrt η * N ≤ ((2 * b' i 0 + cond (σ i) 0 1 - 2 * lo 0 : ℤ) : ℝ) ∧
          4 * Real.sqrt η * N ≤ ((2 * hi 0 - (2 * b' i 0 + cond (σ i) 0 1) : ℤ) : ℝ)) ∧
        ∀ i, ∃ x ∈ (γ' i).support, ∃ l r : LatticeSite 2,
          l 0 = b' i 0 - ⌊η * N⌋₊ ∧ r 0 = b' i 0 + ⌊η * N⌋₊ ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc ![b' i 0 - ⌊η * N⌋₊, hi 1]
              ![b' i 0 + ⌊η * N⌋₊, hi 1 + ⌊Real.sqrt η * N⌋₊]) l r ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc (b' i - (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))
              (b' i + (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))) x l})
    {j : ℕ} {σ : Fin j → Bool} {a b : Fin j → LatticeSite 2}
    {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    (hγ : ∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (γ i)) (hd : ArmsDisjoint σ γ)
    (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (hcor : ∀ i, ∀ v ∈ (γ i).support, ∀ κ : LatticeSite 2, (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) →
      (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) → ¬(κ 0 - N - cond (σ i) 0 1 ≤ v 0 ∧ v 0 ≤ κ 0 + N ∧
        κ 1 - N - cond (σ i) 0 1 ≤ v 1 ∧ v 1 ≤ κ 1 + N)) :
    ∃ P : Fin j → ℤ,
      (∀ i, a i 1 = z 1 + ρ →
        ∃ (a' : LatticeSite 2) (Γ : (zdGraph 2).Walk a' (b i)),
        IsArm ω (σ i) z ρ (z - R) (z + R) Γ ∧ (∀ v ∈ Γ.support, z 1 ≤ v 1) ∧
        landingPos (z - R) (z + R) (σ i) Γ = landingPos (z - R) (z + R) (σ i) (γ i) ∧
        innerPos z ρ (σ i) Γ = P i ∧
        HasInnerFence ω (σ i) z ρ ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ Γ) ∧
      (∀ i k, a i 1 = z 1 + ρ →
        a k 1 = z 1 + ρ → i ≠ k →
        4 * Real.sqrt η * N ≤ |((P i - P k : ℤ) : ℝ)|) ∧
      (∀ i, a i 1 = z 1 + ρ →
        4 * Real.sqrt η * N ≤ ((P i - 2 * (4 * ρ + 2) : ℤ) : ℝ) ∧
        4 * Real.sqrt η * N ≤ (((2 + 1) * (4 * ρ + 2) - P i : ℤ) : ℝ)) := by
  classical
  subst hlo hhi
  have hd01 : ∀ c : Bool, 0 ≤ cond c (1 : ℤ) 0 ∧ cond c (1 : ℤ) 0 ≤ 1 ∧
      cond c (0 : ℤ) 1 = 1 - cond c (1 : ℤ) 0 := fun c => by
    cases c <;> simp
  have hB := Icc_subset_Icc_add_one_sub_one (z := z) (r := ρ) (R := R) (by omega)
  obtain ⟨D, hD1, hD2, hD3⟩ := exists_reroute_of_frame_of_mem (η := η) (N := N) (ρ := ρ) (R := R)
    F hY hYd hE (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      rw [hF1] at h₃ h₄
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
      cases c <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ ⊢ <;> omega)
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      rw [hF1] at h₃ h₄
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
      cases c <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ ⊢ <;> omega)
    (fun _ _ h => cond_Icc_subset_cond_Icc (by omega) h)
    hγ hd (fun i => a i 1 = z 1 + ρ) (fun i hi' => by
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := (hγ i).innerPos_cases hB
      obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
      simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega)
    (fun i hi' v hv h₁ h₂ h₃ => by
      obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
      simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃
      have hcr := hcor i v hv
      rcases h₁ with h₁ | h₁
      · exact hcr ![z 0 - ρ, z 1 + ρ] (Or.inl rfl) (Or.inr rfl) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
      · exact hcr ![z 0 + ρ, z 1 + ρ] (Or.inr rfl) (Or.inr rfl) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega))
    (H := {v | z 1 ≤ v 1})
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF1] at h₃ h₄
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₃ h₄
      simp only [mem_ofPred_eq]
      omega)
    (fun i _ => hH i)
  refine ⟨fun i => 10 * ρ + 4 + 2 * z 0 - D i, fun i hi' => ?_, fun i k hi' hk' hik => ?_,
    fun i hi' => ?_⟩
  · obtain ⟨a', Γ, hΓ, hΓH, hland, ha1, ha0, ha0', hDi, x, hx, l, r, hl, hr, hlr, hxl⟩ :=
      hD1 i hi'
    obtain ⟨c1, c2⟩ := hD3 i hi'
    obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
    have hs4 : (4 : ℝ) ≤ 4 * Real.sqrt η * N := by linarith
    have hc1 := hs4.trans c1
    have hc2 := hs4.trans c2
    norm_cast at hc1 hc2
    simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one] at ha1 ha0 ha0' hc1 hc2
    simp only [hF0] at hDi hl hr
    refine ⟨a', Γ, hΓ, hΓH, hland, ?_, x, hx, l, r,
      localConn_mono_set (fun v hv => ?_) _ _ hxl,
      Or.inl ⟨?_, by omega, by omega, localConn_mono_set (fun v hv => ?_) _ _ hlr⟩⟩
    · obtain ⟨-, hcases⟩ := hΓ.innerPos_cases hB
      beta_reduce
      rcases hcases with ⟨h, hP⟩ | ⟨h, hP⟩ | ⟨h, hP⟩ | ⟨h, hP⟩ <;> omega
    · simp only [mem_ofPred_eq, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply, Pi.natCast_apply,
        hF0, hF1] at hv ⊢
      omega
    · omega
    · simp only [mem_ofPred_eq, mem_Icc_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one, hF0,
        hF1] at hv ⊢
      omega
  · have := hD2 i k hi' hk' hik
    have hPP : (10 * ρ + 4 + 2 * z 0 - D i) - (10 * ρ + 4 + 2 * z 0 - D k) = -(D i - D k) := by ring
    rw [hPP]
    push_cast at this ⊢
    rw [abs_neg]
    exact this
  · obtain ⟨c1, c2⟩ := hD3 i hi'
    simp only [Matrix.cons_val_zero] at c1 c2
    constructor
    · convert c2 using 2
      push_cast
      ring
    · convert c1 using 2
      push_cast
      ring

/-- **Rerouting the half-plane arms starting on the right half-side of `B_ρ(z)`.** Let `F` be the
frame of the right side (its coordinates are given by `hF0`, `hF1`) and let the frame configuration
`Y` have the separation property in the strip of depth `N` along the right side at the heights
`[z₁ + d, z₁ + ρ]`, for some `d < N`. Let `γ` be a disjoint family of arms from `B_ρ(z)` to the
boundary of `B_R(z)` in the half-plane `{v | z₁ ≤ v₁}`, none of which comes within `N` of a top
corner or of a point `(z₀ ± ρ, z₁)` of the line (the faces of a dual arm touching that box). Then
each arm starting on the right side can be replaced by an arm in the half-plane with the same colour
and landing position, with inner positions `P i` at least `4 √η N` apart and at least `4 √η N` from
the ends `6ρ + 4 + 2d` and `2 (4ρ + 2)` of the part of the side the strip covers, carrying an inner
fence of depth `⌊√η N⌋` and half-length `⌊η N⌋`. -/
theorem exists_reroute_inner_right_half {η : ℝ} {N ρ R d : ℕ} (hd : d < N)
    (hρR : ρ + N + 2 ≤ R) (hsN : 1 ≤ Real.sqrt η * N)
    (F : Bool → zdGraph 2 ≃g zdGraph 2)
    (hF0 : ∀ (c : Bool) (v : LatticeSite 2), F c v 0 = v 1 - cond c 1 0)
    (hF1 : ∀ (c : Bool) (v : LatticeSite 2), F c v 1 = -v 0) {lo hi : LatticeSite 2}
    (hlo : lo = ![z 1 + d, -z 0 - ρ - N]) (hhi : hi = ![z 1 + ρ, -z 0 - ρ])
    {Y : Config (LatticeSite 2)}
    (hY : Y ∩ (zdGraph 2).edgeSet = Sym2.map (F false) '' dualConfig ω)
    (hYd : dualConfig Y = Sym2.map (F true) '' (ω ∩ (zdGraph 2).edgeSet))
    (hE : Y ∈ {ω | ∀ (ι : Type) [Finite ι] (σ : ι → Bool) (a b : ι → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, cond (σ i)
        (a i 1 = lo 1 ∧ b i 1 = hi 1 ∧ (∀ x ∈ (γ i).support, x ∈ Icc lo hi) ∧
          ∀ e ∈ (γ i).edges, e ∈ ω)
        (a i 1 = lo 1 - 1 ∧ b i 1 = hi 1 ∧
          (∀ x ∈ (γ i).support, x ∈ Icc (![lo 0, lo 1 - 1] : LatticeSite 2)
            ![hi 0 - 1, hi 1]) ∧
          ∀ e ∈ (γ i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
            ∀ x ∈ e, x ∈ Icc lo hi})) →
      (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ i).support, x ∉ (γ k).support) →
      ∃ (b' : ι → LatticeSite 2) (γ' : ∀ i, (zdGraph 2).Walk (a i) (b' i)),
        (∀ i, cond (σ i)
          (a i 1 = lo 1 ∧ b' i 1 = hi 1 ∧ (∀ x ∈ (γ' i).support, x ∈ Icc lo hi) ∧
            ∀ e ∈ (γ' i).edges, e ∈ ω)
          (a i 1 = lo 1 - 1 ∧ b' i 1 = hi 1 ∧
            (∀ x ∈ (γ' i).support, x ∈ Icc (![lo 0, lo 1 - 1] : LatticeSite 2)
              ![hi 0 - 1, hi 1]) ∧
            ∀ e ∈ (γ' i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
              ∀ x ∈ e, x ∈ Icc lo hi})) ∧
        (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ' i).support, x ∉ (γ' k).support) ∧
        (∀ i, ∀ x ∈ (γ' i).support.dropLast, x 1 ≠ hi 1) ∧
        (∀ i k, i ≠ k → 4 * Real.sqrt η * N ≤
          |((2 * b' i 0 + cond (σ i) 0 1 : ℤ) : ℝ) - ((2 * b' k 0 + cond (σ k) 0 1 : ℤ) : ℝ)|) ∧
        (∀ i, 4 * Real.sqrt η * N ≤ ((2 * b' i 0 + cond (σ i) 0 1 - 2 * lo 0 : ℤ) : ℝ) ∧
          4 * Real.sqrt η * N ≤ ((2 * hi 0 - (2 * b' i 0 + cond (σ i) 0 1) : ℤ) : ℝ)) ∧
        ∀ i, ∃ x ∈ (γ' i).support, ∃ l r : LatticeSite 2,
          l 0 = b' i 0 - ⌊η * N⌋₊ ∧ r 0 = b' i 0 + ⌊η * N⌋₊ ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc ![b' i 0 - ⌊η * N⌋₊, hi 1]
              ![b' i 0 + ⌊η * N⌋₊, hi 1 + ⌊Real.sqrt η * N⌋₊]) l r ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc (b' i - (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))
              (b' i + (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))) x l})
    {j : ℕ} {σ : Fin j → Bool} {a b : Fin j → LatticeSite 2}
    {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    (hγ : ∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (γ i)) (hdj : ArmsDisjoint σ γ)
    (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (hcor : ∀ i, ∀ v ∈ (γ i).support, ∀ κ : LatticeSite 2, (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) →
      (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) → ¬(κ 0 - N - cond (σ i) 0 1 ≤ v 0 ∧ v 0 ≤ κ 0 + N ∧
        κ 1 - N - cond (σ i) 0 1 ≤ v 1 ∧ v 1 ≤ κ 1 + N)) :
    ∃ P : Fin j → ℤ,
      (∀ i, a i 0 = z 0 + ρ →
        ∃ (a' : LatticeSite 2) (Γ : (zdGraph 2).Walk a' (b i)),
        IsArm ω (σ i) z ρ (z - R) (z + R) Γ ∧ (∀ v ∈ Γ.support, z 1 ≤ v 1) ∧
        landingPos (z - R) (z + R) (σ i) Γ = landingPos (z - R) (z + R) (σ i) (γ i) ∧
        innerPos z ρ (σ i) Γ = P i ∧
        HasInnerFence ω (σ i) z ρ ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ Γ) ∧
      (∀ i k, a i 0 = z 0 + ρ →
        a k 0 = z 0 + ρ → i ≠ k →
        4 * Real.sqrt η * N ≤ |((P i - P k : ℤ) : ℝ)|) ∧
      (∀ i, a i 0 = z 0 + ρ →
        4 * Real.sqrt η * N ≤ ((P i - (6 * ρ + 4 + 2 * d) : ℤ) : ℝ) ∧
        4 * Real.sqrt η * N ≤ ((2 * (4 * ρ + 2) - P i : ℤ) : ℝ)) := by
  classical
  subst hlo hhi
  have hd01 : ∀ c : Bool, 0 ≤ cond c (1 : ℤ) 0 ∧ cond c (1 : ℤ) 0 ≤ 1 ∧
      cond c (0 : ℤ) 1 = 1 - cond c (1 : ℤ) 0 := fun c => by
    cases c <;> simp
  have hB := Icc_subset_Icc_add_one_sub_one (z := z) (r := ρ) (R := R) (by omega)
  obtain ⟨D, hD1, hD2, hD3⟩ := exists_reroute_of_frame_of_mem (η := η) (N := N) (ρ := ρ) (R := R)
    F hY hYd hE (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      rw [hF1] at h₃ h₄
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
      cases c <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ ⊢ <;> omega)
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      rw [hF1] at h₃ h₄
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
      cases c <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ ⊢ <;> omega)
    (fun _ _ h => cond_Icc_subset_cond_Icc (by omega) h)
    hγ hdj (fun i => a i 0 = z 0 + ρ) (fun i hi' => by
      -- away from the point `(z₀ + ρ, z₁)` of the line, the start lies above `z₁ + N`
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := (hγ i).innerPos_cases hB
      obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
      have hHa := hH i (a i) (γ i).start_mem_support
      have hcr := hcor i (a i) (γ i).start_mem_support ![z 0 + ρ, z 1] (Or.inr rfl) (Or.inl rfl)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcr
      simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega)
    (fun i hi' v hv h₁ h₂ h₃ => by
      obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
      simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃
      have hcr := hcor i v hv
      rcases h₁ with h₁ | h₁
      · -- the column below the strip is near the point `(z₀ + ρ, z₁)` of the line
        exact hcr ![z 0 + ρ, z 1] (Or.inr rfl) (Or.inl rfl) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
      · exact hcr ![z 0 + ρ, z 1 + ρ] (Or.inr rfl) (Or.inr rfl) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega))
    (H := {v | z 1 ≤ v 1})
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      simp only [Matrix.cons_val_zero] at h₁ h₂
      simp only [mem_ofPred_eq]
      cases c <;> simp only [Bool.cond_true, Bool.cond_false] at h₁ h₂ <;> omega)
    (fun i _ => hH i)
  refine ⟨fun i => 6 * ρ + 4 + D i - 2 * z 1, fun i hi' => ?_, fun i k hi' hk' hik => ?_,
    fun i hi' => ?_⟩
  · obtain ⟨a', Γ, hΓ, hΓH, hland, ha1, ha0, ha0', hDi, x, hx, l, r, hl, hr, hlr, hxl⟩ :=
      hD1 i hi'
    obtain ⟨c1, c2⟩ := hD3 i hi'
    obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
    have hs4 : (4 : ℝ) ≤ 4 * Real.sqrt η * N := by linarith
    have hc1 := hs4.trans c1
    have hc2 := hs4.trans c2
    norm_cast at hc1 hc2
    simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one] at ha1 ha0 ha0' hc1 hc2
    simp only [hF0] at hDi hl hr
    refine ⟨a', Γ, hΓ, hΓH, hland, ?_, x, hx, l, r,
      localConn_mono_set (fun v hv => ?_) _ _ hxl,
      Or.inr (Or.inl ⟨?_, by omega, by omega, localConn_mono_set (fun v hv => ?_) _ _ hlr⟩)⟩
    · obtain ⟨-, hcases⟩ := hΓ.innerPos_cases hB
      beta_reduce
      rcases hcases with ⟨h, hP⟩ | ⟨h, hP⟩ | ⟨h, hP⟩ | ⟨h, hP⟩ <;> omega
    · simp only [mem_ofPred_eq, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply, Pi.natCast_apply,
        hF0, hF1] at hv ⊢
      omega
    · omega
    · simp only [mem_ofPred_eq, mem_Icc_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one, hF0,
        hF1] at hv ⊢
      omega
  · have := hD2 i k hi' hk' hik
    have hPP : (6 * ρ + 4 + D i - 2 * z 1) - (6 * ρ + 4 + D k - 2 * z 1) = (D i - D k) := by ring
    rw [hPP]
    push_cast at this ⊢
    exact this
  · obtain ⟨c1, c2⟩ := hD3 i hi'
    simp only [Matrix.cons_val_zero] at c1 c2
    constructor
    · convert c1 using 2
      push_cast
      ring
    · convert c2 using 2
      push_cast
      ring

/-- **Rerouting the half-plane arms starting on the left half-side of `B_ρ(z)`.** Let `F` be the
frame of the left side (its coordinates are given by `hF0`, `hF1`) and let the frame configuration
`Y` have the separation property in the strip of depth `N` along the left side at the heights
`[z₁ + d, z₁ + ρ]`, for some `d < N`. Let `γ` be a disjoint family of arms from `B_ρ(z)` to the
boundary of `B_R(z)` in the half-plane `{v | z₁ ≤ v₁}`, none of which comes within `N` of a top
corner or of a point `(z₀ ± ρ, z₁)` of the line (the faces of a dual arm touching that box). Then
each arm starting on the left side can be replaced by an arm in the half-plane with the same colour
and landing position, with inner positions `P i` at least `4 √η N` apart and at least `4 √η N` from
the ends `3 (4ρ + 2)` and `14ρ + 6 - 2d` of the part of the side the strip covers, carrying an inner
fence of depth `⌊√η N⌋` and half-length `⌊η N⌋`. -/
theorem exists_reroute_inner_left_half {η : ℝ} {N ρ R d : ℕ} (hd : d < N)
    (hρR : ρ + N + 2 ≤ R) (hsN : 1 ≤ Real.sqrt η * N)
    (F : Bool → zdGraph 2 ≃g zdGraph 2)
    (hF0 : ∀ (c : Bool) (v : LatticeSite 2), F c v 0 = v 1 - cond c 1 0)
    (hF1 : ∀ (c : Bool) (v : LatticeSite 2), F c v 1 = v 0 - cond c 1 0) {lo hi : LatticeSite 2}
    (hlo : lo = ![z 1 + d, z 0 - ρ - 1 - N]) (hhi : hi = ![z 1 + ρ, z 0 - ρ - 1])
    {Y : Config (LatticeSite 2)}
    (hY : Y ∩ (zdGraph 2).edgeSet = Sym2.map (F false) '' dualConfig ω)
    (hYd : dualConfig Y = Sym2.map (F true) '' (ω ∩ (zdGraph 2).edgeSet))
    (hE : Y ∈ {ω | ∀ (ι : Type) [Finite ι] (σ : ι → Bool) (a b : ι → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, cond (σ i)
        (a i 1 = lo 1 ∧ b i 1 = hi 1 ∧ (∀ x ∈ (γ i).support, x ∈ Icc lo hi) ∧
          ∀ e ∈ (γ i).edges, e ∈ ω)
        (a i 1 = lo 1 - 1 ∧ b i 1 = hi 1 ∧
          (∀ x ∈ (γ i).support, x ∈ Icc (![lo 0, lo 1 - 1] : LatticeSite 2)
            ![hi 0 - 1, hi 1]) ∧
          ∀ e ∈ (γ i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
            ∀ x ∈ e, x ∈ Icc lo hi})) →
      (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ i).support, x ∉ (γ k).support) →
      ∃ (b' : ι → LatticeSite 2) (γ' : ∀ i, (zdGraph 2).Walk (a i) (b' i)),
        (∀ i, cond (σ i)
          (a i 1 = lo 1 ∧ b' i 1 = hi 1 ∧ (∀ x ∈ (γ' i).support, x ∈ Icc lo hi) ∧
            ∀ e ∈ (γ' i).edges, e ∈ ω)
          (a i 1 = lo 1 - 1 ∧ b' i 1 = hi 1 ∧
            (∀ x ∈ (γ' i).support, x ∈ Icc (![lo 0, lo 1 - 1] : LatticeSite 2)
              ![hi 0 - 1, hi 1]) ∧
            ∀ e ∈ (γ' i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
              ∀ x ∈ e, x ∈ Icc lo hi})) ∧
        (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ' i).support, x ∉ (γ' k).support) ∧
        (∀ i, ∀ x ∈ (γ' i).support.dropLast, x 1 ≠ hi 1) ∧
        (∀ i k, i ≠ k → 4 * Real.sqrt η * N ≤
          |((2 * b' i 0 + cond (σ i) 0 1 : ℤ) : ℝ) - ((2 * b' k 0 + cond (σ k) 0 1 : ℤ) : ℝ)|) ∧
        (∀ i, 4 * Real.sqrt η * N ≤ ((2 * b' i 0 + cond (σ i) 0 1 - 2 * lo 0 : ℤ) : ℝ) ∧
          4 * Real.sqrt η * N ≤ ((2 * hi 0 - (2 * b' i 0 + cond (σ i) 0 1) : ℤ) : ℝ)) ∧
        ∀ i, ∃ x ∈ (γ' i).support, ∃ l r : LatticeSite 2,
          l 0 = b' i 0 - ⌊η * N⌋₊ ∧ r 0 = b' i 0 + ⌊η * N⌋₊ ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc ![b' i 0 - ⌊η * N⌋₊, hi 1]
              ![b' i 0 + ⌊η * N⌋₊, hi 1 + ⌊Real.sqrt η * N⌋₊]) l r ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc (b' i - (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))
              (b' i + (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))) x l})
    {j : ℕ} {σ : Fin j → Bool} {a b : Fin j → LatticeSite 2}
    {γ : ∀ i, (zdGraph 2).Walk (a i) (b i)}
    (hγ : ∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (γ i)) (hdj : ArmsDisjoint σ γ)
    (hH : ∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1)
    (hcor : ∀ i, ∀ v ∈ (γ i).support, ∀ κ : LatticeSite 2, (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) →
      (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) → ¬(κ 0 - N - cond (σ i) 0 1 ≤ v 0 ∧ v 0 ≤ κ 0 + N ∧
        κ 1 - N - cond (σ i) 0 1 ≤ v 1 ∧ v 1 ≤ κ 1 + N)) :
    ∃ P : Fin j → ℤ,
      (∀ i, a i 0 = z 0 - ρ - cond (σ i) 0 1 →
        ∃ (a' : LatticeSite 2) (Γ : (zdGraph 2).Walk a' (b i)),
        IsArm ω (σ i) z ρ (z - R) (z + R) Γ ∧ (∀ v ∈ Γ.support, z 1 ≤ v 1) ∧
        landingPos (z - R) (z + R) (σ i) Γ = landingPos (z - R) (z + R) (σ i) (γ i) ∧
        innerPos z ρ (σ i) Γ = P i ∧
        HasInnerFence ω (σ i) z ρ ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ Γ) ∧
      (∀ i k, a i 0 = z 0 - ρ - cond (σ i) 0 1 →
        a k 0 = z 0 - ρ - cond (σ k) 0 1 → i ≠ k →
        4 * Real.sqrt η * N ≤ |((P i - P k : ℤ) : ℝ)|) ∧
      (∀ i, a i 0 = z 0 - ρ - cond (σ i) 0 1 →
        4 * Real.sqrt η * N ≤ ((P i - 3 * (4 * ρ + 2) : ℤ) : ℝ) ∧
        4 * Real.sqrt η * N ≤ ((14 * ρ + 6 - 2 * d - P i : ℤ) : ℝ)) := by
  classical
  subst hlo hhi
  have hd01 : ∀ c : Bool, 0 ≤ cond c (1 : ℤ) 0 ∧ cond c (1 : ℤ) 0 ≤ 1 ∧
      cond c (0 : ℤ) 1 = 1 - cond c (1 : ℤ) 0 := fun c => by
    cases c <;> simp
  have hB := Icc_subset_Icc_add_one_sub_one (z := z) (r := ρ) (R := R) (by omega)
  obtain ⟨D, hD1, hD2, hD3⟩ := exists_reroute_of_frame_of_mem (η := η) (N := N) (ρ := ρ) (R := R)
    F hY hYd hE (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      rw [hF1] at h₃ h₄
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
      cases c <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ ⊢ <;> omega)
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      rw [hF1] at h₃ h₄
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
      cases c <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at h₁ h₂ h₃ h₄ ⊢ <;> omega)
    (fun _ _ h => cond_Icc_subset_cond_Icc (by omega) h)
    hγ hdj (fun i => a i 0 = z 0 - ρ - cond (σ i) 0 1) (fun i hi' => by
      -- away from the point `(z₀ - ρ, z₁)` of the line, the start lies above `z₁ + N`
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := (hγ i).innerPos_cases hB
      obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
      have hHa := hH i (a i) (γ i).start_mem_support
      have hcr := hcor i (a i) (γ i).start_mem_support ![z 0 - ρ, z 1] (Or.inl rfl) (Or.inl rfl)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcr
      simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega)
    (fun i hi' v hv h₁ h₂ h₃ => by
      obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
      simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃
      have hcr := hcor i v hv
      rcases h₁ with h₁ | h₁
      · -- the column below the strip is near the point `(z₀ - ρ, z₁)` of the line
        exact hcr ![z 0 - ρ, z 1] (Or.inl rfl) (Or.inl rfl) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)
      · exact hcr ![z 0 - ρ, z 1 + ρ] (Or.inl rfl) (Or.inr rfl) (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega))
    (H := {v | z 1 ≤ v 1})
    (fun c v h₁ h₂ h₃ h₄ => by
      rw [hF0] at h₁ h₂
      simp only [Matrix.cons_val_zero] at h₁ h₂
      simp only [mem_ofPred_eq]
      cases c <;> simp only [Bool.cond_true, Bool.cond_false] at h₁ h₂ <;> omega)
    (fun i _ => hH i)
  refine ⟨fun i => 14 * ρ + 6 + 2 * z 1 - D i, fun i hi' => ?_, fun i k hi' hk' hik => ?_,
    fun i hi' => ?_⟩
  · obtain ⟨a', Γ, hΓ, hΓH, hland, ha1, ha0, ha0', hDi, x, hx, l, r, hl, hr, hlr, hxl⟩ :=
      hD1 i hi'
    obtain ⟨c1, c2⟩ := hD3 i hi'
    obtain ⟨e0, e1, e2⟩ := hd01 (σ i)
    have hs4 : (4 : ℝ) ≤ 4 * Real.sqrt η * N := by linarith
    have hc1 := hs4.trans c1
    have hc2 := hs4.trans c2
    norm_cast at hc1 hc2
    simp only [hF0, hF1, Matrix.cons_val_zero, Matrix.cons_val_one] at ha1 ha0 ha0' hc1 hc2
    simp only [hF0] at hDi hl hr
    refine ⟨a', Γ, hΓ, hΓH, hland, ?_, x, hx, l, r,
      localConn_mono_set (fun v hv => ?_) _ _ hxl,
      Or.inr (Or.inr (Or.inr ⟨?_, by omega, by omega,
        localConn_mono_set (fun v hv => ?_) _ _ hlr⟩))⟩
    · obtain ⟨-, hcases⟩ := hΓ.innerPos_cases hB
      beta_reduce
      rcases hcases with ⟨h, hP⟩ | ⟨h, hP⟩ | ⟨h, hP⟩ | ⟨h, hP⟩ <;> omega
    · simp only [mem_ofPred_eq, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply, Pi.natCast_apply,
        hF0, hF1] at hv ⊢
      omega
    · omega
    · simp only [mem_ofPred_eq, mem_Icc_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one, hF0,
        hF1] at hv ⊢
      omega
  · have := hD2 i k hi' hk' hik
    have hPP : (14 * ρ + 6 + 2 * z 1 - D i) - (14 * ρ + 6 + 2 * z 1 - D k) = -(D i - D k) := by ring
    rw [hPP]
    push_cast at this ⊢
    rw [abs_neg]
    exact this
  · obtain ⟨c1, c2⟩ := hD3 i hi'
    simp only [Matrix.cons_val_zero] at c1 c2
    constructor
    · convert c2 using 2
      push_cast
      ring
    · convert c1 using 2
      push_cast
      ring

end PercLib.Models.Planar
