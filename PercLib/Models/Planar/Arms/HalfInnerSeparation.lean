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

public import PercLib.Models.Planar.Arms.HalfInnerGluing
public import PercLib.Models.Planar.Arms.HalfInnerSeparationSides

/-!
# The inner separation step in a half-plane

Let `z` lie on the line and let `γ` be a disjoint family of arms of the half-plane `{v | z₁ ≤ v₁}`
from `B_ρ(z)` to the boundary of `B_R(z)`, landing in increasing order, for a colour sequence with
no two consecutive arms of one colour. As in the plane (`mem_innerSeparatedArmEvent_of_frames`,
`exists_inner_separating_event`), the arms are rerouted near `B_ρ(z)` into a family separated at the
inner boundary, with the same landing positions.

An arm of the half-plane starts on the right half-side, the top side or the left half-side of
`B_ρ(z)` (`IsArm.innerPos_cases`; the bottom side lies below the line). Each side is read through
its frame of the dual lattice, with the separation property of Lemma 15 in a strip of depth `N`
along it: the plane's strip of width `w` on the top side (`2ρ + 1 = wN`), and strips of width
`w' = (w - 1) / 2` on the half-sides, at the heights `[z₁ + d, z₁ + ρ]` (`N = 2d + 1`,
`ρ = w'N + d`). The rerouting lemmas `exists_reroute_inner_right_half`,
`exists_reroute_inner_top_half` and `exists_reroute_inner_left_half` give new arms in the
half-plane with the old landing positions, so the new family is disjoint
(`ArmsDisjoint.of_landingPos_eq_half`) and lands in the old order. They need that no arm comes
within `N` of the four **half-plane corners** of `B_ρ(z)`, the two top corners `(z₀ ± ρ, z₁ + ρ)`
and the two points `(z₀ ± ρ, z₁)` of the line; an arm doing so gives a one-arm event from `B_N(κ)`
to the boundary of `B_ρ(κ)` at such a corner `κ` (`mem_multiArmEvent_one_of_walk`).

The new inner positions are at least `4 √η N` apart, at least `4 √η N` from the corners
`m (4ρ + 2)` of the doubled box, and at least `4 √η N` from the two points `6ρ + 3` and `14ρ + 7` of
the line in inner positions. The event of the step is the intersection of the three side events,
all with one `η` for the two widths (`exists_law_separable_ge_strip_of_le` at a common `J`), and of
the absence of one-arm events of either colour at the four half-plane corners (the one-arm bound
`exists_law_multiArmEvent_le_rpow` makes these rare for `w` large).

## Main results

* `notMem_multiArmEvent_corner_half_of_notMem`: the corner events, read at any half-plane corner.
* `mem_halfInnerSeparatedArmEvent_of_frames`: the deterministic part of the inner step in the
  half-plane.
* `exists_half_inner_separating_event`: **the inner separation step in the half-plane** (event
  form: an event of probability at least `1 - δ`, determined by `B_{2ρ}(z)`, on which the arms of
  the half-plane from `B_ρ(z)` can be separated at the inner boundary, with `η ≤ 1 / 256`).
-/

@[expose] public section

open MeasureTheory Set PercLib.Percolation.Bond PercLib.Models.Site

open scoped ENNReal

namespace PercLib.Models.Planar

variable {ω : Config (LatticeSite 2)} {z : LatticeSite 2}

/-! ### The corners of the half-plane -/

/-- **The corner events of the inner step in the half-plane**, read at any half-plane corner: a
configuration outside the union `B` of the eight one-arm events at the four half-plane corners
`κ s₀ s₁` of `B_ρ(z)` (the top corners `(z₀ ± ρ, z₁ + ρ)` and the points `(z₀ ± ρ, z₁)` of the line,
both colours) has no one-arm event of either colour from `B_N(κ')` to the boundary of `B_ρ(κ')` at
any half-plane corner `κ'`. -/
theorem notMem_multiArmEvent_corner_half_of_notMem {N ρ : ℕ}
    {κ : Bool → Bool → LatticeSite 2}
    (hκ : κ = fun s₀ s₁ => ![if s₀ then z 0 + ρ else z 0 - ρ, if s₁ then z 1 + ρ else z 1])
    {B : Set (Config (LatticeSite 2))}
    (hB : B = ⋃ t : Bool × Bool × Bool, multiArmEvent ![t.1] (κ t.2.1 t.2.2) N ρ)
    (ω : Config (LatticeSite 2)) (hnB : ω ∉ B) (col : Bool) (κ' : LatticeSite 2)
    (hκ0 : κ' 0 = z 0 - ρ ∨ κ' 0 = z 0 + ρ) (hκ1 : κ' 1 = z 1 ∨ κ' 1 = z 1 + ρ) :
    ω ∉ multiArmEvent ![col] κ' N ρ := by
  intro hmem
  apply hnB
  rw [hB, mem_iUnion]
  rcases hκ0 with h0 | h0 <;> rcases hκ1 with h1 | h1
  · refine ⟨(col, false, false), ?_⟩
    have : κ' = κ false false := by
      rw [hκ]
      funext i
      fin_cases i <;> simp [h0, h1]
    rwa [this] at hmem
  · refine ⟨(col, false, true), ?_⟩
    have : κ' = κ false true := by
      rw [hκ]
      funext i
      fin_cases i <;> simp [h0, h1]
    rwa [this] at hmem
  · refine ⟨(col, true, false), ?_⟩
    have : κ' = κ true false := by
      rw [hκ]
      funext i
      fin_cases i <;> simp [h0, h1]
    rwa [this] at hmem
  · refine ⟨(col, true, true), ?_⟩
    have : κ' = κ true true := by
      rw [hκ]
      funext i
      fin_cases i <;> simp [h0, h1]
    rwa [this] at hmem

/-! ### The deterministic part -/

/-- **The inner separation step in the half-plane, deterministic part.** Let the frame
configurations of the right, top and left sides have the separation property of Lemma 15 in the
strips of depth `N` along the right half-side (heights `[z₁ + d, z₁ + ρ]`, `d < N`), the top side
and the left half-side (the same heights) of `B_ρ(z)`, and let no arm of either colour run from
`B_N(κ)` to the boundary of `B_ρ(κ)` for the four half-plane corners `κ` of `B_ρ(z)` (the top
corners and the points `(z₀ ± ρ, z₁)` of the line). Then every disjoint family of arms of the
half-plane `{v | z₁ ≤ v₁}` from `B_ρ(z)` to the boundary of `B_R(z)` landing in increasing order,
for a colour sequence with no two consecutive arms of one colour, can be rerouted near `B_ρ(z)` into
a family of arms of the half-plane with the same landing positions that is separated at the inner
boundary (separation `s = 4 √η N`, inner fences of depth `⌊√η N⌋` and half-length `⌊η N⌋`), with
inner positions in `[6ρ + 3 + s, 14ρ + 7 - s]`, at least `s` from the two points of the line. -/
theorem mem_halfInnerSeparatedArmEvent_of_frames {j : ℕ} {σ : Fin j → Bool}
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) {η : ℝ} {N ρ R d : ℕ} (hN : 1 ≤ N)
    (hNρ : N + 2 ≤ ρ) (hd : d < N) (hρR : 2 * ρ + 1 ≤ R) (hsN : 1 ≤ Real.sqrt η * N)
    (Fr Ft Fl : Bool → zdGraph 2 ≃g zdGraph 2)
    (hFr0 : ∀ (c : Bool) (v : LatticeSite 2), Fr c v 0 = v 1 - cond c 1 0)
    (hFr1 : ∀ (c : Bool) (v : LatticeSite 2), Fr c v 1 = -v 0)
    (hFt0 : ∀ (c : Bool) (v : LatticeSite 2), Ft c v 0 = v 0 - cond c 1 0)
    (hFt1 : ∀ (c : Bool) (v : LatticeSite 2), Ft c v 1 = -v 1)
    (hFl0 : ∀ (c : Bool) (v : LatticeSite 2), Fl c v 0 = v 1 - cond c 1 0)
    (hFl1 : ∀ (c : Bool) (v : LatticeSite 2), Fl c v 1 = v 0 - cond c 1 0)
    {Yr Yt Yl : Config (LatticeSite 2)}
    (hYr : Yr ∩ (zdGraph 2).edgeSet = Sym2.map (Fr false) '' dualConfig ω)
    (hYdr : dualConfig Yr = Sym2.map (Fr true) '' (ω ∩ (zdGraph 2).edgeSet))
    (hYt : Yt ∩ (zdGraph 2).edgeSet = Sym2.map (Ft false) '' dualConfig ω)
    (hYdt : dualConfig Yt = Sym2.map (Ft true) '' (ω ∩ (zdGraph 2).edgeSet))
    (hYl : Yl ∩ (zdGraph 2).edgeSet = Sym2.map (Fl false) '' dualConfig ω)
    (hYdl : dualConfig Yl = Sym2.map (Fl true) '' (ω ∩ (zdGraph 2).edgeSet))
    {lor hir lot hit lol hil : LatticeSite 2}
    (hlor : lor = ![z 1 + d, -z 0 - ρ - N]) (hhir : hir = ![z 1 + ρ, -z 0 - ρ])
    (hlot : lot = ![z 0 - ρ - 1, -z 1 - ρ - N]) (hhit : hit = ![z 0 + ρ, -z 1 - ρ])
    (hlol : lol = ![z 1 + d, z 0 - ρ - 1 - N]) (hhil : hil = ![z 1 + ρ, z 0 - ρ - 1])
    (hEr : Yr ∈ {ω | ∀ (ι : Type) [Finite ι] (σ : ι → Bool) (a b : ι → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, cond (σ i)
        (a i 1 = lor 1 ∧ b i 1 = hir 1 ∧ (∀ x ∈ (γ i).support, x ∈ Icc lor hir) ∧
          ∀ e ∈ (γ i).edges, e ∈ ω)
        (a i 1 = lor 1 - 1 ∧ b i 1 = hir 1 ∧
          (∀ x ∈ (γ i).support, x ∈ Icc (![lor 0, lor 1 - 1] : LatticeSite 2)
            ![hir 0 - 1, hir 1]) ∧
          ∀ e ∈ (γ i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
            ∀ x ∈ e, x ∈ Icc lor hir})) →
      (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ i).support, x ∉ (γ k).support) →
      ∃ (b' : ι → LatticeSite 2) (γ' : ∀ i, (zdGraph 2).Walk (a i) (b' i)),
        (∀ i, cond (σ i)
          (a i 1 = lor 1 ∧ b' i 1 = hir 1 ∧ (∀ x ∈ (γ' i).support, x ∈ Icc lor hir) ∧
            ∀ e ∈ (γ' i).edges, e ∈ ω)
          (a i 1 = lor 1 - 1 ∧ b' i 1 = hir 1 ∧
            (∀ x ∈ (γ' i).support, x ∈ Icc (![lor 0, lor 1 - 1] : LatticeSite 2)
              ![hir 0 - 1, hir 1]) ∧
            ∀ e ∈ (γ' i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
              ∀ x ∈ e, x ∈ Icc lor hir})) ∧
        (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ' i).support, x ∉ (γ' k).support) ∧
        (∀ i, ∀ x ∈ (γ' i).support.dropLast, x 1 ≠ hir 1) ∧
        (∀ i k, i ≠ k → 4 * Real.sqrt η * N ≤
          |((2 * b' i 0 + cond (σ i) 0 1 : ℤ) : ℝ) - ((2 * b' k 0 + cond (σ k) 0 1 : ℤ) : ℝ)|) ∧
        (∀ i, 4 * Real.sqrt η * N ≤ ((2 * b' i 0 + cond (σ i) 0 1 - 2 * lor 0 : ℤ) : ℝ) ∧
          4 * Real.sqrt η * N ≤ ((2 * hir 0 - (2 * b' i 0 + cond (σ i) 0 1) : ℤ) : ℝ)) ∧
        ∀ i, ∃ x ∈ (γ' i).support, ∃ l r : LatticeSite 2,
          l 0 = b' i 0 - ⌊η * N⌋₊ ∧ r 0 = b' i 0 + ⌊η * N⌋₊ ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc ![b' i 0 - ⌊η * N⌋₊, hir 1]
              ![b' i 0 + ⌊η * N⌋₊, hir 1 + ⌊Real.sqrt η * N⌋₊]) l r ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc (b' i - (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))
              (b' i + (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))) x l})
    (hEt : Yt ∈ {ω | ∀ (ι : Type) [Finite ι] (σ : ι → Bool) (a b : ι → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, cond (σ i)
        (a i 1 = lot 1 ∧ b i 1 = hit 1 ∧ (∀ x ∈ (γ i).support, x ∈ Icc lot hit) ∧
          ∀ e ∈ (γ i).edges, e ∈ ω)
        (a i 1 = lot 1 - 1 ∧ b i 1 = hit 1 ∧
          (∀ x ∈ (γ i).support, x ∈ Icc (![lot 0, lot 1 - 1] : LatticeSite 2)
            ![hit 0 - 1, hit 1]) ∧
          ∀ e ∈ (γ i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
            ∀ x ∈ e, x ∈ Icc lot hit})) →
      (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ i).support, x ∉ (γ k).support) →
      ∃ (b' : ι → LatticeSite 2) (γ' : ∀ i, (zdGraph 2).Walk (a i) (b' i)),
        (∀ i, cond (σ i)
          (a i 1 = lot 1 ∧ b' i 1 = hit 1 ∧ (∀ x ∈ (γ' i).support, x ∈ Icc lot hit) ∧
            ∀ e ∈ (γ' i).edges, e ∈ ω)
          (a i 1 = lot 1 - 1 ∧ b' i 1 = hit 1 ∧
            (∀ x ∈ (γ' i).support, x ∈ Icc (![lot 0, lot 1 - 1] : LatticeSite 2)
              ![hit 0 - 1, hit 1]) ∧
            ∀ e ∈ (γ' i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
              ∀ x ∈ e, x ∈ Icc lot hit})) ∧
        (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ' i).support, x ∉ (γ' k).support) ∧
        (∀ i, ∀ x ∈ (γ' i).support.dropLast, x 1 ≠ hit 1) ∧
        (∀ i k, i ≠ k → 4 * Real.sqrt η * N ≤
          |((2 * b' i 0 + cond (σ i) 0 1 : ℤ) : ℝ) - ((2 * b' k 0 + cond (σ k) 0 1 : ℤ) : ℝ)|) ∧
        (∀ i, 4 * Real.sqrt η * N ≤ ((2 * b' i 0 + cond (σ i) 0 1 - 2 * lot 0 : ℤ) : ℝ) ∧
          4 * Real.sqrt η * N ≤ ((2 * hit 0 - (2 * b' i 0 + cond (σ i) 0 1) : ℤ) : ℝ)) ∧
        ∀ i, ∃ x ∈ (γ' i).support, ∃ l r : LatticeSite 2,
          l 0 = b' i 0 - ⌊η * N⌋₊ ∧ r 0 = b' i 0 + ⌊η * N⌋₊ ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc ![b' i 0 - ⌊η * N⌋₊, hit 1]
              ![b' i 0 + ⌊η * N⌋₊, hit 1 + ⌊Real.sqrt η * N⌋₊]) l r ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc (b' i - (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))
              (b' i + (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))) x l})
    (hEl : Yl ∈ {ω | ∀ (ι : Type) [Finite ι] (σ : ι → Bool) (a b : ι → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, cond (σ i)
        (a i 1 = lol 1 ∧ b i 1 = hil 1 ∧ (∀ x ∈ (γ i).support, x ∈ Icc lol hil) ∧
          ∀ e ∈ (γ i).edges, e ∈ ω)
        (a i 1 = lol 1 - 1 ∧ b i 1 = hil 1 ∧
          (∀ x ∈ (γ i).support, x ∈ Icc (![lol 0, lol 1 - 1] : LatticeSite 2)
            ![hil 0 - 1, hil 1]) ∧
          ∀ e ∈ (γ i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
            ∀ x ∈ e, x ∈ Icc lol hil})) →
      (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ i).support, x ∉ (γ k).support) →
      ∃ (b' : ι → LatticeSite 2) (γ' : ∀ i, (zdGraph 2).Walk (a i) (b' i)),
        (∀ i, cond (σ i)
          (a i 1 = lol 1 ∧ b' i 1 = hil 1 ∧ (∀ x ∈ (γ' i).support, x ∈ Icc lol hil) ∧
            ∀ e ∈ (γ' i).edges, e ∈ ω)
          (a i 1 = lol 1 - 1 ∧ b' i 1 = hil 1 ∧
            (∀ x ∈ (γ' i).support, x ∈ Icc (![lol 0, lol 1 - 1] : LatticeSite 2)
              ![hil 0 - 1, hil 1]) ∧
            ∀ e ∈ (γ' i).edges, e ∈ dualConfig ω ∩ dualEdge '' {e | e ∈ (zdGraph 2).edgeSet ∧
              ∀ x ∈ e, x ∈ Icc lol hil})) ∧
        (∀ i k, i ≠ k → σ i = σ k → ∀ x ∈ (γ' i).support, x ∉ (γ' k).support) ∧
        (∀ i, ∀ x ∈ (γ' i).support.dropLast, x 1 ≠ hil 1) ∧
        (∀ i k, i ≠ k → 4 * Real.sqrt η * N ≤
          |((2 * b' i 0 + cond (σ i) 0 1 : ℤ) : ℝ) - ((2 * b' k 0 + cond (σ k) 0 1 : ℤ) : ℝ)|) ∧
        (∀ i, 4 * Real.sqrt η * N ≤ ((2 * b' i 0 + cond (σ i) 0 1 - 2 * lol 0 : ℤ) : ℝ) ∧
          4 * Real.sqrt η * N ≤ ((2 * hil 0 - (2 * b' i 0 + cond (σ i) 0 1) : ℤ) : ℝ)) ∧
        ∀ i, ∃ x ∈ (γ' i).support, ∃ l r : LatticeSite 2,
          l 0 = b' i 0 - ⌊η * N⌋₊ ∧ r 0 = b' i 0 + ⌊η * N⌋₊ ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc ![b' i 0 - ⌊η * N⌋₊, hil 1]
              ![b' i 0 + ⌊η * N⌋₊, hil 1 + ⌊Real.sqrt η * N⌋₊]) l r ∧
          cond (σ i) ω (dualConfig ω) ∩ (zdGraph 2).edgeSet ∈ localConn
            (Icc (b' i - (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))
              (b' i + (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))) x l})
    (hcorner : ∀ (c : Bool) (κ : LatticeSite 2), (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) →
      (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) → ω ∉ multiArmEvent ![c] κ N ρ)
    (hω : ω ∈ halfArmEvent σ z ρ R) :
    ω ∈ {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
      (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
      (∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
      (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
      (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
      ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ γ ∧
      ∀ i, 6 * (ρ : ℝ) + 3 + 4 * Real.sqrt η * N ≤ innerPos z ρ (σ i) (γ i) ∧
        (innerPos z ρ (σ i) (γ i) : ℝ) + 4 * Real.sqrt η * N ≤ 14 * ρ + 7} := by
  classical
  obtain ⟨a, b, γ, hγ, hd', hH, ho⟩ := mem_halfArmEvent_iff.1 hω
  have hB : Icc (z - (ρ : LatticeSite 2)) (z + ρ) ⊆
      Icc (z - (R : LatticeSite 2) + 1) (z + R - 1) :=
    Icc_subset_Icc_add_one_sub_one (by omega)
  -- no arm comes near a half-plane corner
  have hcor : ∀ i, ∀ v ∈ (γ i).support, ∀ κ : LatticeSite 2, (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) →
      (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) → ¬(κ 0 - N - cond (σ i) 0 1 ≤ v 0 ∧ v 0 ≤ κ 0 + N ∧
        κ 1 - N - cond (σ i) 0 1 ≤ v 1 ∧ v 1 ≤ κ 1 + N) := by
    intro i v hv κ hκ0 hκ1 hzone
    obtain ⟨hc, hE'⟩ := isArm_iff_cond.1 (hγ i)
    refine hcorner (σ i) κ hκ0 hκ1 (mem_multiArmEvent_one_of_walk (γ i) hE' hv ?_ fun hb => ?_)
    · cases hσi : σ i <;> rw [hσi] at hzone <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at hzone ⊢ <;> omega
    · apply hc.end_notMem
      cases hσi : σ i <;> rw [hσi] at hb <;>
        simp only [Bool.cond_true, Bool.cond_false, mem_Icc_two_iff, Pi.sub_apply, Pi.add_apply,
          Pi.natCast_apply, Pi.one_apply] at hb ⊢ <;> omega
  -- the three sides
  obtain ⟨Pr, hPr1, hPr2, hPr3⟩ := exists_reroute_inner_right_half (η := η) hd (by omega) hsN
    Fr hFr0 hFr1 hlor hhir hYr hYdr hEr hγ hd' hH hcor
  obtain ⟨Pt, hPt1, hPt2, hPt3⟩ := exists_reroute_inner_top_half (η := η) hN (by omega)
    (by omega) hsN Ft hFt0 hFt1 hlot hhit hYt hYdt hEt hγ hd' hH hcor
  obtain ⟨Pl, hPl1, hPl2, hPl3⟩ := exists_reroute_inner_left_half (η := η) hd (by omega) hsN
    Fl hFl0 hFl1 hlol hhil hYl hYdl hEl hγ hd' hH hcor
  -- every arm starts on the right half-side, the top side or the left half-side
  obtain ⟨P, hP⟩ : ∃ P : Fin j → ℤ, P = fun i =>
      if a i 0 = z 0 + ρ then Pr i else if a i 1 = z 1 + ρ then Pt i else Pl i := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin j → ℤ, m = fun i =>
      if a i 0 = z 0 + ρ then 1 else if a i 1 = z 1 + ρ then 2 else 3 := ⟨_, rfl⟩
  have hcase : ∀ i, (a i 0 = z 0 + ρ ∧ P i = Pr i ∧ m i = 1) ∨
      (a i 1 = z 1 + ρ ∧ P i = Pt i ∧ m i = 2) ∨
      (a i 0 = z 0 - ρ - cond (σ i) 0 1 ∧ P i = Pl i ∧ m i = 3) := by
    intro i
    obtain ⟨-, hs⟩ := (hγ i).innerPos_cases hB
    have hHa := hH i (a i) (γ i).start_mem_support
    by_cases h2 : a i 0 = z 0 + ρ
    · exact Or.inl ⟨h2, by rw [hP]; exact ite_eq_left h2, by rw [hm]; exact ite_eq_left h2⟩
    by_cases h3 : a i 1 = z 1 + ρ
    · exact Or.inr (Or.inl ⟨h3, by rw [hP]; exact (ite_eq_right h2).trans (ite_eq_left h3),
        by rw [hm]; exact (ite_eq_right h2).trans (ite_eq_left h3)⟩)
    have h4 : a i 0 = z 0 - ρ - cond (σ i) 0 1 := by
      have hc01 : (0 : ℤ) ≤ cond (σ i) 0 1 := by cases σ i <;> decide
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h h3
      · exact absurd h h2
      · exfalso
        omega
      · exact h
    exact Or.inr (Or.inr ⟨h4, by rw [hP]; exact (ite_eq_right h2).trans (ite_eq_right h3),
      by rw [hm]; exact (ite_eq_right h2).trans (ite_eq_right h3)⟩)
  -- the new arms
  have hnew : ∀ i, ∃ (a' : LatticeSite 2) (Γ : (zdGraph 2).Walk a' (b i)),
      IsArm ω (σ i) z ρ (z - R) (z + R) Γ ∧ (∀ v ∈ Γ.support, z 1 ≤ v 1) ∧
      landingPos (z - R) (z + R) (σ i) Γ = landingPos (z - R) (z + R) (σ i) (γ i) ∧
      innerPos z ρ (σ i) Γ = P i ∧
      HasInnerFence ω (σ i) z ρ ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ Γ := by
    intro i
    rcases hcase i with ⟨hi, hPi, -⟩ | ⟨hi, hPi, -⟩ | ⟨hi, hPi, -⟩ <;> rw [hPi]
    · exact hPr1 i hi
    · exact hPt1 i hi
    · exact hPl1 i hi
  choose a' Γ hΓarm hΓH hΓland hΓin hΓfen using hnew
  -- each inner position lies inside its side, away from the line
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hint : ∀ i, 4 * Real.sqrt η * N ≤ ((P i - m i * (4 * ρ + 2) : ℤ) : ℝ) ∧
      4 * Real.sqrt η * N ≤ (((m i + 1) * (4 * ρ + 2) - P i : ℤ) : ℝ) ∧
      6 * (ρ : ℝ) + 3 + 4 * Real.sqrt η * N ≤ P i ∧
      (P i : ℝ) + 4 * Real.sqrt η * N ≤ 14 * ρ + 7 := by
    intro i
    rcases hcase i with ⟨hi, hPi, hmi⟩ | ⟨hi, hPi, hmi⟩ | ⟨hi, hPi, hmi⟩ <;> rw [hPi, hmi]
    · obtain ⟨h₁, h₂⟩ := hPr3 i hi
      push_cast at h₁ h₂ ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h₁, h₂⟩ := hPt3 i hi
      push_cast at h₁ h₂ ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h₁, h₂⟩ := hPl3 i hi
      push_cast at h₁ h₂ ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hs0 : (0 : ℝ) ≤ 4 * Real.sqrt η * N := by positivity
  have hdiff : ∀ i k, m i < m k → 4 * Real.sqrt η * N ≤ |((P i - P k : ℤ) : ℝ)| := by
    intro i k hik
    obtain ⟨h₁, h₂, -, -⟩ := hint i
    obtain ⟨h₃, h₄, -, -⟩ := hint k
    have hW : ((m i : ℝ) + 1) * (4 * ρ + 2) ≤ (m k : ℝ) * (4 * ρ + 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hik) (by positivity)
    push_cast at h₁ h₂ h₃ h₄ ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨a', b, Γ, hΓarm,
    ArmsDisjoint.of_landingPos_eq_half hσ (by omega) hγ hd' hH ho hΓarm hΓH hΓland, hΓH,
    fun i k hik => ?_, ⟨fun i k hik => ?_, fun i mm => ?_, hΓfen⟩, fun i => ?_⟩
  · simpa only [hΓland] using ho hik
  · rw [hΓin i, hΓin k]
    rcases hcase i with ⟨hi, hPi, hmi⟩ | ⟨hi, hPi, hmi⟩ | ⟨hi, hPi, hmi⟩ <;>
    rcases hcase k with ⟨hk, hPk, hmk⟩ | ⟨hk, hPk, hmk⟩ | ⟨hk, hPk, hmk⟩ <;>
    first
    | (rw [hPi, hPk]; first
        | exact hPr2 i k hi hk hik
        | exact hPt2 i k hi hk hik
        | exact hPl2 i k hi hk hik)
    | exact hdiff i k (by omega)
    | (rw [← neg_sub, Int.cast_neg, abs_neg]; exact hdiff k i (by omega))
  · rw [hΓin i]
    obtain ⟨h₁, h₂, -, -⟩ := hint i
    push_cast at h₁ h₂ ⊢
    rcases le_or_gt (mm : ℤ) (m i) with hmm | hmm
    · have hW : (mm : ℝ) * (4 * ρ + 2) ≤ (m i : ℝ) * (4 * ρ + 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmm) (by positivity)
      exact le_trans (by linarith) (le_abs_self _)
    · have hW : ((m i : ℝ) + 1) * (4 * ρ + 2) ≤ (mm : ℝ) * (4 * ρ + 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmm) (by positivity)
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
  · rw [hΓin i]
    exact ⟨(hint i).2.2.1, (hint i).2.2.2⟩

/-! ### The inner separation step -/

/-- **The inner separation step in the half-plane** (the internal extremities in Nolin's proof of
Theorem 11, for arms of the half-plane, Section 4.6). Let `σ` have no two consecutive arms of one
colour. For every `δ > 0` there are `0 < η ≤ 1 / 256`, an odd width `w ≥ 7` and `N₀` such that,
uniformly over the laws with crossing bounds `c` up to `L`, for every centre `z`, `N₀ ≤ N`,
`2ρ + 1 = wN` and `ρ ≤ L`, there is an event `G` of probability at least `1 - δ`, determined by the
edges inside `B_{2ρ}(z)`, on which no arm of either colour runs from `B_N(κ)` to the boundary of
`B_ρ(κ)` at the four half-plane corners `κ` of `B_ρ(z)`, and on which every family of `j` arms of
the half-plane from `B_ρ(z)` to the boundary of `B_R(z)` (`2ρ + 1 ≤ R`) can be rerouted into a
family of arms of the half-plane landing in the same increasing order, separated at the inner
boundary (`ArmsInnerSeparated`, separation `s = 4 √η N`, fences of depth `⌊√η N⌋` and half-length
`⌊η N⌋`), with inner positions at least `s` from the two points `6ρ + 3` and `14ρ + 7` of the line.

`G` consists of Lemma 15 in the dual lattice on the strip of width `w` along the top side and on the
strips of width `(w - 1) / 2` along the two half-sides (heights `[z₁ + d, z₁ + ρ]`, `N = 2d + 1`),
all with one `η = (1 / (16 · 8^J))²` (`exists_law_separable_ge_strip_of_le` at a common `J`), and of
the absence of the eight one-arm events at the corners. -/
theorem exists_half_inner_separating_event {j : ℕ} (σ : Fin j → Bool)
    (hσ : ∀ i k : Fin j, i.val + 1 = k.val → σ i ≠ σ k) (c : ℕ → ℝ≥0∞) {δ : ℝ≥0∞}
    (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 256 ∧ ∃ w N₀ : ℕ, 7 ≤ w ∧ w % 2 = 1 ∧
      ∀ (q : Sym2 (LatticeSite 2) → unitInterval)
      (L : ℕ∞), CrossingBounds q L c → ∀ (z : LatticeSite 2) (N ρ : ℕ), 2 * ρ + 1 = w * N →
      N₀ ≤ N → (ρ : ℕ∞) ≤ L → ∃ G : Set (Config (LatticeSite 2)), MeasurableSet G ∧
        (∀ ω ω' : Config (LatticeSite 2), ω ∩ {e | ∀ v ∈ e, v ∈ Icc
            (z - ((2 * ρ : ℕ) : LatticeSite 2)) (z + ((2 * ρ : ℕ) : LatticeSite 2))} =
          ω' ∩ {e | ∀ v ∈ e, v ∈ Icc
            (z - ((2 * ρ : ℕ) : LatticeSite 2)) (z + ((2 * ρ : ℕ) : LatticeSite 2))} →
          (ω ∈ G ↔ ω' ∈ G)) ∧
        1 - δ ≤ law q G ∧
        (∀ ω ∈ G, ∀ (col : Bool) (κ : LatticeSite 2), (κ 0 = z 0 - ρ ∨ κ 0 = z 0 + ρ) →
          (κ 1 = z 1 ∨ κ 1 = z 1 + ρ) → ω ∉ multiArmEvent ![col] κ N ρ) ∧
        ∀ R : ℕ, 2 * ρ + 1 ≤ R → ∀ ω ∈ halfArmEvent σ z ρ R ∩ G,
          ω ∈ {ω : Config (LatticeSite 2) | ∃ (a b : Fin j → LatticeSite 2)
            (γ : ∀ i, (zdGraph 2).Walk (a i) (b i)),
            (∀ i, IsArm ω (σ i) z ρ (z - R) (z + R) (γ i)) ∧ ArmsDisjoint σ γ ∧
            (∀ i, ∀ v ∈ (γ i).support, z 1 ≤ v 1) ∧
            (StrictMono fun i => landingPos (z - R) (z + R) (σ i) (γ i)) ∧
            ArmsInnerSeparated ω σ z ρ (4 * Real.sqrt η * N) ⌊Real.sqrt η * N⌋₊ ⌊η * N⌋₊ γ ∧
            ∀ i, 6 * (ρ : ℝ) + 3 + 4 * Real.sqrt η * N ≤ innerPos z ρ (σ i) (γ i) ∧
              (innerPos z ρ (σ i) (γ i) : ℝ) + 4 * Real.sqrt η * N ≤ 14 * ρ + 7} := by
  classical
  -- the one-arm bounds at the corners
  obtain ⟨Ct, at₁, hat, hCt⟩ :=
    exists_law_multiArmEvent_le_rpow (![true] : Fin 1 → Bool) (col := true) ⟨0, rfl⟩ c
  obtain ⟨Cf, af, haf, hCf⟩ :=
    exists_law_multiArmEvent_le_rpow (![false] : Fin 1 → Bool) (col := false) ⟨0, rfl⟩ c
  -- the budget: `δ' = min δ 1 = 16 x`, eight corner events of probability at most `x` and three
  -- side events failing with probability at most `2 x`
  set δ' : ℝ≥0∞ := min δ 1 with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ one_pos
  have hδ'top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set x : ℝ≥0∞ := δ' / 16 with hx
  have hxpos : 0 < x := ENNReal.div_pos_iff.2 ⟨hδ'pos.ne', by norm_num⟩
  have h16 : (16 : ℝ≥0∞) * x = δ' := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  set ε : ℝ := x.toReal with hε
  have hxtop : x ≠ ⊤ := ENNReal.div_ne_top hδ'top (by norm_num)
  have hεpos : 0 < ε := ENNReal.toReal_pos hxpos.ne' hxtop
  have hεx : ENNReal.ofReal ε = x := ENNReal.ofReal_toReal hxtop
  -- the width
  have htend : ∀ C a : ℝ, 0 < a → Filter.Tendsto (fun w : ℕ => C * ((4 : ℝ) / w) ^ a)
      Filter.atTop (nhds 0) := by
    intro C a ha
    have h1 : Filter.Tendsto (fun w : ℕ => (w : ℝ) ^ (-a)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (C * 4 ^ a)
    rw [mul_zero] at h2
    refine h2.congr' (Filter.eventually_atTop.2 ⟨1, fun w hw => ?_⟩)
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    change C * 4 ^ a * (w : ℝ) ^ (-a) = C * (4 / (w : ℝ)) ^ a
    rw [Real.div_rpow (by norm_num) hw'.le, Real.rpow_neg hw'.le]
    ring
  obtain ⟨w₁, hw₁⟩ := Filter.eventually_atTop.1 ((htend Ct at₁ hat).eventually (Iio_mem_nhds hεpos))
  obtain ⟨w₂, hw₂⟩ := Filter.eventually_atTop.1 ((htend Cf af haf).eventually (Iio_mem_nhds hεpos))
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ, w' = w₁ + w₂ + 4 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 2 * w' + 1 := ⟨_, rfl⟩
  have h2x : (0 : ℝ≥0∞) < 2 * x := by positivity
  -- one `η` for the strips of the two widths `w` (top side) and `w'` (half-sides)
  obtain ⟨J₁, hstrip₁⟩ := exists_law_separable_ge_strip_of_le c w (by omega) h2x
  obtain ⟨J₂, hstrip₂⟩ := exists_law_separable_ge_strip_of_le c w' (by omega) h2x
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = max J₁ J₂ := ⟨_, rfl⟩
  have hJ₁ : J₁ ≤ J := by rw [hJ]; exact le_max_left _ _
  have hJ₂ : J₂ ≤ J := by rw [hJ]; exact le_max_right _ _
  obtain ⟨η, hηJ⟩ : ∃ η : ℝ, η = (1 / ((16 * 8 ^ J : ℕ) : ℝ)) ^ 2 := ⟨_, rfl⟩
  have hD16 : (16 : ℝ) ≤ ((16 * 8 ^ J : ℕ) : ℝ) := by
    have : 16 ≤ 16 * 8 ^ J := Nat.le_mul_of_pos_right 16 (by positivity)
    exact_mod_cast this
  have hη : 0 < η := by
    rw [hηJ]
    positivity
  have hη1 : η ≤ 1 / 256 := by
    have h₁ : 1 / ((16 * 8 ^ J : ℕ) : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hD16
    have h₂ : (0 : ℝ) ≤ 1 / ((16 * 8 ^ J : ℕ) : ℝ) := by positivity
    rw [hηJ]
    calc (1 / ((16 * 8 ^ J : ℕ) : ℝ)) ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ h₂ h₁ 2
      _ = 1 / 256 := by norm_num
  have hη1' : η ≤ 1 := hη1.trans (by norm_num)
  refine ⟨η, hη, hη1, w, (16 * 8 ^ J) ^ 2 + w + ⌈1 / η⌉₊ + 3, by omega, by omega,
    fun q L h z N ρ hρ hN hρL => ?_⟩
  -- the scales: `N = 2d + 1` and `ρ = w' N + d`
  have hwN : 9 * N ≤ w * N := Nat.mul_le_mul_right N (by omega)
  have hwN' : w * N = 2 * (w' * N) + N := by
    rw [hw]
    ring
  have hN3 : 3 ≤ N := by omega
  have hNρ : 4 * N ≤ ρ := by omega
  have hNL : (N : ℕ∞) ≤ L := le_trans (Nat.cast_le.2 (by omega)) hρL
  obtain ⟨d, hdN⟩ : ∃ d : ℕ, N = 2 * d + 1 := ⟨N / 2, by omega⟩
  have hρd : ρ = w' * N + d := by omega
  have hηN : 1 ≤ η * N := by
    have h₁ : (1 / η) ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    have h₂ : ((⌈1 / η⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈1 / η⌉₊ ≤ N)
    have h₃ : 1 / η * η = 1 := by field_simp
    nlinarith
  have hsq : η ≤ Real.sqrt η := by
    have := Real.sqrt_le_one.2 hη1'
    have h₁ := Real.mul_self_sqrt hη.le
    nlinarith [Real.sqrt_nonneg η]
  have hsN : 1 ≤ Real.sqrt η * N := le_trans hηN (by gcongr)
  have hMN : ⌊Real.sqrt η * N⌋₊ ≤ N := Nat.floor_le_of_le (by
    have := Real.sqrt_le_one.2 hη1'
    have h₂ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith)
  have hKN : ⌊η * N⌋₊ ≤ N := Nat.floor_le_of_le (by
    have h₂ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith)
  have hρZ : (2 * ρ + 1 : ℤ) = (w : ℤ) * N := by exact_mod_cast hρ
  have hρZ' : (ρ : ℤ) = (w' : ℤ) * N + d := by exact_mod_cast hρd
  -- the dual lattice and the three frames
  obtain ⟨Φ, hΦ, hΦdet, hΦlaw⟩ := exists_measurableEquiv_dualConfig
  obtain ⟨q', hq'map, hq'CB⟩ := hΦlaw q
  have hCB' := hq'CB L c h
  obtain ⟨Fdr, For, hFr0, hFr1, hFrs, gr, hgr, hgor⟩ := exists_frame_right
  obtain ⟨Fdt, Fot, hFt0, hFt1, hFts, gt, hgt, hgot⟩ := exists_frame_top
  obtain ⟨Fdl, Fol, hFl0, hFl1, hFls, gl, hgl, hgol⟩ := exists_frame_left
  -- the strip events in the frames
  obtain ⟨EV, hEV⟩ : ∃ EV : LatticeSite 2 → LatticeSite 2 → Set (Config (LatticeSite 2)),
      EV = fun lo hi : LatticeSite 2 => {ω | ∀ (ι : Type) [Finite ι] (σ : ι → Bool)
        (a b : ι → LatticeSite 2)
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
                (b' i + (⌊Real.sqrt η * N⌋₊ : LatticeSite 2))) x l} := ⟨_, rfl⟩
  -- the box of the annulus `B_{2ρ}(z)` that determines everything
  set D : Set (Sym2 (LatticeSite 2)) := {e | ∀ v ∈ e, v ∈ Icc
    (z - ((2 * ρ : ℕ) : LatticeSite 2)) (z + ((2 * ρ : ℕ) : LatticeSite 2))} with hD
  have hDfin : D.Finite := finite_setOf_forall_mem (Set.finite_Icc _ _)
  -- a side event is determined by `D` when the frame box lies in `B_{2ρ}(z)`
  have hdetS : ∀ (Fd : zdGraph 2 ≃g zdGraph 2) (lo hi : LatticeSite 2),
      lo 1 + ⌊Real.sqrt η * N⌋₊ ≤ hi 1 →
      (∀ u ∈ Icc (![lo 0 - ⌊Real.sqrt η * N⌋₊ - ⌊η * N⌋₊ - 1, lo 1 - 1] : LatticeSite 2)
          ![hi 0 + ⌊Real.sqrt η * N⌋₊ + ⌊η * N⌋₊ + 1, hi 1 + ⌊Real.sqrt η * N⌋₊ + 1],
        Fd.symm u ∈ Icc (z - ((2 * ρ : ℕ) : LatticeSite 2))
          (z + ((2 * ρ : ℕ) : LatticeSite 2) - 1)) →
      ∀ ω ω' : Config (LatticeSite 2), ω ∩ D = ω' ∩ D →
        (ω ∈ {ω | Sym2.map Fd '' Φ ω ∈ EV lo hi} ↔ ω' ∈ {ω | Sym2.map Fd '' Φ ω ∈ EV lo hi}) := by
    intro Fd lo hi hM hbox ω ω' hωω'
    have hΦω := hΦdet (z - ((2 * ρ : ℕ) : LatticeSite 2)) (z + ((2 * ρ : ℕ) : LatticeSite 2) - 1)
      ω ω' (by rwa [sub_add_cancel])
    refine image_sym2Map_mem_iff_of_inter_eq Fd.toEquiv (W := {e : Sym2 (LatticeSite 2) | ∀ v ∈ e,
      v ∈ Icc (![lo 0 - ⌊Real.sqrt η * N⌋₊ - ⌊η * N⌋₊ - 1, lo 1 - 1] : LatticeSite 2)
        ![hi 0 + ⌊Real.sqrt η * N⌋₊ + ⌊η * N⌋₊ + 1, hi 1 + ⌊Real.sqrt η * N⌋₊ + 1]})
      (fun X X' hXX' => ?_) ?_
    · rw [hEV]
      exact ⟨fun h' => mem_separable_strip_of_inter_eq hM hXX' h',
        fun h' => mem_separable_strip_of_inter_eq hM hXX'.symm h'⟩
    · have hsub : Sym2.map Fd.toEquiv.symm '' {e : Sym2 (LatticeSite 2) | ∀ v ∈ e, v ∈ Icc
          (![lo 0 - ⌊Real.sqrt η * N⌋₊ - ⌊η * N⌋₊ - 1, lo 1 - 1] : LatticeSite 2)
          ![hi 0 + ⌊Real.sqrt η * N⌋₊ + ⌊η * N⌋₊ + 1, hi 1 + ⌊Real.sqrt η * N⌋₊ + 1]} ⊆
          {e | ∀ v ∈ e, v ∈ Icc (z - ((2 * ρ : ℕ) : LatticeSite 2))
            (z + ((2 * ρ : ℕ) : LatticeSite 2) - 1)} := by
        rintro _ ⟨e', he', rfl⟩ v hv
        obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hv
        exact hbox u (he' u hu)
      ext e
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨((Set.ext_iff.1 hΦω e).1 ⟨h₁, hsub h₂⟩).1, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨((Set.ext_iff.1 hΦω e).2 ⟨h₁, hsub h₂⟩).1, h₂⟩
  -- the three side events: the half-sides at the heights `[z₁ + d, z₁ + ρ]`, the top side
  obtain ⟨Er, hEr⟩ : ∃ E : Set (Config (LatticeSite 2)), E = {ω | Sym2.map Fdr '' Φ ω ∈
      EV ![z 1 + d, -z 0 - ρ - N] ![z 1 + ρ, -z 0 - ρ]} := ⟨_, rfl⟩
  obtain ⟨Et, hEt⟩ : ∃ E : Set (Config (LatticeSite 2)), E = {ω | Sym2.map Fdt '' Φ ω ∈
      EV ![z 0 - ρ - 1, -z 1 - ρ - N] ![z 0 + ρ, -z 1 - ρ]} := ⟨_, rfl⟩
  obtain ⟨El, hEl⟩ : ∃ E : Set (Config (LatticeSite 2)), E = {ω | Sym2.map Fdl '' Φ ω ∈
      EV ![z 1 + d, z 0 - ρ - 1 - N] ![z 1 + ρ, z 0 - ρ - 1]} := ⟨_, rfl⟩
  have hdr : ∀ ω ω' : Config (LatticeSite 2), ω ∩ D = ω' ∩ D → (ω ∈ Er ↔ ω' ∈ Er) := by
    rw [hEr]
    refine hdetS Fdr _ _ (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)
      fun u hu => ?_
    rw [hFrs]
    rw [mem_Icc_two_iff] at hu ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply,
      Pi.natCast_apply, Pi.one_apply] at hu ⊢
    push_cast
    omega
  have hdt : ∀ ω ω' : Config (LatticeSite 2), ω ∩ D = ω' ∩ D → (ω ∈ Et ↔ ω' ∈ Et) := by
    rw [hEt]
    refine hdetS Fdt _ _ (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)
      fun u hu => ?_
    rw [hFts]
    rw [mem_Icc_two_iff] at hu ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply,
      Pi.natCast_apply, Pi.one_apply] at hu ⊢
    push_cast
    omega
  have hdl : ∀ ω ω' : Config (LatticeSite 2), ω ∩ D = ω' ∩ D → (ω ∈ El ↔ ω' ∈ El) := by
    rw [hEl]
    refine hdetS Fdl _ _ (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)
      fun u hu => ?_
    rw [hFls]
    rw [mem_Icc_two_iff] at hu ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply,
      Pi.natCast_apply, Pi.one_apply] at hu ⊢
    push_cast
    omega
  have hmeas : ∀ E : Set (Config (LatticeSite 2)),
      (∀ ω ω' : Config (LatticeSite 2), ω ∩ D = ω' ∩ D → (ω ∈ E ↔ ω' ∈ E)) → MeasurableSet E :=
    fun E hE => measurableSet_of_determined_finite hDfin fun ω =>
      hE ω (ω ∩ D) (by rw [inter_assoc, inter_self])
  -- their probabilities
  have hprof : ∀ (Fd : zdGraph 2 ≃g zdGraph 2) (f : LatticeSite 2 → LatticeSite 2),
      (∀ v, Fd.symm v = f v) →
      (fun e => q' (Sym2.map Fd.symm e)) = fun e => q' (Sym2.map f e) := fun Fd f hf =>
    funext fun e => by rw [show (⇑Fd.symm : LatticeSite 2 → LatticeSite 2) = f from funext hf]
  have hcompl : ∀ E : Set (Config (LatticeSite 2)), MeasurableSet E → 1 - 2 * x ≤ law q E →
      law q Eᶜ ≤ 2 * x := fun E hE hl => by
    rw [prob_compl_eq_one_sub hE]
    exact tsub_le_iff_right.2 (by rw [add_comm]; exact tsub_le_iff_right.1 hl)
  have hlr : law q Erᶜ ≤ 2 * x := by
    refine hcompl _ (hmeas _ hdr) ?_
    rw [hEr, law_frame_apply hq'map Fdr, hprof Fdr _ hFrs, hEV]
    have hCB : CrossingBounds (fun e => q' (Sym2.map (fun v : LatticeSite 2 => ![0 - v 1, v 0]) e))
        L c := by
      have h₁ := hCB'.swap.reflect
      have h₂ : (fun e => (fun e' => q' (Sym2.map (fun v : LatticeSite 2 => ![v 1, v 0]) e'))
          (Sym2.map (fun v : LatticeSite 2 => ![v 0, 0 - v 1]) e)) =
          fun e => q' (Sym2.map (fun v : LatticeSite 2 => ![0 - v 1, v 0]) e) := by
        funext e
        simp only [Sym2.map_map]
        congr 2
      rwa [h₂] at h₁
    exact hstrip₂ J hJ₂ η hηJ _ L hCB _ _ N (by simp only [Matrix.cons_val_zero]; omega)
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega) (by omega) hNL
  have hlt : law q Etᶜ ≤ 2 * x := by
    refine hcompl _ (hmeas _ hdt) ?_
    rw [hEt, law_frame_apply hq'map Fdt, hprof Fdt _ hFts, hEV]
    exact hstrip₁ J hJ₁ η hηJ _ L hCB'.reflect _ _ N (by simp only [Matrix.cons_val_zero]; omega)
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega) (by omega) hNL
  have hll : law q Elᶜ ≤ 2 * x := by
    refine hcompl _ (hmeas _ hdl) ?_
    rw [hEl, law_frame_apply hq'map Fdl, hprof Fdl _ hFls, hEV]
    exact hstrip₂ J hJ₂ η hηJ _ L hCB'.swap _ _ N (by simp only [Matrix.cons_val_zero]; omega)
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega) (by omega) hNL
  -- the corner events at the four half-plane corners
  obtain ⟨κ, hκ⟩ : ∃ κ : Bool → Bool → LatticeSite 2, κ = fun s₀ s₁ =>
      ![if s₀ then z 0 + ρ else z 0 - ρ, if s₁ then z 1 + ρ else z 1] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set (Config (LatticeSite 2)),
      B = ⋃ t : Bool × Bool × Bool, multiArmEvent ![t.1] (κ t.2.1 t.2.2) N ρ := ⟨_, rfl⟩
  have hratio : ((N : ℝ) + 1) / ((ρ : ℝ) + 1) ≤ 4 / (w : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < w))]
    have h₁ : ((w : ℝ) * N) = 2 * ρ + 1 := by exact_mod_cast hρ.symm
    have h₂ : (w : ℝ) ≤ (w : ℝ) * N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
    nlinarith
  have hgen : ∀ (C a : ℝ), 0 < a → C * ((4 : ℝ) / w) ^ a < ε →
      ∀ A : Set (Config (LatticeSite 2)),
      (law q).real A ≤ C * (((N : ℝ) + 1) / ((ρ : ℝ) + 1)) ^ a → law q A ≤ x := by
    intro C a ha hCa A hA
    have hmono : (((N : ℝ) + 1) / ((ρ : ℝ) + 1)) ^ a ≤ ((4 : ℝ) / w) ^ a :=
      Real.rpow_le_rpow (by positivity) hratio ha.le
    have hle : (law q).real A ≤ ε := by
      rcases le_or_gt 0 C with hC | hC
      · nlinarith [mul_le_mul_of_nonneg_left hmono hC]
      · have : 0 ≤ (((N : ℝ) + 1) / ((ρ : ℝ) + 1)) ^ a := by positivity
        nlinarith
    rw [← ofReal_measureReal, ← hεx]
    exact ENNReal.ofReal_le_ofReal hle
  have hcorP : ∀ t : Bool × Bool × Bool,
      law q (multiArmEvent ![t.1] (κ t.2.1 t.2.2) N ρ) ≤ x := by
    rintro ⟨col, s₀, s₁⟩
    cases col
    · exact hgen Cf af haf (hw₂ w (by omega)) _ (hCf q L h _ N ρ hρL)
    · exact hgen Ct at₁ hat (hw₁ w (by omega)) _ (hCt q L h _ N ρ hρL)
  have hlB : law q B ≤ 8 * x := by
    rw [hB]
    calc law q (⋃ t : Bool × Bool × Bool, multiArmEvent ![t.1] (κ t.2.1 t.2.2) N ρ)
        ≤ ∑ t : Bool × Bool × Bool, law q (multiArmEvent ![t.1] (κ t.2.1 t.2.2) N ρ) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _t : Bool × Bool × Bool, x := Finset.sum_le_sum fun t _ => hcorP t
      _ = 8 * x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_bool, nsmul_eq_mul]
          norm_num
  have hBm : MeasurableSet B := by
    rw [hB]
    exact MeasurableSet.iUnion fun t => measurableSet_multiArmEvent _ _ _ _
  have hdB : ∀ ω ω' : Config (LatticeSite 2), ω ∩ D = ω' ∩ D → (ω ∈ B ↔ ω' ∈ B) := by
    intro ω ω' hωω'
    rw [hB, mem_iUnion, mem_iUnion]
    refine exists_congr fun t => mem_multiArmEventTo_iff_of_inter_eq (fun v hv => ?_) hωω'
    have := mem_Icc_two_iff.1 hv.1
    rw [mem_Icc_two_iff]
    rw [hκ] at this
    obtain ⟨col, s₀, s₁⟩ := t
    cases s₀ <;> cases s₁ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.add_apply, Pi.natCast_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at this ⊢ <;> push_cast <;> omega
  -- no arm at a half-plane corner off `B`
  have hcorG : ∀ ω : Config (LatticeSite 2), ω ∉ B → ∀ (col : Bool) (κ' : LatticeSite 2),
      (κ' 0 = z 0 - ρ ∨ κ' 0 = z 0 + ρ) → (κ' 1 = z 1 ∨ κ' 1 = z 1 + ρ) →
      ω ∉ multiArmEvent ![col] κ' N ρ := notMem_multiArmEvent_corner_half_of_notMem hκ hB
  -- the separating event
  have hGm : MeasurableSet (Bᶜ ∩ (Er ∩ Et ∩ El)) :=
    hBm.compl.inter (((hmeas _ hdr).inter (hmeas _ hdt)).inter (hmeas _ hdl))
  refine ⟨Bᶜ ∩ (Er ∩ Et ∩ El), hGm, fun ω ω' hωω' => ?_, ?_, fun ω hω => hcorG ω hω.1,
    fun R hR ω hω => ?_⟩
  · simp only [mem_inter_iff, mem_compl_iff]
    rw [hdB ω ω' hωω', hdr ω ω' hωω', hdt ω ω' hωω', hdl ω ω' hωω']
  · -- the budget of the plane with an empty fourth side
    have hGm' : MeasurableSet (Bᶜ ∩ (Er ∩ Et ∩ El ∩ univ)) := by
      rw [inter_univ]
      exact hGm
    have hu : law q univᶜ ≤ 2 * x := by
      rw [compl_univ, measure_empty]
      exact zero_le
    have hG := one_sub_le_measure_compl_inter hGm' hlB hlr hlt hll hu h16
    rw [inter_univ] at hG
    exact le_trans (tsub_le_tsub_left (min_le_left _ _) _) hG
  · obtain ⟨hA, hnB, ⟨hr, ht⟩, hl⟩ := hω
    rw [hEr, mem_ofPred_eq, hEV] at hr
    rw [hEt, mem_ofPred_eq, hEV] at ht
    rw [hEl, mem_ofPred_eq, hEV] at hl
    obtain ⟨hYr, hYdr⟩ := frame_relations hΦ Fdr For gr hgr hgor ω
    obtain ⟨hYt, hYdt⟩ := frame_relations hΦ Fdt Fot gt hgt hgot ω
    obtain ⟨hYl, hYdl⟩ := frame_relations hΦ Fdl Fol gl hgl hgol ω
    exact mem_halfInnerSeparatedArmEvent_of_frames hσ (by omega) (by omega) (by omega) hR hsN
      (fun c => cond c For Fdr) (fun c => cond c Fot Fdt) (fun c => cond c Fol Fdl) hFr0 hFr1
      hFt0 hFt1 hFl0 hFl1 hYr hYdr hYt hYdt hYl hYdl rfl rfl rfl rfl rfl rfl hr ht hl
      (hcorG ω hnB) hA

end PercLib.Models.Planar
