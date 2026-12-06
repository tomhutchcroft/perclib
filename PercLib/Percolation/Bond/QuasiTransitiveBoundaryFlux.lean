/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors

Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/Percolation/QuasiTransitiveSharpness.lean
at revision 642cfe616ff9cac7357068d0bb3f4043ef4a7be6.
Adapts the finite-orbit contraction step to PercLib’s root thresholds and bond boundary flux.
-/
module

public import Mathlib.Algebra.Order.Group.Action.End
public import PercLib.Percolation.Bond.HomogeneousSharpness
public import PercLib.Percolation.Bond.RootIndependence

/-!
# Uniform boundary-flux contraction on quasi-transitive graphs

For homogeneous bond percolation on a connected locally finite graph with finitely many
automorphism orbits, every intensity below the root critical intensity admits uniformly bounded
finite contracting sets.  Both the radius and the contraction constant are chosen before the
root.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

private theorem indicator_edgeSet_invariant (G : SimpleGraph V) (f : G ≃g G) (e : Sym2 V) :
    G.edgeSet.indicator (1 : Sym2 V → ℝ≥0) (Sym2.map f.toEquiv e) =
      G.edgeSet.indicator 1 e := by
  have h : Sym2.map f.toEquiv e ∈ G.edgeSet ↔ e ∈ G.edgeSet := f.map_mem_edgeSet_iff
  by_cases he : e ∈ G.edgeSet
  · rw [Set.indicator_of_mem he, Set.indicator_of_mem (h.2 he)]
    rfl
  · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem (mt h.1 he)]

open Classical in
/-- On a connected locally finite graph with finitely many automorphism orbits, every intensity
below the root critical intensity has uniformly bounded finite contracting sets at every root. -/
theorem exists_uniform_boundaryFlux_lt_one_of_finite_orbits (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected)
    [Finite (MulAction.orbitRel.Quotient (G ≃g G) V)] (o : V) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < rootCriticalIntensity (G.edgeSet.indicator 1) o) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ a : ℝ≥0, 0 < a ∧ a < 1 ∧ ∀ x : V, ∃ S : Finset V,
      x ∈ S ∧ (∀ y ∈ S, G.edist x y < (L : ℕ∞)) ∧
        boundaryFlux (intensityProfile (G.edgeSet.indicator 1) β) S x ≤ a := by
  let _ : Countable V := hconn.countable
  let J : Sym2 V → ℝ≥0 := G.edgeSet.indicator 1
  have hrow : ∀ u, Summable fun v => (J s(u, v) : ℝ) :=
    summable_indicator_edgeSet_of_locallyFinite G
  have hsupp : (SimpleGraph.fromEdgeSet {e | 0 < J e}).Preconnected := by
    have hset : {e | 0 < J e} = G.edgeSet := by
      ext e
      change 0 < G.edgeSet.indicator (1 : Sym2 V → ℝ≥0) e ↔ e ∈ G.edgeSet
      by_cases he : e ∈ G.edgeSet
      · rw [Set.indicator_of_mem he]
        exact ⟨fun _ => he, fun _ => by norm_num⟩
      · rw [Set.indicator_of_notMem he]
        simp [he]
    rw [hset, SimpleGraph.fromEdgeSet_edgeSet]
    exact hconn.preconnected
  have h_exists_S : ∀ v : V, ∃ S : Finset V, v ∈ S ∧
      boundaryFlux (intensityProfile J β) S v < 1 := fun v => by
    have hβv : (β : ℝ≥0∞) < rootCriticalIntensity J v := by
      rw [← rootCriticalIntensity_eq_of_preconnected J hsupp o v]
      exact hβ
    have hβsup : (β : ℝ≥0∞) <
        sSup ((↑) '' {γ : ℝ≥0 | ∃ S : Finset V, v ∈ S ∧
          boundaryFlux (intensityProfile J γ) S v < 1}) :=
      hβv.trans_le (rootCriticalIntensity_le_sSup_boundaryFlux_lt_one J hrow v)
    rw [lt_sSup_iff] at hβsup
    obtain ⟨_, ⟨γ, ⟨S, hvS, hS⟩, rfl⟩, hβγ⟩ := hβsup
    refine ⟨S, hvS, (monotone_boundaryFlux_intensity J S v ?_).trans_lt hS⟩
    exact ENNReal.coe_le_coe.1 hβγ.le
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  let finQ : Fintype Q := Fintype.ofFinite Q
  let S_of : Q → Finset V := fun q => (h_exists_S q.out).choose
  let flux : Q → ℝ≥0∞ := fun q => boundaryFlux (intensityProfile J β) (S_of q) q.out
  have hflux_lt : ∀ q : Q, flux q < 1 := fun q => (h_exists_S q.out).choose_spec.2
  have hflux_ne_top : ∀ q : Q, flux q ≠ ⊤ := fun q => (hflux_lt q).ne_top
  let a₀ : ℝ≥0 := Finset.univ.sup fun q : Q => (flux q).toNNReal
  have ha₀_lt : a₀ < 1 := by
    rw [Finset.sup_lt_iff (by norm_num : (0 : ℝ≥0) < 1)]
    intro q _
    apply ENNReal.coe_lt_coe.1
    rw [ENNReal.coe_toNNReal (hflux_ne_top q)]
    exact hflux_lt q
  let a : ℝ≥0 := max (1 / 2) a₀
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha_lt : a < 1 := max_lt (by norm_num) ha₀_lt
  let rad_of : Q → ℕ := fun q => (S_of q).sup (G.dist q.out)
  let L : ℕ := Finset.univ.sup rad_of + 1
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (Nat.succ_ne_zero _)
  refine ⟨L, hL, a, ha_pos, ha_lt, fun v => ?_⟩
  let q : Q := Quotient.mk (MulAction.orbitRel (G ≃g G) V) v
  obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq q)
  have hinv : f.symm q.out = v := by
    change f v = q.out at hf
    rw [← hf, RelIso.symm_apply_apply]
  refine ⟨(S_of q).map f.symm.toEquiv.toEmbedding,
    Finset.mem_map.mpr ⟨q.out, (h_exists_S q.out).choose_spec.1, hinv⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change G.edist v (f.symm z) < (L : ℕ∞)
    have hedist : G.edist v (f.symm z) = G.edist q.out z := by
      rw [← hinv]
      exact f.symm.edist_eq q.out z
    rw [hedist, ← (hconn q.out z).coe_dist_eq_edist]
    have hrad : G.dist q.out z ≤ rad_of q := Finset.le_sup hz
    have hmax : rad_of q ≤ Finset.univ.sup rad_of := Finset.le_sup (Finset.mem_univ q)
    norm_cast
    omega
  · have hmap := boundaryFlux_map_le J f.symm.toEquiv
      (indicator_edgeSet_invariant G f.symm) β (S_of q) q.out
    change boundaryFlux (intensityProfile J β) _ (f.symm q.out) ≤ _ at hmap
    rw [hinv] at hmap
    change boundaryFlux (intensityProfile J β) _ v ≤ (a : ℝ≥0∞)
    refine hmap.trans ?_
    calc
      flux q = ((flux q).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal (hflux_ne_top q)).symm
      _ ≤ (a₀ : ℝ≥0∞) := ENNReal.coe_le_coe.2 (by
        change (flux q).toNNReal ≤ Finset.univ.sup fun r : Q => (flux r).toNNReal
        exact Finset.le_sup (f := fun r : Q => (flux r).toNNReal) (Finset.mem_univ q))
      _ ≤ (a : ℝ≥0∞) := ENNReal.coe_le_coe.2 (le_max_right _ _)

open Classical in
/-- Probability-parameter form of uniform boundary-flux contraction below the homogeneous root
threshold. -/
theorem exists_uniform_boundaryFlux_lt_one_of_lt_homogeneous_threshold (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected)
    [Finite (MulAction.orbitRel.Quotient (G ≃g G) V)] (o : V) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < sInf ({r ∈ Icc (0 : ℝ) 1 |
      0 < (law (homogeneousProfile G (projIcc 0 1 zero_le_one r))).real
        {ω | (cluster ω o).Infinite}} ∪ {1})) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ a : ℝ≥0, 0 < a ∧ a < 1 ∧ ∀ x : V, ∃ S : Finset V,
      x ∈ S ∧ (∀ y ∈ S, G.edist x y < (L : ℕ∞)) ∧
        boundaryFlux (homogeneousProfile G (projIcc 0 1 zero_le_one p)) S x ≤ a := by
  let _ : Countable V := hconn.countable
  have hp1 : p < 1 :=
    hp.trans_le (csInf_le (bddBelow_homogeneous_threshold_set G o) (Or.inr rfl))
  have hβ := lt_rootCriticalIntensity_of_lt_sInf G o hp0 hp
  obtain ⟨L, hL, a, ha0, ha1, hcontract⟩ :=
    exists_uniform_boundaryFlux_lt_one_of_finite_orbits G hconn o hβ
  refine ⟨L, hL, a, ha0, ha1, fun x => ?_⟩
  obtain ⟨S, hxS, hrad, hflux⟩ := hcontract x
  refine ⟨S, hxS, hrad, ?_⟩
  rwa [homogeneousProfile_eq_intensityProfile G hp0 hp1]

end PercLib.Percolation.Bond
