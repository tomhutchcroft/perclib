/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PercLib.Percolation.Bond.IndependentLayer.IntensityForm
public import PercLib.Percolation.Bond.MomentTransport
public import PercLib.Percolation.Bond.SusceptibilityContinuity
public import PercLib.Percolation.Bond.TreeGraph.Moments
public import PercLib.Probability.SizeBias

/-!
# The capped mean of the root cluster

The lower bound uses a finite susceptibility level at or before the target intensity,
with no restriction on the susceptibility at the target itself.

## Main results

* `lintegral_min_encard_cluster_ge` bounds the capped mean at every finite intensity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.Percolation.Bond

variable {V : Type*} [Countable V]

/-- Every finite susceptibility level between one and the target value is attained. -/
private theorem exists_intensity_le_of_susceptibility_level
    {J : Sym2 V → ℝ≥0} {o : V}
    (hJ : ∀ x, ∃ φ : V ≃ V, φ o = x ∧ ∀ e, J (Sym2.map φ e) = J e)
    (hL : rowSum (fun e => (J e : ℝ≥0∞)) o < ⊤)
    (β : ℝ≥0) {a : ℝ≥0∞} (ha : 1 ≤ a) (ha' : a < ⊤)
    (hβ : a ≤ chi (intensityProfile J β) o) :
    ∃ s ≤ β, chi (intensityProfile J s) o = a := by
  let f (s : ℝ≥0) := chi (intensityProfile J s) o
  let S := Iic β ∩ f ⁻¹' Iic a
  have hS : IsClosed S :=
    isClosed_Iic.inter ((lowerSemicontinuous_chi_intensity J o).isClosed_preimage a)
  have hne : S.Nonempty :=
    ⟨0, (show (0 : ℝ≥0) ≤ β from bot_le), by simpa [f, chi_intensity_zero] using ha⟩
  have hbdd : BddAbove S := ⟨β, fun _ hx => hx.1⟩
  let s := sSup S
  have hs : s ∈ S := hS.csSup_mem hne hbdd
  have hsb : s ≤ β := hs.1
  have hsa : f s ≤ a := hs.2
  refine ⟨s, hsb, hsa.antisymm ?_⟩
  by_contra! hstrict
  have hsβ : s < β := lt_of_le_of_ne hsb (fun h => hstrict.not_ge (h ▸ hβ))
  have hf : f s < ⊤ := hsa.trans_lt ha'
  have ha0 : a ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have hratio : f s / a < 1 :=
    (ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha'.ne)).2 (by simpa using hstrict)
  let K := rowSum (fun e => (J e : ℝ≥0∞)) o * f s
  let δ := 1 - f s / a
  have hδ : 0 < δ := tsub_pos_of_lt hratio
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top hL.ne hf.ne
  have hbound : 0 < min ((β - s : ℝ≥0) : ℝ≥0∞) (δ / K) := by
    exact lt_min (by exact_mod_cast (tsub_pos_of_lt hsβ)) (ENNReal.div_pos hδ.ne' hK)
  obtain ⟨ε, hε0, hε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hbound
  have he₁ : (ε : ℝ≥0∞) < ((β - s : ℝ≥0) : ℝ≥0∞) := hε.trans_le (min_le_left _ _)
  have he₂ : (ε : ℝ≥0∞) < δ / K := hε.trans_le (min_le_right _ _)
  have hδle : δ ≤ 1 := tsub_le_self
  have hεsmall : (ε : ℝ≥0∞) < K⁻¹ := he₂.trans_le
    (by rw [← one_div]; exact ENNReal.div_le_div_right hδle K)
  have hstep : f (s + ε) ≤ f s / (1 - (ε : ℝ≥0∞) * K) := by
    simpa only [K, mul_assoc] using chi_intensity_add_le hJ hL hf hεsmall
  have hεK : (ε : ℝ≥0∞) * K < δ := ENNReal.mul_lt_of_lt_div he₂
  have hden : f s / a ≤ 1 - (ε : ℝ≥0∞) * K := by
    apply ENNReal.le_sub_of_add_le_right ((hεK.trans_le hδle).trans ENNReal.one_lt_top).ne
    calc
      f s / a + (ε : ℝ≥0∞) * K ≤ f s / a + δ := add_le_add_right hεK.le _
      _ = 1 := add_comm _ _ |>.trans (tsub_add_cancel_of_le hratio.le)
  have hnext : f (s + ε) ≤ a := hstep.trans (ENNReal.div_le_of_le_mul (by
    calc
      f s = f s / a * a := (ENNReal.div_mul_cancel ha0 ha'.ne).symm
      _ ≤ (1 - (ε : ℝ≥0∞) * K) * a := mul_le_mul' hden le_rfl
      _ = a * (1 - (ε : ℝ≥0∞) * K) := mul_comm _ _))
  have hε' : ε ≤ β - s := by exact_mod_cast he₁.le
  have hsum : s + ε ≤ β := by
    calc
      s + ε ≤ s + (β - s) := add_le_add_right hε' s
      _ = β := add_comm _ _ |>.trans (tsub_add_cancel_of_le hsb)
  have hs' : s + ε ∈ S := ⟨hsum, hnext⟩
  exact (not_lt_of_ge (le_csSup hbdd hs')) (lt_add_of_pos_right s (by exact_mod_cast hε0))

/-- The capped root-cluster mean is finite and at least half the minimum of susceptibility
and the square-root cap scale. The cluster cardinality is extended, so this also applies at
intensities for which the susceptibility is infinite. -/
theorem lintegral_min_encard_cluster_ge
    (J : Sym2 V → ℝ≥0) (o : V)
    (hJ : ∀ x, ∃ φ : V ≃ V, φ o = x ∧ ∀ e, J (Sym2.map φ e) = J e)
    (hL : rowSum (fun e => (J e : ℝ≥0∞)) o < ⊤)
    (β : ℝ≥0) (m : ℝ) (hm : 1 ≤ m) :
    let X := fun ω : Config V => ((cluster ω o).encard : ℝ≥0∞)
    let A := ∫⁻ ω, min (X ω) (ENNReal.ofReal m) ∂law (intensityProfile J β)
    A < ⊤ ∧ (2 : ℝ≥0∞)⁻¹ *
      min (chi (intensityProfile J β) o) (ENNReal.ofReal (Real.sqrt (m / 2))) ≤ A := by
  intro X A
  let a := ENNReal.ofReal (Real.sqrt (m / 2))
  have ha' : a < ⊤ := ENNReal.ofReal_lt_top
  have hA : A ≤ ENNReal.ofReal m :=
    (lintegral_mono (fun _ => min_le_right _ _)).trans_eq (by simp)
  refine ⟨hA.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  by_cases hm2 : 2 ≤ m
  · have ha : 1 ≤ a := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (by linarith))
    have hscale : (2 : ℝ≥0∞) * a ^ 2 = ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    let c := min (chi (intensityProfile J β) o) a
    have hc : 1 ≤ c := le_min (one_le_chi _ _) ha
    have hc' : c < ⊤ := (min_le_right _ _).trans_lt ha'
    obtain ⟨s, hs, hsc⟩ := exists_intensity_le_of_susceptibility_level hJ hL β hc hc'
      (min_le_left _ _)
    have hχ : (∫⁻ ω, X ω ∂law (intensityProfile J s)) = c := hsc
    have hsq : (∫⁻ ω, X ω ^ 2 ∂law (intensityProfile J s)) ≤ c * c ^ 2 := by
      have h := lintegral_encard_pow_le (intensityProfile J s) (chi_intensity_le_root hJ s) 2
        (by decide) o
      rw [hsc] at h
      simpa [X, Nat.doubleFactorial] using h
    have hthr : 2 * (∫⁻ ω, X ω ^ 2 ∂law (intensityProfile J s)) /
        (∫⁻ ω, X ω ∂law (intensityProfile J s)) ≤ ENNReal.ofReal m := by
      rw [hχ]
      apply ENNReal.div_le_of_le_mul
      calc
        _ ≤ 2 * (c * c ^ 2) := mul_le_mul' le_rfl hsq
        _ = (2 * c ^ 2) * c := by ring
        _ ≤ (2 * a ^ 2) * c := by gcongr; exact min_le_right _ _
        _ = _ := by rw [hscale]
    have hX : Measurable X :=
      (measurable_of_countable _).comp (measurable_encard_cluster o)
    have htr := PercLib.Probability.le_lintegral_min (X := X) (law (intensityProfile J s)) hX
      (by rw [hχ]; exact hc'.ne) (l := 2) ENNReal.one_lt_two hthr
    rw [hχ, ENNReal.one_sub_inv_two] at htr
    refine htr.trans ?_
    exact lintegral_encard_cluster_mono_of_monotone (intensityProfile_mono J hs) o
      (g := fun t => min (t : ℝ≥0∞) (ENNReal.ofReal m))
      (fun _ _ h => min_le_min (ENat.toENNReal_le.mpr h) le_rfl)
  · have hle : a ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩)
    have hroot : (1 : ℝ≥0∞) ≤ A := by
      calc
        _ = ∫⁻ _ : Config V, (1 : ℝ≥0∞) ∂law (intensityProfile J β) := by simp
        _ ≤ A := lintegral_mono fun ω =>
          le_min (by simpa [X] using ENat.toENNReal_le.mpr (one_le_encard_cluster ω o))
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hm)
    have hi : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
    calc
      _ ≤ (1 : ℝ≥0∞) * 1 :=
        mul_le_mul' hi ((min_le_right (chi (intensityProfile J β) o) a).trans hle)
      _ ≤ A := by simpa only [one_mul] using hroot

end PercLib.Percolation.Bond
