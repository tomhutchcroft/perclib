/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# A conditional maximum bound for centered binomial increments

## Main results

* `lintegral_exp_centered_binomial_le`: the centered binomial exponential-moment bound.
* `lintegral_mul_exp_centered_binomial_cond_le`: the conditional exponential-moment bound.
* `measure_inter_binomial_maximum_le`: the maximal bound tested on a starting event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PercLib.Probability

noncomputable section

/-- With mean before centering at most two, a centered binomial exponential moment
at a parameter of absolute value at most one is bounded by `exp (2 * θ ^ 2)`. -/
theorem lintegral_exp_centered_binomial_le (n : ℕ) (p : unitInterval) (θ : ℝ)
    (hmean : (n : ℝ) * (p : ℝ) ≤ 2) (hθ : |θ| ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x - (n : ℝ) * (p : ℝ)))) ∂Bin(ℝ, n, p) ≤
      ENNReal.ofReal (Real.exp (2 * θ ^ 2)) := by
  have hfac : ∀ x : ℝ, Real.exp (θ * (x - (n : ℝ) * (p : ℝ))) =
      Real.exp (-θ * ((n : ℝ) * p)) * Real.exp (θ * x) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_map_cast_binomial _)
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [hfac]
  rw [integral_const_mul, ← show mgf id Bin(ℝ, n, p) θ =
    ∫ x, Real.exp (θ * x) ∂Bin(ℝ, n, p) from rfl,
    TauCeti.Probability.mgf_id_map_cast_binomial]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hb : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * Real.exp θ := by positivity
  have hbase : 1 - (p : ℝ) + (p : ℝ) * Real.exp θ ≤
      Real.exp ((p : ℝ) * (Real.exp θ - 1)) := by
    convert Real.add_one_le_exp ((p : ℝ) * (Real.exp θ - 1)) using 1
    ring
  have hquad : Real.exp θ - 1 - θ ≤ θ ^ 2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := θ) (by simpa [Real.norm_eq_abs] using hθ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    exact (le_abs_self _).trans h
  calc
    _ ≤ Real.exp (-θ * ((n : ℝ) * p)) * Real.exp ((p : ℝ) * (Real.exp θ - 1)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbase n) (Real.exp_pos _).le
    _ = Real.exp (((n : ℝ) * p) * (Real.exp θ - 1 - θ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_left hquad (by positivity)).trans
      (mul_le_mul_of_nonneg_right hmean (sq_nonneg θ))

/-- The centered binomial moment bound tested against a nonnegative past-measurable weight.
The hypothesis is the weighted exponential test of the conditional binomial law. -/
theorem lintegral_mul_exp_centered_binomial_cond_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Ω → ℝ)
    (n : Ω → ℕ) (p : Ω → unitInterval) (w : Ω → ℝ≥0∞) (θ : ℝ)
    (hθ : |θ| ≤ 1) (hmean : ∀ᵐ ω ∂μ, (n ω : ℝ) * (p ω : ℝ) ≤ 2)
    (hLaw : (∫⁻ ω, w ω * ENNReal.ofReal (Real.exp (θ * D ω)) ∂μ) =
      ∫⁻ ω, w ω * (∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x - (n ω : ℝ) * (p ω : ℝ))))
        ∂Bin(ℝ, n ω, p ω)) ∂μ) :
    (∫⁻ ω, w ω * ENNReal.ofReal (Real.exp (θ * D ω)) ∂μ) ≤
      (∫⁻ ω, w ω ∂μ) * ENNReal.ofReal (Real.exp (2 * θ ^ 2)) := by
  rw [hLaw, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hmean] with ω hω
  exact mul_le_mul_right (lintegral_exp_centered_binomial_le _ _ _ hω hθ) (w ω)

private theorem mul_measure_first_crossing_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (s h : ℕ) (U : ℕ → Ω → ℝ≥0∞) (a : ℝ≥0∞)
    (hzero : ∀ ω, U 0 ω = 1) (hU : ∀ j ≤ h, Measurable[ℱ (s + j)] (U j))
    (hstep : ∀ j < h, ∀ B : Set Ω, MeasurableSet[ℱ (s + j)] B →
      (∫⁻ ω in B, U (j + 1) ω ∂μ) ≤ ∫⁻ ω in B, U j ω ∂μ)
    (B : Set Ω) (hB : MeasurableSet[ℱ s] B) :
    a * μ (B ∩ {ω | ∃ j ≤ h, a ≤ U j ω}) ≤ μ B := by
  let H := fun j => {ω | ∃ k ≤ j, a ≤ U k ω}
  have hH (j : ℕ) (hj : j ≤ h) : MeasurableSet[ℱ (s + j)] (H j) := by
    have he : H j = ⋃ k : {k : ℕ // k ≤ j}, {ω | a ≤ U k.1 ω} := by
      ext ω
      simp only [H, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
    rw [he]
    refine MeasurableSet.iUnion fun k => ?_
    have hk := (hU k.1 (k.2.trans hj)).mono (ℱ.mono (Nat.add_le_add_left k.2 s)) le_rfl
    exact measurableSet_le measurable_const hk
  have hB' (j : ℕ) : MeasurableSet[ℱ (s + j)] B :=
    ℱ.mono (Nat.le_add_right s j) B hB
  -- Bound the mass of paths that have crossed and the integral over the remaining paths.
  have hbnd (j : ℕ) (hj : j ≤ h) :
      a * μ (B ∩ H j) + (∫⁻ ω in SDiff.sdiff B (H j), U j ω ∂μ) ≤ μ B := by
    induction j with
    | zero =>
      by_cases ha : a ≤ 1
      · have he : H 0 = univ := by ext ω; simp [H, hzero, ha]
        simp only [he, inter_univ, sdiff_univ, Measure.restrict_empty, lintegral_zero_measure,
          add_zero]
        simpa only [one_mul] using (mul_le_mul_left ha (μ B))
      · have he : H 0 = ∅ := by ext ω; simp [H, hzero, ha]
        simp [he, hzero]
    | succ j ih =>
      let C := B ∩ H j
      let D := SDiff.sdiff (B ∩ H (j + 1)) C
      let R := SDiff.sdiff B (H (j + 1))
      have hC : MeasurableSet C := ℱ.le _ _ ((hB' j).inter (hH j (Nat.le_of_succ_le hj)))
      have hD : MeasurableSet D :=
        (ℱ.le _ _ ((hB' (j + 1)).inter (hH (j + 1) hj))).diff hC
      have hR : MeasurableSet R := ℱ.le _ _ ((hB' (j + 1)).diff (hH (j + 1) hj))
      have hCD : Disjoint C D := disjoint_sdiff_right
      have hDR : Disjoint D R := by
        refine Set.disjoint_left.mpr fun ω hω hw => ?_
        exact hw.2 hω.1.2
      have hCDu : C ∪ D = B ∩ H (j + 1) := by
        apply union_sdiff_cancel
        rintro ω ⟨hw, k, hk, ha⟩
        exact ⟨hw, k, hk.trans (Nat.le_succ j), ha⟩
      have hDRu : D ∪ R = SDiff.sdiff B (H j) := by
        ext ω
        change ((ω ∈ B ∧ ω ∈ H (j + 1)) ∧ ¬(ω ∈ B ∧ ω ∈ H j)) ∨
          (ω ∈ B ∧ ω ∉ H (j + 1)) ↔ ω ∈ B ∧ ω ∉ H j
        have hmono : ω ∈ H j → ω ∈ H (j + 1) := by
          rintro ⟨k, hk, ha⟩
          exact ⟨k, hk.trans (Nat.le_succ j), ha⟩
        tauto
      have hcross : a * μ D ≤ ∫⁻ ω in D, U (j + 1) ω ∂μ := by
        rw [← setLIntegral_const]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hD] with ω hw
        obtain ⟨k, hk, ha⟩ := hw.1.2
        by_cases hkj : k ≤ j
        · exact (hw.2 ⟨hw.1.1, k, hkj, ha⟩).elim
        · have he : k = j + 1 := by omega
          exact he ▸ ha
      have hs := hstep j (Nat.lt_of_succ_le hj) (SDiff.sdiff B (H j))
        ((hB' j).diff (hH j (Nat.le_of_succ_le hj)))
      calc
        _ = a * μ C + (a * μ D + ∫⁻ ω in R, U (j + 1) ω ∂μ) := by
          rw [← hCDu, measure_union hCD hD, mul_add, add_assoc]
        _ ≤ a * μ C + ((∫⁻ ω in D, U (j + 1) ω ∂μ) + ∫⁻ ω in R, U (j + 1) ω ∂μ) :=
          add_le_add le_rfl (add_le_add hcross le_rfl)
        _ = a * μ C + ∫⁻ ω in SDiff.sdiff B (H j), U (j + 1) ω ∂μ := by
          rw [← hDRu, lintegral_union hR hDR]
        _ ≤ a * μ C + ∫⁻ ω in SDiff.sdiff B (H j), U j ω ∂μ := add_le_add le_rfl hs
        _ ≤ μ B := ih (Nat.le_of_succ_le hj)
  exact le_self_add.trans (hbnd h le_rfl)

private theorem centered_binomial_exponential_crossing_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    {N s h : ℕ} (horizon : s + h ≤ N) (M : ℕ → Ω → ℝ)
    (n : ℕ → Ω → ℕ) (p : ℕ → Ω → unitInterval)
    (hM : ∀ i ≤ N, Measurable[ℱ i] (M i))
    (hmean : ∀ i < N, ∀ᵐ ω ∂μ, (n i ω : ℝ) * (p i ω : ℝ) ≤ 2)
    (hLaw : ∀ i < N, ∀ (θ : ℝ) (w : Ω → ℝ≥0∞), Measurable[ℱ i] w →
      (∫⁻ ω, w ω * ENNReal.ofReal (Real.exp (θ * (M (i + 1) ω - M i ω))) ∂μ) =
        ∫⁻ ω, w ω * (∫⁻ x,
          ENNReal.ofReal (Real.exp (θ * (x - (n i ω : ℝ) * (p i ω : ℝ))))
            ∂Bin(ℝ, n i ω, p i ω)) ∂μ)
    (θ v : ℝ) (hθ : |θ| ≤ 1) (B : Set Ω) (hB : MeasurableSet[ℱ s] B) :
    μ (B ∩ {ω | ∃ j ≤ h, v ≤ θ * (M (s + j) ω - M s ω)}) ≤
      ENNReal.ofReal (Real.exp (-v + 2 * θ ^ 2 * (h : ℝ))) * μ B := by
  let U := fun j ω =>
    ENNReal.ofReal (Real.exp (θ * (M (s + j) ω - M s ω) - 2 * θ ^ 2 * (j : ℝ)))
  have hU (j : ℕ) (hj : j ≤ h) : Measurable[ℱ (s + j)] (U j) := by
    have hs : s ≤ s + j := Nat.le_add_right s j
    have hi : s + j ≤ N := (Nat.add_le_add_left hj s).trans horizon
    have hsM : Measurable[ℱ (s + j)] (M s) :=
      (hM s (hs.trans hi)).mono (ℱ.mono hs) le_rfl
    exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
      ((measurable_const.mul ((hM _ hi).sub hsM)).sub_const _))
  have hstep (j : ℕ) (hj : j < h) (C : Set Ω) (hC : MeasurableSet[ℱ (s + j)] C) :
      (∫⁻ ω in C, U (j + 1) ω ∂μ) ≤ ∫⁻ ω in C, U j ω ∂μ := by
    let d := ENNReal.ofReal (Real.exp (-(2 * θ ^ 2)))
    let w := C.indicator (fun ω => U j ω * d)
    have hw : Measurable[ℱ (s + j)] w := ((hU j hj.le).mul measurable_const).indicator hC
    have hCm : MeasurableSet C := ℱ.le _ C hC
    have hi : s + j < N := (Nat.add_lt_add_left hj s).trans_le horizon
    rw [← lintegral_indicator hCm, ← lintegral_indicator hCm]
    have he (ω : Ω) :
        C.indicator (U (j + 1)) ω =
          w ω * ENNReal.ofReal (Real.exp (θ * (M (s + j + 1) ω - M (s + j) ω))) := by
      by_cases hω : ω ∈ C
      · simp only [w, indicator_of_mem hω, U, d, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, Nat.cast_add, Nat.cast_one, Nat.add_assoc]
        congr 2
        ring
      · simp [w, hω]
    simp_rw [he]
    have hmoment := lintegral_mul_exp_centered_binomial_cond_le μ
      (fun ω => M (s + j + 1) ω - M (s + j) ω) (n (s + j)) (p (s + j)) w θ hθ
      (hmean (s + j) hi) (hLaw (s + j) hi θ w hw)
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at hmoment
    refine hmoment.trans_eq (lintegral_congr fun ω => ?_)
    by_cases hω : ω ∈ C
    · simp only [w, indicator_of_mem hω, mul_assoc]
      rw [show d * ENNReal.ofReal (Real.exp (2 * θ ^ 2)) = 1 by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]]
      exact mul_one _
    · simp [w, hω]
  let a := ENNReal.ofReal (Real.exp (v - 2 * θ ^ 2 * (h : ℝ)))
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hat : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hzero (ω : Ω) : U 0 ω = 1 := by simp [U]
  have hmax := mul_measure_first_crossing_le μ ℱ s h U a hzero hU hstep B hB
  have he : B ∩ {ω | ∃ j ≤ h, v ≤ θ * (M (s + j) ω - M s ω)} ⊆
      B ∩ {ω | ∃ j ≤ h, a ≤ U j ω} := by
    rintro ω ⟨hω, j, hj, hv⟩
    refine ⟨hω, j, hj, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
    have hj' : (j : ℝ) ≤ h := by exact_mod_cast hj
    exact sub_le_sub hv (mul_le_mul_of_nonneg_left hj' (by positivity))
  let E := B ∩ {ω | ∃ j ≤ h, v ≤ θ * (M (s + j) ω - M s ω)}
  calc
    μ E = a⁻¹ * (a * μ E) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * μ B := by
      exact mul_le_mul_right ((mul_le_mul_right (measure_mono he) a).trans hmax) _
    _ = _ := by
      rw [show a⁻¹ = ENNReal.ofReal (Real.exp (-v + 2 * θ ^ 2 * (h : ℝ))) by
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
        congr 2
        ring]

/-- The conditional two-sided maximal bound for a finite sequence with centered binomial
increments of predictable parameters and mean before centering at most two.

The law is tested only against exponential moments and nonnegative past-measurable weights.
The conclusion is its conditional-probability bound tested on each event in the starting
sigma field. All moments are nonnegative integrals, which allow random trial counts. -/
theorem measure_inter_binomial_maximum_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {N s h : ℕ} (horizon : s + h ≤ N) (hh : 0 < h)
    (M : ℕ → Ω → ℝ) (n : ℕ → Ω → ℕ) (p : ℕ → Ω → unitInterval)
    (hM : ∀ i ≤ N, Measurable[ℱ i] (M i))
    (hmean : ∀ i < N, ∀ᵐ ω ∂μ, (n i ω : ℝ) * (p i ω : ℝ) ≤ 2)
    (hLaw : ∀ i < N, ∀ (θ : ℝ) (w : Ω → ℝ≥0∞), Measurable[ℱ i] w →
      (∫⁻ ω, w ω * ENNReal.ofReal (Real.exp (θ * (M (i + 1) ω - M i ω))) ∂μ) =
        ∫⁻ ω, w ω * (∫⁻ x,
          ENNReal.ofReal (Real.exp (θ * (x - (n i ω : ℝ) * (p i ω : ℝ))))
            ∂Bin(ℝ, n i ω, p i ω)) ∂μ)
    (u : ℝ) (hu : 0 < u) (B : Set Ω) (hB : MeasurableSet[ℱ s] B) :
    μ (B ∩ {ω | ∃ j ≤ h, u ≤ |M (s + j) ω - M s ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(1 / 8) * min (u ^ 2 / (h : ℝ)) u)) * μ B := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  let t := min (u / (4 * (h : ℝ))) (1 / 2)
  have ht : 0 < t := lt_min (div_pos hu (by positivity)) (by norm_num)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have habs : |t| ≤ 1 := (abs_of_pos ht).symm ▸ ht1
  have hneg : |-t| ≤ 1 := (abs_neg t).symm ▸ habs
  let Apos := {ω | ∃ j ≤ h, t * u ≤ t * (M (s + j) ω - M s ω)}
  let Aneg := {ω | ∃ j ≤ h, t * u ≤ -t * (M (s + j) ω - M s ω)}
  let a := Real.exp (-(t * u) + 2 * t ^ 2 * (h : ℝ))
  have hplus : μ (B ∩ Apos) ≤ ENNReal.ofReal a * μ B :=
    centered_binomial_exponential_crossing_le μ ℱ horizon M n p hM hmean hLaw t
      (t * u) habs B hB
  have hminus : μ (B ∩ Aneg) ≤ ENNReal.ofReal a * μ B := by
    simpa only [neg_sq] using centered_binomial_exponential_crossing_le μ ℱ horizon M n p
      hM hmean hLaw (-t) (t * u) hneg B hB
  have hsub : B ∩ {ω | ∃ j ≤ h, u ≤ |M (s + j) ω - M s ω|} ⊆ (B ∩ Apos) ∪ (B ∩ Aneg) := by
    rintro ω ⟨hω, j, hj, huj⟩
    rcases le_abs.mp huj with hpos | hneg'
    · exact Or.inl ⟨hω, j, hj, mul_le_mul_of_nonneg_left hpos ht.le⟩
    · refine Or.inr ⟨hω, j, hj, ?_⟩
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hneg' ht.le
  have ha : a ≤ Real.exp (-(1 / 8) * min (u ^ 2 / (h : ℝ)) u) := by
    apply Real.exp_le_exp.mpr
    by_cases hcut : u ≤ 2 * (h : ℝ)
    · have hmul : u / (4 * (h : ℝ)) ≤ 1 / 2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
      have he : t = u / (4 * (h : ℝ)) := min_eq_left hmul
      have he' : -(t * u) + 2 * t ^ 2 * (h : ℝ) = -(1 / 8) * (u ^ 2 / (h : ℝ)) := by
        rw [he]
        field_simp
        ring
      rw [he']
      exact mul_le_mul_of_nonpos_left (min_le_left _ _) (by norm_num)
    · have hmul : 1 / 2 ≤ u / (4 * (h : ℝ)) := by
        apply (le_div_iff₀ (by positivity)).mpr
        linarith
      have he : t = 1 / 2 := min_eq_right hmul
      rw [he]
      calc
        _ ≤ -(1 / 8) * u := by
          norm_num
          linarith [lt_of_not_ge hcut]
        _ ≤ _ := mul_le_mul_of_nonpos_left (min_le_right _ _) (by norm_num)
  calc
    _ ≤ μ (B ∩ Apos) + μ (B ∩ Aneg) := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal a * μ B + ENNReal.ofReal a * μ B := add_le_add hplus hminus
    _ = ENNReal.ofReal (2 * a) * μ B := by
      have ha0 : 0 ≤ a := (Real.exp_pos _).le
      rw [← add_mul, ← ENNReal.ofReal_add ha0 ha0, two_mul]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end
end PercLib.Probability
