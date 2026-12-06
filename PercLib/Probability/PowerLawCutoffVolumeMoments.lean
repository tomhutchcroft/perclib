/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.MomentRatioFromTail
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Volume moments from power-law cutoff tails

Uniform two-sided tail inputs at cutoff scale `z` give moments of order
`z^(k-a)` for `k > a` (wiki assertion QT3F).
The upper bound uses the real layer cake and an exact Gamma integral.

## Main results

* `lintegral_natCast_rpow_eq_tsum_tail` is the exact discrete tail-sum identity.
* `integral_rpow_bounds_of_power_law_cutoff_tail` gives integrability and uniform bounds.
* `exists_mean_and_second_moment_ratio_bounds` bounds the mean and the ratio of
  the second moment to the mean.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace PercLib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exact nonnegative tail sum for the real power of a natural-valued random variable. -/
theorem lintegral_natCast_rpow_eq_tsum_tail {T : Ω → ℕ} (hT : Measurable T)
    {k : ℝ} (hk : 0 < k) :
    (∫⁻ ω, ENNReal.ofReal ((T ω : ℝ) ^ k) ∂μ) =
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ k - (n : ℝ) ^ k) *
        μ {ω | n + 1 ≤ T ω} := by
  classical
  let Δ (n : ℕ) := ((n : ℝ) + 1) ^ k - (n : ℝ) ^ k
  have hΔ (n : ℕ) : 0 ≤ Δ n :=
    sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by linarith) hk.le)
  let B (n : ℕ) : Set Ω := {ω | n + 1 ≤ T ω}
  have hB (n : ℕ) : MeasurableSet (B n) := hT (Set.to_countable (Ici (n + 1))).measurableSet
  have htel (m : ℕ) : (∑ n ∈ Finset.range m, Δ n) = (m : ℝ) ^ k := by
    induction m with
    | zero => simp [Real.zero_rpow hk.ne']
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      dsimp [Δ]
      ring
  have hpt (ω : Ω) :
      ENNReal.ofReal ((T ω : ℝ) ^ k) =
        ∑' n, (B n).indicator (fun _ => ENNReal.ofReal (Δ n)) ω := by
    rw [tsum_eq_sum (s := Finset.range (T ω))]
    · simp only [← htel, ENNReal.ofReal_sum_of_nonneg (fun n _ => hΔ n)]
      exact Finset.sum_congr rfl fun n hn => (Set.indicator_of_mem
        (show ω ∈ B n from Nat.succ_le_of_lt (Finset.mem_range.mp hn))
        (fun _ => ENNReal.ofReal (Δ n))).symm
    · intro n hn
      exact Set.indicator_of_notMem (fun hw => hn (Finset.mem_range.mpr hw)) _
  simp_rw [hpt, lintegral_tsum (fun n => (measurable_const.indicator (hB n)).aemeasurable),
    lintegral_indicator (hB _), setLIntegral_const]
  rfl

/-- The two-sided comparison constants use only the exponent and the tail constants.
The upper bound first controls the nonnegative moment and implies integrability. -/
theorem integral_rpow_bounds_of_power_law_cutoff_tail [IsProbabilityMeasure μ]
    {T : Ω → ℕ} (hT : Measurable T) {a k c C b z : ℝ}
    (ha : 0 < a) (hk : a < k) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) (hz : 2 ≤ z)
    (hhi : ∀ n : ℕ, 1 ≤ n → μ {ω | n ≤ T ω} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-a) * Real.exp (-b * n / z)))
    (hlo : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ z → ENNReal.ofReal (c * (n : ℝ) ^ (-a)) ≤
      μ {ω | n ≤ T ω}) :
    let s := k - a
    let L := c / (2 : ℝ) ^ s
    let U := k * max C (Real.exp b) * b ^ (-s) * Real.Gamma s
    Integrable (fun ω => (T ω : ℝ) ^ k) μ ∧
      L * z ^ s ≤ ∫ ω, (T ω : ℝ) ^ k ∂μ ∧
      (∫ ω, (T ω : ℝ) ^ k ∂μ) ≤ U * z ^ s := by
  intro s L U
  let f : Ω → ℝ := fun ω => T ω
  have hf : Measurable f := (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hT
  have hf0 (ω : Ω) : 0 ≤ f ω := Nat.cast_nonneg _
  have hk0 : 0 < k := ha.trans hk
  have hs : 0 < s := sub_pos.2 hk
  have hz0 : 0 < z := by linarith
  let M := max C (Real.exp b)
  have hM : 0 < M := hC.trans_le (le_max_left _ _)
  let rate := b / z
  have hrate : 0 < rate := div_pos hb hz0
  have htail {t : ℝ} (ht : 0 < t) : μ {ω | t ≤ f ω} ≤
      ENNReal.ofReal (M * t ^ (-a) * Real.exp (-rate * t)) := by
    by_cases ht1 : 1 ≤ t
    · let n := ⌈t⌉₊
      have hn : t ≤ (n : ℝ) := Nat.le_ceil t
      have hn1 : 1 ≤ n := by exact_mod_cast ht1.trans hn
      have hset : {ω | t ≤ f ω} = {ω | n ≤ T ω} := by
        ext ω
        change t ≤ (T ω : ℝ) ↔ ⌈t⌉₊ ≤ T ω
        exact Nat.ceil_le.symm
      rw [hset]
      refine (hhi n hn1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow := Real.rpow_le_rpow_of_nonpos ht hn (neg_nonpos.mpr ha.le)
      have he : Real.exp (-b * (n : ℝ) / z) ≤ Real.exp (-rate * t) := by
        apply Real.exp_le_exp.mpr
        rw [show -b * (n : ℝ) / z = -rate * n by dsimp [rate]; ring]
        exact mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hrate.le)
      exact mul_le_mul (mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg (by positivity) _)
        hM.le) he (Real.exp_nonneg _) (by positivity)
    · have hpow : 1 ≤ t ^ (-a) := by
        simpa using Real.rpow_le_rpow_of_nonpos ht (le_of_not_ge ht1) (neg_nonpos.mpr ha.le)
      have hrt : rate * t ≤ b := by
        dsimp [rate]
        rw [div_mul_eq_mul_div, div_le_iff₀ hz0]
        exact mul_le_mul_of_nonneg_left (by linarith) hb.le
      have he : 1 ≤ Real.exp b * Real.exp (-rate * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff, neg_mul]
        linarith
      calc
        _ ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (he.trans (mul_le_mul_of_nonneg_right
          ((le_mul_of_one_le_right (Real.exp_nonneg _) hpow).trans
            (mul_le_mul_of_nonneg_right (le_max_right C _) (Real.rpow_nonneg ht.le _)))
          (Real.exp_nonneg _)))
  let G (t : ℝ) := t ^ (s - 1) * Real.exp (-(rate * t))
  have hg : ∫ t in Ioi (0 : ℝ), G t = (1 / rate) ^ s * Real.Gamma s :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs hrate
  have hGi : IntegrableOn G (Ioi 0) :=
    .of_integral_ne_zero (by rw [hg]; positivity)
  have hΓ : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (M * G t)) =
      ENNReal.ofReal (M * ((1 / rate) ^ s * Real.Gamma s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi.const_mul M)
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        exact mul_nonneg hM.le
          (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _))),
      integral_const_mul, hg]
  have hupper : (∫⁻ ω, ENNReal.ofReal (f ω ^ k) ∂μ) ≤ ENNReal.ofReal (U * z ^ s) := by
    rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (Eventually.of_forall hf0) hf.aemeasurable hk0]
    calc
      _ ≤ ENNReal.ofReal k * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (M * G t) := by
        refine mul_le_mul_right ?_ (ENNReal.ofReal k)
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have ht0 := mem_Ioi.mp ht
        refine (mul_le_mul_left (htail ht0) (ENNReal.ofReal (t ^ (k - 1)))).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [G]
        rw [show M * t ^ (-a) * Real.exp (-rate * t) * t ^ (k - 1) =
          M * (t ^ (-a) * t ^ (k - 1)) * Real.exp (-(rate * t)) by rw [neg_mul]; ring,
          ← Real.rpow_add ht0]
        rw [show -a + (k - 1) = s - 1 by dsimp [s]; ring]
        ring
      _ = _ := by
        rw [hΓ, ← ENNReal.ofReal_mul hk0.le]
        congr 1
        dsimp [U, M, rate]
        rw [one_div_div, Real.div_rpow hz0.le hb.le, Real.rpow_neg hb.le, div_eq_mul_inv]
        ring
  let n := ⌊z⌋₊
  have hn : (n : ℝ) ≤ z := Nat.floor_le hz0.le
  have hnlow : z / 2 ≤ (n : ℝ) := by
    have h := Nat.lt_floor_add_one z
    dsimp [n]
    linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hpoint := ofReal_rpow_mul_meas_le_lintegral (μ := μ) hf
    (M := (n : ℝ)) hnpos.le hk0
  have hlower : ENNReal.ofReal (L * z ^ s) ≤ ∫⁻ ω, ENNReal.ofReal (f ω ^ k) ∂μ := by
    calc
      _ ≤ ENNReal.ofReal (c * (n : ℝ) ^ s) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [L]
        rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.div_rpow hz0.le (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnlow hs.le) hc.le
      _ = ENNReal.ofReal ((n : ℝ) ^ k) * ENNReal.ofReal (c * (n : ℝ) ^ (-a)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hnpos.le _)]
        congr 1
        rw [show (n : ℝ) ^ k * (c * (n : ℝ) ^ (-a)) =
          c * ((n : ℝ) ^ k * (n : ℝ) ^ (-a)) by ring, ← Real.rpow_add hnpos]
        rfl
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ k) * μ {ω | (n : ℝ) ≤ f ω} := by
        gcongr
        convert hlo n hn1 hn using 1
        congr 1
        ext ω
        change (n : ℝ) ≤ (T ω : ℝ) ↔ n ≤ T ω
        exact Nat.cast_le
      _ ≤ _ := hpoint
  have hfinite : (∫⁻ ω, ENNReal.ofReal (f ω ^ k) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hmeas : Measurable (fun ω => f ω ^ k) := hf.pow_const k
  have hnonneg (ω : Ω) : 0 ≤ f ω ^ k := Real.rpow_nonneg (hf0 ω) _
  have hI : Integrable (fun ω => f ω ^ k) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    change (∫⁻ ω, ‖f ω ^ k‖ₑ ∂μ) < ⊤
    simpa only [Real.eNorm_eq_ofReal (hnonneg _)] using lt_top_iff_ne_top.mpr hfinite
  have hInt := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnonneg)
  rw [← hInt] at hlower hupper
  have hE : 0 ≤ ∫ ω, f ω ^ k ∂μ := integral_nonneg hnonneg
  have hU : 0 ≤ U * z ^ s := by
    dsimp [U]
    have := Real.Gamma_pos_of_pos hs
    positivity
  exact ⟨hI, (ENNReal.ofReal_le_ofReal_iff hE).1 hlower,
    (ENNReal.ofReal_le_ofReal_iff hU).1 hupper⟩

/-- Under the same cutoff tails, the mean is of order `z^(1-a)` and the ratio
of the second to the first moment is of order `z`. All four constants can be
chosen before the probability space, cutoff scale and random variable. -/
theorem exists_mean_and_second_moment_ratio_bounds.{u} {a c C b : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) :
    ∃ L U L' U' : ℝ, 0 < L ∧ 0 < U ∧ 0 < L' ∧ 0 < U' ∧
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        {T : Ω' → ℕ}, Measurable T → ∀ {z : ℝ}, 2 ≤ z →
      (∀ n : ℕ, 1 ≤ n → ν {ω | n ≤ T ω} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-a) * Real.exp (-b * n / z))) →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ z →
        ENNReal.ofReal (c * (n : ℝ) ^ (-a)) ≤ ν {ω | n ≤ T ω}) →
      let m₁ := ∫ ω, (T ω : ℝ) ∂ν
      let m₂ := ∫ ω, (T ω : ℝ) ^ 2 ∂ν
      L * z ^ (1 - a) ≤ m₁ ∧ m₁ ≤ U * z ^ (1 - a) ∧ L' * z ≤ m₂ / m₁ ∧ m₂ / m₁ ≤ U' * z := by
  let L (k : ℝ) := c / (2 : ℝ) ^ (k - a)
  let U (k : ℝ) := k * max C (Real.exp b) * b ^ (-(k - a)) * Real.Gamma (k - a)
  have hL (k : ℝ) : 0 < L k := by dsimp [L]; positivity
  have hU (k : ℝ) (hak : a < k) : 0 < U k := by
    have hk : 0 < k := ha.trans hak
    have hΓ := Real.Gamma_pos_of_pos (sub_pos.2 hak)
    have hmax : 0 < max C (Real.exp b) := hC.trans_le (le_max_left _ _)
    dsimp [U]
    positivity
  have ha2 : a < 2 := by linarith
  refine ⟨L 1, U 1, L 2 / U 1, U 2 / L 1, hL 1, hU 1 ha1,
    div_pos (hL _) (hU _ ha1), div_pos (hU _ ha2) (hL _), ?_⟩
  intro Ω' instSpace ν instProbability T hT z hz hhi hlo m₁ m₂
  have h₁ := (integral_rpow_bounds_of_power_law_cutoff_tail hT ha ha1 hc hC hb hz hhi hlo).2
  have h₂ := (integral_rpow_bounds_of_power_law_cutoff_tail hT ha ha2 hc hC hb hz hhi hlo).2
  have hm₁ : L 1 * z ^ (1 - a) ≤ m₁ ∧ m₁ ≤ U 1 * z ^ (1 - a) := by
    simpa only [Real.rpow_one] using h₁
  have hm₂ : L 2 * z ^ ((2 : ℝ) - a) ≤ m₂ ∧ m₂ ≤ U 2 * z ^ ((2 : ℝ) - a) := by
    simpa only [Real.rpow_two] using h₂
  have hz0 : 0 < z := by linarith
  have h₁pos : 0 < m₁ :=
    (mul_pos (hL 1) (Real.rpow_pos_of_pos hz0 _)).trans_le hm₁.1
  have hp : z ^ ((2 : ℝ) - a) = z ^ ((1 : ℝ) - a) * z := by
    rw [show (2 : ℝ) - a = (1 - a) + 1 by ring, Real.rpow_add hz0, Real.rpow_one]
  refine ⟨hm₁.1, hm₁.2, (le_div_iff₀ h₁pos).2 ?_, (div_le_iff₀ h₁pos).2 ?_⟩
  · calc
      _ ≤ (L 2 / U 1 * z) * (U 1 * z ^ ((1 : ℝ) - a)) :=
        mul_le_mul_of_nonneg_left hm₁.2 (by positivity)
      _ = L 2 * z ^ ((2 : ℝ) - a) := by
        rw [hp]
        field_simp [(hU 1 ha1).ne']
      _ ≤ m₂ := hm₂.1
  · calc
      m₂ ≤ U 2 * z ^ ((2 : ℝ) - a) := hm₂.2
      _ = (U 2 / L 1 * z) * (L 1 * z ^ ((1 : ℝ) - a)) := by
        rw [hp]
        field_simp [(hL 1).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hm₁.1 (by positivity)

end PercLib.Probability
