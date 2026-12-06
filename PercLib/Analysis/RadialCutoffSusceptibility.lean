/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.LongRange.PowerLaw
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Susceptibility under radial cutoff bounds

The exact lattice shell counts and an integral comparison give the uniform
power law in CAV9 of the wiki article `cutoff-scaling`.

## Main results

* `radial_cutoff_susceptibility_scaling` gives summability and uniform two-sided bounds.
* `radial_cutoff_susceptibility_exponent` derives the exponent along a positive cutoff parameter.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Asymptotics ENNReal Function Topology

namespace PercLib.Analysis

open PercLib.Models.LongRange

private theorem tsum_radial_exp_le {α b ξ : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hξ : 1 ≤ ξ) :
    (∑' n : ℕ, ENNReal.ofReal (if n = 0 then 0 else
      (n : ℝ) ^ (α - 1) * Real.exp (-b * n / ξ))) ≤
      ENNReal.ofReal ((2 * Real.exp b * (b ^ (-α) * Real.Gamma α)) * ξ ^ α) := by
  let f (x : ℝ) := x ^ (α - 1) * Real.exp (-(b / ξ) * x)
  let K := 2 * Real.exp b
  let I (n : ℕ) := Ioc (n : ℝ) (n + 1)
  let g (n : ℕ) := ENNReal.ofReal (if n = 0 then 0 else
    (n : ℝ) ^ (α - 1) * Real.exp (-b * n / ξ))
  have hξpos : 0 < ξ := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcmp (n : ℕ) : g n ≤ ∫⁻ x in I n, ENNReal.ofReal (K * f x) := by
    by_cases hn : n = 0
    · simp [g, hn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hvol : volume (I n) = 1 := by simp [I, Real.volume_Ioc]
    calc
      g n = ∫⁻ _ in I n, g n := by rw [setLIntegral_const, hvol, mul_one]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := I n) measurableSet_Ioc] with x hx
        have hn0 : (0 : ℝ) < n := by linarith
        have hx0 : 0 < x := hn0.trans hx.1
        have hpower : (n : ℝ) ^ (α - 1) ≤ 2 * x ^ (α - 1) := by
          rw [Real.rpow_sub hn0, Real.rpow_sub hx0, Real.rpow_one, Real.rpow_one,
            ← mul_div_assoc, div_le_div_iff₀ hn0 hx0]
          have hxn : x ≤ 2 * (n : ℝ) := by linarith [hx.2]
          calc
            _ ≤ x ^ α * (2 * (n : ℝ)) :=
              mul_le_mul (Real.rpow_le_rpow hn0.le hx.1.le hα.le) hxn hx0.le
                (Real.rpow_nonneg hx0.le _)
            _ = _ := by ring
        have hexp : Real.exp (-b * n / ξ) ≤ Real.exp b * Real.exp (-(b / ξ) * x) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_left
            (show x ≤ (n : ℝ) + ξ by linarith [hx.2]) (div_nonneg hb.le hξpos.le)
          rw [mul_add, div_mul_cancel₀ _ hξpos.ne'] at h
          calc
            -b * n / ξ = -(b / ξ * (n : ℝ)) := by ring
            _ ≤ b + -(b / ξ) * x := by
              rw [neg_mul]
              linarith
        simp only [g, hn, ite_false]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (2 * x ^ (α - 1)) * (Real.exp b * Real.exp (-(b / ξ) * x)) :=
            mul_le_mul hpower hexp (Real.exp_nonneg _) (by positivity)
          _ = K * f x := by dsimp [K, f]; ring
  have hdisj : Pairwise (Disjoint on I) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun x hm hn => ?_
    rcases lt_or_gt_of_ne hmn with h | h
    · have hcast : ((m : ℝ) + 1) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (hm.2.trans hcast)) hn.1
    · have hcast : ((n : ℝ) + 1) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (hn.2.trans hcast)) hm.1
  have hsets : ⋃ n, I n ⊆ Ioi (0 : ℝ) := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact lt_of_le_of_lt (Nat.cast_nonneg _) hn.1
  have hfInt : IntegrableOn f (Ioi 0) := by
    simpa only [f, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1) (b := b / ξ)
        (by linarith) one_pos (div_pos hb hξpos)
  have hf : (∫ x in Ioi (0 : ℝ), f x) = (b ^ (-α) * Real.Gamma α) * ξ ^ α := by
    have hh := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := α - 1) (b := b / ξ)
      one_pos (by linarith) (div_pos hb hξpos)
    simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hh
    change (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-(b / ξ) * x)) = _
    rw [hh, Real.div_rpow hb.le hξpos.le, Real.rpow_neg hξpos.le, div_inv_eq_mul]
    ring
  calc
    ∑' n, g n ≤ ∑' n, ∫⁻ x in I n, ENNReal.ofReal (K * f x) := tsum_le_tsum hcmp
    _ = ∫⁻ x in ⋃ n, I n, ENNReal.ofReal (K * f x) := by
      rw [lintegral_iUnion (fun _ => measurableSet_Ioc) hdisj]
    _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K * f x) := lintegral_mono_set hsets
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hfInt.const_mul K)
        (by
          filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
            with x hx
          exact mul_nonneg hK (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))),
        integral_const_mul, hf]
      congr 1
      ring

private theorem radial_cutoff_lower {d : ℕ} (hd : 1 ≤ d) {α c ξ : ℝ}
    (hαd : α ≤ d) (hc : 0 < c) (hξ : 2 ≤ ξ) (τ : (Fin d → ℤ) → ℝ)
    (hlower : ∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ ξ → c * ‖x‖ ^ (-(d : ℝ) + α) ≤ τ x) :
    ENNReal.ofReal ((c / (2 : ℝ) ^ d) * ξ ^ α) ≤ ∑' x, ENNReal.ofReal (τ x) := by
  let n := ⌊ξ⌋₊
  let P := Finset.Icc (fun _ : Fin d => (1 : ℤ)) (fun _ => (n : ℤ))
  have hξ0 : 0 < ξ := by linarith
  have hn : (n : ℝ) ≤ ξ := Nat.floor_le hξ0.le
  have hnlo : ξ / 2 ≤ n := by
    have h := Nat.lt_floor_add_one ξ
    dsimp [n]
    linarith
  have hcard : P.card = n ^ d := by
    dsimp [P]
    rw [Pi.card_Icc]
    simp [Int.card_Icc]
  have hP (x : Fin d → ℤ) (hx : x ∈ P) :
      c * ξ ^ (-(d : ℝ) + α) ≤ τ x := by
    have hxne : x ≠ 0 := by
      intro he
      have hi := (Finset.mem_Icc.1 hx).1 (⟨0, hd⟩ : Fin d)
      simp [he] at hi
    have hx1 : 1 ≤ ‖x‖ := by
      rw [← natCast_floor_norm x]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => hxne ((floor_norm_eq_zero_iff x).1 h))
    have hbox : x ∈ Finset.Icc (fun _ : Fin d => -(n : ℤ)) (fun _ => (n : ℤ)) := by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hx
      refine Finset.mem_Icc.2 ⟨fun i => ?_, hhi⟩
      exact (show -(n : ℤ) ≤ 1 by omega).trans (hlo i)
    have hxξ := ((mem_Icc_iff_norm_le x n).1 hbox).trans hn
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans (hlower x hx1 hxξ)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxξ (by linarith)
  have hpow : (c / (2 : ℝ) ^ d) * ξ ^ α ≤ (n : ℝ) ^ d * (c * ξ ^ (-(d : ℝ) + α)) := by
    calc
      _ = (ξ / 2) ^ d * (c * ξ ^ (-(d : ℝ) + α)) := by
        rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.rpow_natCast ξ d]
        rw [show ξ ^ (d : ℝ) * (c * ξ ^ (-(d : ℝ) + α)) =
          c * (ξ ^ (d : ℝ) * ξ ^ (-(d : ℝ) + α)) by ring,
          ← Real.rpow_add hξ0, add_neg_cancel_left]
      _ ≤ _ := by gcongr
  calc
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ d * (c * ξ ^ (-(d : ℝ) + α))) :=
      ENNReal.ofReal_le_ofReal hpow
    _ = ∑ _ ∈ P, ENNReal.ofReal (c * ξ ^ (-(d : ℝ) + α)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
    _ ≤ ∑ x ∈ P, ENNReal.ofReal (τ x) := Finset.sum_le_sum fun x hx =>
      ENNReal.ofReal_le_ofReal (hP x hx)
    _ ≤ _ := sum_le_tsum P

private theorem radial_cutoff_upper {d : ℕ} (hd : 1 ≤ d) {α C b ξ : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hb : 0 < b) (hξ : 1 ≤ ξ)
    (τ : (Fin d → ℤ) → ℝ) (hroot : τ 0 = 1)
    (hupper : ∀ x, x ≠ 0 → τ x ≤ C * ‖x‖ ^ (-(d : ℝ) + α) * Real.exp (-b * ‖x‖ / ξ)) :
    let K : ℝ := ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) * C *
      (2 * Real.exp b * (b ^ (-α) * Real.Gamma α))
    (∑' x, ENNReal.ofReal (τ x)) ≤ ENNReal.ofReal ((1 + K) * ξ ^ α) := by
  intro K
  let g (n : ℕ) := ENNReal.ofReal (if n = 0 then 0 else
    C * (n : ℝ) ^ (-(d : ℝ) + α) * Real.exp (-b * n / ξ))
  let s (n : ℕ) := ENNReal.ofReal (if n = 0 then 0 else
    (n : ℝ) ^ (α - 1) * Real.exp (-b * n / ξ))
  have hg0 : g 0 = 0 := by simp [g]
  have hpoint (x : Fin d → ℤ) :
      (if x = 0 then 0 else ENNReal.ofReal (τ x)) ≤ g ⌊‖x‖⌋₊ := by
    by_cases hx : x = 0
    · simp [hx, hg0]
    · have hfloor : ⌊‖x‖⌋₊ ≠ 0 := fun h => hx ((floor_norm_eq_zero_iff x).1 h)
      simp only [hx, ite_false, g, hfloor, natCast_floor_norm]
      exact ENNReal.ofReal_le_ofReal (hupper x hx)
  have hshell (n : ℕ) : ((n ^ (d - 1) : ℕ) : ℝ≥0∞) * g n = ENNReal.ofReal C * s n := by
    by_cases hn : n = 0
    · simp [hn, hg0, s]
    have hpower := pow_mul_rpow_neg hd (-α) hn
    have hp : ((n ^ (d - 1) : ℕ) : ℝ) * (n : ℝ) ^ (-(d : ℝ) + α) = (n : ℝ) ^ (α - 1) := by
      rw [show -(d : ℝ) + α = -((d : ℝ) + -α) by ring, hpower]
      congr 1
      ring
    simp only [g, s, hn, ite_false]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hC.le]
    congr 1
    rw [← hp]
    ring
  have hscale : 1 ≤ ξ ^ α := Real.one_le_rpow hξ hα.le
  have hterm : 0 ≤ 2 * Real.exp b * (b ^ (-α) * Real.Gamma α) * ξ ^ α := by
    positivity
  let k : ℕ := 2 * d * 3 ^ (d - 1)
  calc
    ∑' x, ENNReal.ofReal (τ x) =
        1 + ∑' x, if x = 0 then 0 else ENNReal.ofReal (τ x) := by
      conv_lhs => rw [tsum_eq_add_tsum_ite 0, hroot, ENNReal.ofReal_one]
      congr 1
      refine tsum_congr fun x => ?_
      by_cases hx : x = 0 <;> simp [hx]
    _ ≤ 1 + ∑' x : Fin d → ℤ, g ⌊‖x‖⌋₊ := add_le_add_right (tsum_le_tsum hpoint) 1
    _ ≤ 1 + (k : ℝ≥0∞) * ∑' n, ((n ^ (d - 1) : ℕ) : ℝ≥0∞) * g n :=
      add_le_add_right (tsum_comp_floor_norm_bounds hd g hg0).2 1
    _ = 1 + (k : ℝ≥0∞) * (ENNReal.ofReal C * ∑' n, s n) := by
      simp_rw [hshell, ENNReal.tsum_mul_left]
    _ ≤ 1 + (k : ℝ≥0∞) * (ENNReal.ofReal C *
        ENNReal.ofReal ((2 * Real.exp b * (b ^ (-α) * Real.Gamma α)) * ξ ^ α)) := by
      gcongr
      exact tsum_radial_exp_le hα hb hξ
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC.le,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [K, k]
      calc
        _ ≤ ξ ^ α + (↑(2 * d * 3 ^ (d - 1)) : ℝ) *
            (C * ((2 * Real.exp b * (b ^ (-α) * Real.Gamma α)) * ξ ^ α)) :=
          add_le_add_left hscale _
        _ = _ := by ring

/-- Uniform susceptibility bounds from the radial cutoff estimates.
The constants depend only on the dimension, exponent and input constants. -/
theorem radial_cutoff_susceptibility_scaling {d : ℕ} (hd : 1 ≤ d)
    {η c C b : ℝ} (hηd : 2 - (d : ℝ) ≤ η) (hη : η < 2)
    (hc : 0 < c) (hC : 0 < C) (hb : 0 < b) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ (ξ : ℝ), 2 ≤ ξ → ∀ (τ : (Fin d → ℤ) → ℝ),
      (∀ x, 0 ≤ τ x) → τ 0 = 1 →
      (∀ x, x ≠ 0 → τ x ≤
        C * ‖x‖ ^ (-(d : ℝ) + 2 - η) * Real.exp (-b * ‖x‖ / ξ)) →
      (∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ ξ → c * ‖x‖ ^ (-(d : ℝ) + 2 - η) ≤ τ x) →
      Summable τ ∧ L * ξ ^ (2 - η) ≤ (∑' x, τ x) ∧ (∑' x, τ x) ≤ U * ξ ^ (2 - η) := by
  let α := 2 - η
  let L := c / (2 : ℝ) ^ d
  let U := 1 + ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) * C *
    (2 * Real.exp b * (b ^ (-α) * Real.Gamma α))
  have hα : 0 < α := sub_pos.2 hη
  have hαd : α ≤ d := by dsimp [α]; linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by
    dsimp [U]
    have := Real.Gamma_pos_of_pos hα
    positivity
  refine ⟨L, U, hL, hU, fun ξ hξ τ hτ hroot hupper hlower => ?_⟩
  simp only [show -(d : ℝ) + 2 - η = -(d : ℝ) + α by dsimp [α]; ring] at hupper hlower
  have hlo := radial_cutoff_lower hd hαd hc hξ τ hlower
  have hup := radial_cutoff_upper hd hα hC hb (by linarith) τ hroot hupper
  have hs : Summable τ := (summable_iff_tsum_ofReal_ne_top hτ).2
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup)
  rw [← ENNReal.ofReal_tsum_of_nonneg hτ hs] at hlo hup
  have hsum : 0 ≤ ∑' x, τ x := tsum_nonneg hτ
  have hξ0 : 0 ≤ ξ := by linarith
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff hsum).1 hlo,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hU.le (Real.rpow_nonneg hξ0 _))).1 hup⟩

/-- If the cutoff length is comparable to `ε^(-ν)` as `ε` decreases to zero,
the susceptibility has exponent `(2-η)*ν` under the uniform cutoff bounds. -/
theorem radial_cutoff_susceptibility_exponent {d : ℕ} (hd : 1 ≤ d)
    {η c C b ν : ℝ} (hηd : 2 - (d : ℝ) ≤ η) (hη : η < 2)
    (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (ξ : ℝ → ℝ) (τ : ℝ → (Fin d → ℤ) → ℝ)
    (hξ : ξ =Θ[𝓝[>] (0 : ℝ)] (fun ε => ε ^ (-ν)))
    (hcut : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      2 ≤ ξ ε ∧ (∀ x, 0 ≤ τ ε x) ∧ τ ε 0 = 1 ∧
      (∀ x, x ≠ 0 → τ ε x ≤
        C * ‖x‖ ^ (-(d : ℝ) + 2 - η) * Real.exp (-b * ‖x‖ / ξ ε)) ∧
      (∀ x, 1 ≤ ‖x‖ → ‖x‖ ≤ ξ ε → c * ‖x‖ ^ (-(d : ℝ) + 2 - η) ≤ τ ε x)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Summable (τ ε)) ∧
      (fun ε => ∑' x, τ ε x) =Θ[𝓝[>] (0 : ℝ)] (fun ε => ε ^ (-(2 - η) * ν)) := by
  obtain ⟨L, U, hL, _, hcomp⟩ := radial_cutoff_susceptibility_scaling hd hηd hη hc hC hb
  have hcut' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Summable (τ ε) ∧ L * ξ ε ^ (2 - η) ≤ (∑' x, τ ε x) ∧
        (∑' x, τ ε x) ≤ U * ξ ε ^ (2 - η) :=
    hcut.mono fun ε h => hcomp (ξ ε) h.1 (τ ε) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have hcompare : (fun ε => ∑' x, τ ε x) =Θ[𝓝[>] (0 : ℝ)] (fun ε => ξ ε ^ (2 - η)) := by
    refine ⟨Asymptotics.IsBigO.of_bound U ?_, Asymptotics.IsBigO.of_bound L⁻¹ ?_⟩
    · filter_upwards [hcut, hcut'] with ε h h'
      have hx0 : 0 ≤ ξ ε := by linarith [h.1]
      simpa only [Real.norm_of_nonneg (tsum_nonneg h.2.1),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] using h'.2.2
    · filter_upwards [hcut, hcut'] with ε h h'
      have hx0 : 0 ≤ ξ ε := by linarith [h.1]
      simp only [Real.norm_of_nonneg (tsum_nonneg h.2.1),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
      rw [inv_mul_eq_div, le_div_iff₀ hL, mul_comm]
      exact h'.2.1
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hPower := hξ.rpow (r := 2 - η) (hcut.mono fun ε h => show 0 ≤ ξ ε by linarith [h.1])
    (hpos.mono fun _ h => Real.rpow_nonneg h.le _)
  have heq : (fun ε : ℝ => (ε ^ (-ν)) ^ (2 - η)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ => ε ^ (-(2 - η) * ν)) := hpos.mono fun ε h => by
    change (ε ^ (-ν)) ^ (2 - η) = ε ^ (-(2 - η) * ν)
    rw [← Real.rpow_mul h.le]
    congr 1
    ring
  exact ⟨hcut'.mono fun _ h => h.1, hcompare.trans (hPower.trans heq.isTheta)⟩

end PercLib.Analysis
