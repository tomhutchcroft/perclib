/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field

/-! # Averaging the marginal ODE forcing

The time average of the weighted forcing converges to the product of the
limiting factor and the constant forcing. Dividing by the factor removes its
limit from the asymptotic coefficient.

## Main results

* `tendsto_marginal_ode_integrating_factor_average` gives the weighted forcing limit.
* `tendsto_marginal_ode_integrating_factor_cancel` gives the limit after division.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PercLib.Analysis

/-- A locally interval-integrable function tending to zero has a vanishing
integrated average from a fixed initial time. -/
private theorem tendsto_interval_integral_div_of_tendsto_zero {f : ℝ → ℝ} {t₀ : ℝ}
    (hint : ∀ t ≥ t₀, IntervalIntegrable f volume t₀ t) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t ↦ (∫ s in t₀..t, f s) / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (by positivity)
  let u := max t₀ (max R 0)
  have htu : t₀ ≤ u := le_max_left _ _
  have hRu : R ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hu : 0 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hprefix : Tendsto (fun t : ℝ ↦ (∫ s in t₀..u, f s) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp hprefix (ε / 2) (by positivity)
  refine ⟨max Q (max u 1), fun t ht ↦ ?_⟩
  have hut : u ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htpos : 0 < t := zero_lt_one.trans_le ((le_max_right _ _).trans
    ((le_max_right _ _).trans ht))
  have hprefixBound : |(∫ s in t₀..u, f s) / t| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hQ t ((le_max_left _ _).trans ht)
  have htail : |∫ s in u..t, f s| ≤ (ε / 2) * (t - u) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u) (b := t) (f := f) (C := ε / 2) (fun x hx ↦ by
        rw [uIoc_of_le hut] at hx
        simpa only [Real.norm_eq_abs, Real.dist_eq, sub_zero] using
          (hR x (hRu.trans hx.1.le)).le)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hut)] using h
  have htailBound : |(∫ s in u..t, f s) / t| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
    exact htail.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hu) (by positivity))
  rw [Real.dist_eq, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals
    (hint u htu) ((hint u htu).symm.trans (hint t (htu.trans hut))), add_div]
  exact (abs_add_le _ _).trans_lt (by linarith only [hprefixBound, htailBound])

/-- The average of the forcing weighted by the factor tends to `K * C`. -/
theorem tendsto_marginal_ode_integrating_factor_average {H E : ℝ → ℝ} {t₀ C K : ℝ}
    (hH : Tendsto H atTop (𝓝 K)) (hE : Tendsto E atTop (𝓝 0))
    (hint : ∀ t ≥ t₀, IntervalIntegrable (fun s ↦ H s * (C + E s)) volume t₀ t) :
    Tendsto (fun t ↦ (1 / t) * (∫ s in t₀..t, H s * (C + E s))) atTop (𝓝 (K * C)) := by
  have hforcing : Tendsto (fun s ↦ H s * (C + E s)) atTop (𝓝 (K * C)) := by
    simpa only [add_zero] using hH.mul (hE.const_add C)
  have hcenter := tendsto_interval_integral_div_of_tendsto_zero
    (fun t ht ↦ (hint t ht).sub (intervalIntegrable_const (c := K * C)))
    (by simpa only [sub_self] using hforcing.sub_const (K * C))
  have hbase : Tendsto (fun t : ℝ ↦ t₀ / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun t : ℝ ↦ (t - t₀) / t) atTop (𝓝 1) := by
    have h := hbase.const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [sub_div, div_self ht.ne']
  have hsum := hcenter.add (hratio.mul_const (K * C))
  rw [one_mul, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [intervalIntegral.integral_sub (hint t ht) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

/-- Dividing by the factor cancels its positive limit from the averaged forcing. -/
theorem tendsto_marginal_ode_integrating_factor_cancel {H E : ℝ → ℝ} {t₀ C K : ℝ}
    (hH : Tendsto H atTop (𝓝 K)) (hK : 0 < K) (hE : Tendsto E atTop (𝓝 0))
    (hint : ∀ t ≥ t₀, IntervalIntegrable (fun s ↦ H s * (C + E s)) volume t₀ t)
    (a B : ℝ) :
    Tendsto (fun t ↦ (B + a * (∫ s in t₀..t, H s * (C + E s))) / (t * H t))
      atTop (𝓝 (a * C)) := by
  have hB : Tendsto (fun t : ℝ ↦ B / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have havg := tendsto_marginal_ode_integrating_factor_average hH hE hint
  have hlim := (hB.add (havg.const_mul a)).div hH hK.ne'
  have hcancel : (0 + a * (K * C)) / K = a * C := by
    field_simp [hK.ne']
    ring
  rw [hcancel] at hlim
  refine hlim.congr fun t ↦ ?_
  let I := ∫ s in t₀..t, H s * (C + E s)
  change (B / t + a * (1 / t * I)) / H t = (B + a * I) / (t * H t)
  rw [div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  ring

end PercLib.Analysis
