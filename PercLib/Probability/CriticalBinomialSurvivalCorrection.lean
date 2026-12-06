/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.GaltonWatsonCriticalSurvival
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Probability.Distributions.Binomial.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Logarithmic correction for critical binomial survival

The reciprocal survival probability has a linear drift with a logarithmic correction.
The forward law is the critical binomial offspring distribution and the root has one
more potential child than subsequent individuals.

## Main results

* `binomial_measureReal_generationSize_pos_recurrence`: the forward recurrence.
* `critical_binomial_survival_log_correction`: the normalized remainder and root equivalent.
* `critical_binomial_generationSize_log_correction`: specialization to the binomial process.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics Finset
open scoped Topology ENNReal

namespace PercLib.Probability

private theorem exists_one_sub_pow_cubic (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ, (1 - x) ^ n =
      1 - n * x + ((n : ℝ) * (n - 1) / 2) * x ^ 2 -
        ((n : ℝ) * (n - 1) * (n - 2) / 6) * x ^ 3 + x ^ 4 * P.eval x := by
  induction n with
  | zero => exact ⟨0, by intro x; simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨(1 - Polynomial.X) * P + Polynomial.C ((n : ℝ) * (n - 1) * (n - 2) / 6), ?_⟩
    intro x
    rw [pow_succ, hP]
    simp only [Nat.cast_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    ring

private theorem exists_binomial_survival_cubic (n : ℕ) (hn : 0 < n) :
    ∃ T : ℝ → ℝ, Continuous T ∧ ∀ x : ℝ,
      1 - (1 - x / n) ^ n = x * (1 - ((n - 1 : ℝ) / (2 * n)) * x +
        ((n - 1 : ℝ) * (n - 2) / (6 * n ^ 2)) * x ^ 2 + x ^ 3 * T x) := by
  obtain ⟨P, hP⟩ := exists_one_sub_pow_cubic n
  let T (x : ℝ) := -P.eval (x / n) / (n : ℝ) ^ 4
  refine ⟨T, ?_, fun x => ?_⟩
  · exact (P.continuous.comp (continuous_id.div_const _)).neg.div_const _
  · rw [hP]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    dsimp only [T]
    field_simp
    ring

private theorem binomial_pmf_genFun (n : ℕ) (p : unitInterval) (s : ℝ) :
    ∑' k : ℕ, ((binomial n p).toPMF k).toReal * s ^ k =
      ((p : ℝ) * s + (1 - (p : ℝ))) ^ n := by
  have hi : Integrable (fun k : ℕ => s ^ k) (binomial n p).toPMF.toMeasure := by
    rw [Measure.toPMF_toMeasure]
    exact integrable_binomial _
  have h := PMF.integral_eq_tsum (binomial n p).toPMF (fun k => s ^ k) hi
  rw [Measure.toPMF_toMeasure] at h
  simp only [smul_eq_mul] at h
  rw [← h]
  have ht := TauCeti.Probability.pgf_binomial n p s
  simpa only [TauCeti.Probability.pgf_def, id_eq, add_comm (1 - (p : ℝ))] using ht

/-- The survival probabilities of a binomial Galton–Watson process satisfy the
binomial branch recurrence, with one initial individual. -/
theorem binomial_measureReal_generationSize_pos_recurrence (n : ℕ) (p : unitInterval) :
    let u (m : ℕ) :=
      (galtonWatsonMeasure (binomial n p).toPMF {ω | 0 < generationSize m ω}).toReal
    u 0 = 1 ∧ ∀ m, u (m + 1) = 1 - (1 - (p : ℝ) * u m) ^ n := by
  intro u
  constructor
  · simp [u, measureReal_generationSize_pos]
  · intro m
    simp only [u, measureReal_generationSize_pos, Function.iterate_succ_apply']
    rw [binomial_pmf_genFun]
    congr 2
    ring

private theorem critical_binomial_recurrence_pos_tendsto {n : ℕ} (hn : 2 ≤ n) {u : ℕ → ℝ}
    (hu₀ : u 0 = 1) (hu : ∀ m, u (m + 1) = 1 - (1 - u m / n) ^ n) :
    (∀ m, 0 < u m) ∧ Tendsto u atTop (𝓝 0) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hstep {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
      0 < 1 - (1 - x / n) ^ n ∧ 1 - (1 - x / n) ^ n < x := by
    have hy₀ : 0 < x / n := div_pos hx hn₀
    have hy₁ : x / n < 1 := (div_lt_one hn₀).mpr (by linarith)
    refine ⟨sub_pos.mpr (pow_lt_one₀ (by linarith) (by linarith) (by omega)), ?_⟩
    have h := one_add_mul_self_lt_rpow_one_add (s := -(x / n)) (by linarith)
      (neg_ne_zero.mpr hy₀.ne') (p := (n : ℝ)) (by linarith)
    have he : (n : ℝ) * -(x / n) = -x := by field_simp
    rw [Real.rpow_natCast, he, ← sub_eq_add_neg 1 (x / n)] at h
    linarith
  have hb (m : ℕ) : 0 < u m ∧ u m ≤ 1 := by
    induction m with
    | zero => rw [hu₀]; norm_num
    | succ m ih =>
      rw [hu]
      exact ⟨(hstep ih.1 ih.2).1, (hstep ih.1 ih.2).2.le.trans ih.2⟩
  have hanti : Antitone u := antitone_nat_of_succ_le fun m => by
    rw [hu]
    exact (hstep (hb m).1 (hb m).2).2.le
  let l := ⨅ m, u m
  have hlim : Tendsto u atTop (𝓝 l) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro y ⟨m, hm⟩; rw [← hm]; exact (hb m).1.le⟩
  have hl₀ : 0 ≤ l := ge_of_tendsto' hlim fun m => (hb m).1.le
  have hl₁ : l ≤ 1 := le_of_tendsto' hlim fun m => (hb m).2
  have hlim' : Tendsto (fun m => u (m + 1)) atTop (𝓝 l) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hψ : Continuous fun x : ℝ => 1 - (1 - x / n) ^ n := by fun_prop
  have heq : l = 1 - (1 - l / n) ^ n :=
    tendsto_nhds_unique hlim' ((hψ.continuousAt.tendsto.comp hlim).congr fun m => (hu m).symm)
  have hz : l = 0 := by
    by_contra hne
    exact (ne_of_lt (hstep (lt_of_le_of_ne hl₀ (Ne.symm hne)) hl₁).2) heq.symm
  exact ⟨fun m => (hb m).1, hz ▸ hlim⟩

private theorem quadratic_limit_of_cubic {F T : ℝ → ℝ} {a b : ℝ}
    (hT : Continuous T) (hF : ∀ x, F x = x * (1 - a * x + b * x ^ 2 + x ^ 3 * T x)) :
    Tendsto (fun x => (F x - x + a * x ^ 2) / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun x => b * x + x ^ 2 * T x := by fun_prop
  have ht : Tendsto (fun x => b * x + x ^ 2 * T x) (𝓝[>] 0) (𝓝 0) := by
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [hF]
  field_simp
  ring

private theorem reciprocal_increment_isBigO {F T : ℝ → ℝ} {a b : ℝ}
    (hT : Continuous T) (hF : ∀ x, F x = x * (1 - a * x + b * x ^ 2 + x ^ 3 * T x)) :
    (fun x => (F x)⁻¹ - x⁻¹ - a - (a ^ 2 - b) * x) =O[𝓝[>] 0] (fun x => x ^ 2) := by
  let D (x : ℝ) := 1 - a * x + b * x ^ 2 + x ^ 3 * T x
  let c := a ^ 2 - b
  let R (x : ℝ) := -T x * (1 + a * x + c * x ^ 2) + a * c - a * b - c * b * x
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hD₀ : D 0 = 1 := by simp [D]
  have hR : Continuous R := by dsimp only [R]; fun_prop
  have hl : Tendsto (fun x => R x / D x) (𝓝[>] 0) (𝓝 (R 0 / D 0)) :=
    ((hR.continuousAt.tendsto).div hD.continuousAt.tendsto (by rw [hD₀]; norm_num)).mono_left
      nhdsWithin_le_nhds
  have hb := hl.isBigO_one ℝ |>.mul (isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0))
  have hd : ∀ᶠ x in 𝓝[>] 0, D x ≠ 0 :=
    (hD.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ))).eventually
      (eventually_ne_nhds (by rw [hD₀]; norm_num))
  refine (hb.congr' ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin, hd] with x (hx : 0 < x) hdx
    change R x / D x * x ^ 2 = (F x)⁻¹ - x⁻¹ - a - c * x
    rw [show F x = x * D x from hF x]
    field_simp [hx.ne', hdx]
    dsimp only [D, R, c]
    ring
  · exact Eventually.of_forall fun x => one_mul (x ^ 2)

private theorem sum_range_isBigO_of_pos {f g : ℕ → ℝ}
    (h : f =O[atTop] g) (hg : ∀ n, 0 < g n) :
    (fun n => ∑ j ∈ range n, f j) =O[atTop] (fun n => ∑ j ∈ range n, g j) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  obtain ⟨m, hm⟩ := eventually_atTop.1 hC
  let B := max C 0 + ∑ j ∈ range m, |f j| / g j
  have hb₀ : 0 ≤ B := add_nonneg (le_max_right _ _) (sum_nonneg fun j _ =>
    div_nonneg (abs_nonneg _) (hg j).le)
  have hCB : C ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right
    (sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hg j).le))
  have hbound (j : ℕ) : |f j| ≤ B * g j := by
    by_cases hj : m ≤ j
    · have h' := hm j hj
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (hg j).le] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right hCB (hg j).le)
    · apply (div_le_iff₀ (hg j)).mp
      exact (single_le_sum (f := fun i => |f i| / g i)
        (fun i _ => div_nonneg (abs_nonneg _) (hg i).le)
        (mem_range.mpr (lt_of_not_ge hj))).trans (le_add_of_nonneg_left (le_max_right _ _))
  refine isBigO_iff.mpr ⟨B, Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (sum_nonneg fun j _ => (hg j).le), mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  simpa only [Real.norm_eq_abs] using hbound j

private theorem harmonic_real_eq_sum_inv_succ (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, sum_range_succ, Rat.cast_add, ih]
    simp

private theorem reciprocal_survival_log_correction {u : ℕ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hu : ∀ m, 0 < u m) (hzero : Tendsto u atTop (𝓝 0))
    (hlead : Tendsto (fun m : ℕ => (m : ℝ) * u m) atTop (𝓝 (1 / a)))
    (hstep : (fun m => (u (m + 1))⁻¹ - (u m)⁻¹ - a - (a ^ 2 - b) * u m)
      =O[atTop] (fun m => (u m) ^ 2)) :
    (fun m : ℕ => (u m)⁻¹ - a * (m : ℝ) - ((a ^ 2 - b) / a) * Real.log (m : ℝ))
      =O[atTop] (fun _ => (1 : ℝ)) := by
  let M (m : ℕ) : ℝ := (m : ℝ) + 1
  let q (m : ℕ) : ℝ := (M m)⁻¹
  let L (m : ℕ) : ℝ := Real.log (M m)
  let c := a ^ 2 - b
  let z (m : ℕ) := (u m)⁻¹
  let d (m : ℕ) := z (m + 1) - z m - a
  have hM (m : ℕ) : 0 < M m := by dsimp only [M]; positivity
  have hq (m : ℕ) : 0 < q m := inv_pos.mpr (hM m)
  have hMtop : Tendsto M atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hLtop : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hMtop
  have h1L : (fun _ : ℕ => (1 : ℝ)) =O[atTop] L := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hLtop.eventually_ge_atTop 1] with m hm
    simpa [Real.norm_of_nonneg (zero_le_one.trans hm)] using hm
  have hMq : Tendsto (fun m => M m * u m) atTop (𝓝 (1 / a)) := by
    have h := hlead.add hzero
    rw [add_zero] at h
    exact h.congr fun m => by dsimp only [M]; ring
  have huO : u =O[atTop] q := by
    have h := hMq.isBigO_one ℝ |>.mul (isBigO_refl q atTop)
    refine h.congr (fun m => ?_) (fun m => one_mul (q m))
    dsimp only [q]
    field_simp [(hM m).ne']
  have hu₂ : (fun m => u m ^ 2) =O[atTop] u := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hzero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))]
      with m hm
    have h := (hu m).le
    change ‖u m ^ 2‖ ≤ 1 * ‖u m‖
    rw [Real.norm_of_nonneg h, Real.norm_of_nonneg (sq_nonneg (u m)), one_mul, pow_two]
    exact mul_le_of_le_one_right h hm.le
  have hd : d =O[atTop] q := by
    have hh := (hstep.trans (hu₂.trans huO)).add (huO.const_mul_left c)
    exact hh.congr (fun m => by dsimp only [z, d, c]; ring) (fun _ => rfl)
  have hsum := sum_range_isBigO_of_pos hd hq
  have htel (f : ℕ → ℝ) (m : ℕ) :
      (∑ j ∈ range m, (d j - f j)) = z m - a * m - z 0 - ∑ j ∈ range m, f j := by
    rw [sum_sub_distrib]
    have hw : ∑ j ∈ range m, (z (j + 1) - z j) = z m - z 0 := sum_range_sub z m
    have hh : ∑ j ∈ range m, d j = (∑ j ∈ range m, (z (j + 1) - z j)) - m * a := by
      simp only [d, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hh, hw]
    ring
  have hH (m : ℕ) : (∑ j ∈ range m, q j) = (harmonic m : ℝ) :=
    (harmonic_real_eq_sum_inv_succ m).symm
  have hharm : (fun m : ℕ => (harmonic m : ℝ)) =O[atTop] L := by
    have h := (Real.tendsto_harmonic_sub_log_add_one.isBigO_one ℝ |>.trans h1L).add
      (isBigO_refl L atTop)
    exact h.congr (fun m => by dsimp only [L, M]; ring) (fun _ => rfl)
  have hzO : (fun m : ℕ => z m - a * M m) =O[atTop] L := by
    have h := hsum.trans (hharm.congr_left (fun m => (hH m).symm))
    have hh := h.add (h1L.const_mul_left (z 0 - a))
    exact hh.congr (fun m => by
      have hw := htel (fun _ => 0) m
      simp only [sub_zero, sum_const_zero] at hw
      rw [hw]
      dsimp only [M]
      ring) (fun _ => rfl)
  have huDiff : (fun m => u m - (1 / a) * q m) =O[atTop] (fun m => L m * q m ^ 2) := by
    have h := ((hzO.neg_left.mul huO).mul (isBigO_refl q atTop)).const_mul_left (1 / a)
    refine h.congr (fun m => ?_) (fun m => by ring)
    dsimp only [q, z]
    field_simp [(hM m).ne', ha.ne', (hu m).ne']
    ring
  have hqO : (fun m => q m ^ 2) =O[atTop] (fun m => L m * q m ^ 2) := by
    have h := h1L.mul (isBigO_refl (fun m => q m ^ 2) atTop)
    exact h.congr (fun _ => one_mul _) (fun _ => rfl)
  let e (m : ℕ) := d m - (c / a) * q m
  have heO : e =O[atTop] (fun m => L m * q m ^ 2) := by
    have h := (hstep.trans ((huO.pow 2).trans hqO)).add (huDiff.const_mul_left c)
    exact h.congr (fun m => by dsimp only [e, d, z, c]; ring) (fun _ => rfl)
  have hL : L =O[atTop] (fun m => M m ^ (1 / 2 : ℝ)) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto hMtop).isBigO
  have hpow : (fun m => L m * q m ^ 2) =O[atTop] (fun m => M m ^ (-(3 / 2) : ℝ)) := by
    refine (hL.mul (isBigO_refl (fun m => q m ^ 2) atTop)).congr_right fun m => ?_
    dsimp only [q]
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hM m).le,
      ← Real.rpow_add (hM m)]
    norm_num
  have hP : Summable (fun m => M m ^ (-(3 / 2) : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (show (-(3 / 2) : ℝ) < -1 by norm_num)
    exact ((summable_nat_add_iff 1).mpr h).congr (fun m => by simp [M, Nat.cast_succ])
  have hsumE := summable_of_isBigO_nat hP (heO.trans hpow)
  have hb := hsumE.hasSum.tendsto_sum_nat.isBigO_one ℝ |>.add
    (Real.tendsto_harmonic_sub_log.isBigO_one ℝ |>.const_mul_left (c / a))
  have hb' := hb.add (isBigO_refl (fun _ : ℕ => (1 : ℝ)) atTop |>.const_mul_left (z 0))
  refine hb'.congr (fun m => ?_) (fun _ => rfl)
  rw [mul_one]
  change (∑ j ∈ range m, (d j - (c / a) * q j)) +
      (c / a) * ((harmonic m : ℝ) - Real.log (m : ℝ)) + z 0 =
    z m - a * m - ((a ^ 2 - b) / a) * Real.log (m : ℝ)
  rw [htel, ← mul_sum, hH, show a ^ 2 - b = c from rfl]
  ring

private theorem survival_of_leading_isBigO_inv {u : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun m : ℕ => (m : ℝ) * u m) atTop (𝓝 c)) :
    u =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
  have h' := (h.isBigO_one ℝ).mul (isBigO_refl (fun m : ℕ => (m : ℝ)⁻¹) atTop)
  refine h'.congr' ?_ (Eventually.of_forall fun m => one_mul _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

private theorem reciprocal_log_to_relative {u : ℕ → ℝ} {a c : ℝ}
    (ha : 0 < a) (hu : ∀ m, 0 < u m)
    (hlead : Tendsto (fun m : ℕ => (m : ℝ) * u m) atTop (𝓝 (1 / a)))
    (hZ : (fun m : ℕ => (u m)⁻¹ - a * (m : ℝ) - c * Real.log (m : ℝ))
      =O[atTop] (fun _ => (1 : ℝ))) :
    (fun m : ℕ => a * (m : ℝ) * u m - 1 + (c / a) * Real.log (m : ℝ) / (m : ℝ))
      =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
  let w (m : ℕ) := (u m)⁻¹ - a * (m : ℝ)
  let L (m : ℕ) := Real.log (m : ℝ)
  let I (m : ℕ) := (m : ℝ)⁻¹
  let r (m : ℕ) := w m - c * L m
  let G (m : ℕ) := a * (m : ℝ) * u m - 1 + (c / a) * L m / (m : ℝ)
  have h1L : (fun _ : ℕ => (1 : ℝ)) =O[atTop] L := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with m hm
    have hLm : 1 ≤ L m := hm
    rw [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans hLm)]
    exact hLm
  have hWO : w =O[atTop] L := by
    have hw := (hZ.trans h1L).add ((isBigO_refl L atTop).const_mul_left c)
    exact hw.congr (fun m => by dsimp only [L, w]; ring) (fun _ => rfl)
  have hL : L =O[atTop] (fun m : ℕ => (m : ℝ) ^ (1 / 2 : ℝ)) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop).isBigO
  have hWO₂ : (fun m => w m ^ 2) =O[atTop] (fun m : ℕ => (m : ℝ)) := by
    refine ((hWO.trans hL).pow 2).congr_right fun m => ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hU : u =O[atTop] I := survival_of_leading_isBigO_inv hlead
  have hh : (fun m => w m ^ 2 * u m) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine (hWO₂.mul hU).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact mul_inv_cancel₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)
  have hR : r =O[atTop] (fun _ => (1 : ℝ)) := hZ
  have hG : (fun m : ℕ => (m : ℝ) * G m) =O[atTop] (fun _ => (1 : ℝ)) := by
    have hb := (hh.const_mul_left (1 / a)).sub (hR.const_mul_left (1 / a))
    refine hb.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    dsimp only [w, r, G]
    field_simp [hm', ha.ne', (hu m).ne']
    ring
  change G =O[atTop] I
  refine (hG.mul (isBigO_refl I atTop)).congr' ?_
    (Eventually.of_forall fun m => one_mul _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  dsimp only [I]
  field_simp

private theorem not_isBigO_relative_of_log {u : ℕ → ℝ} {a d : ℝ} (hd : d ≠ 0)
    (h : (fun m : ℕ => a * (m : ℝ) * u m - 1 + d * Real.log (m : ℝ) / (m : ℝ))
      =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹)) :
    ¬ (fun m : ℕ => a * (m : ℝ) * u m - 1) =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
  intro h'
  have he : (fun m : ℕ => d * Real.log (m : ℝ) / (m : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) :=
    (h.sub h').congr (fun m => by ring) fun _ => rfl
  have hlog : (fun m : ℕ => Real.log (m : ℝ)) =O[atTop] (fun _ => (1 : ℝ)) := by
    have ht := (he.mul (isBigO_refl (fun m : ℕ => (m : ℝ)) atTop)).const_mul_left d⁻¹
    refine ht.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      exact inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0)
  obtain ⟨B, hB⟩ := isBigO_iff.mp hlog
  have htop : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, hlarge⟩ := (hB.and (htop.eventually_gt_atTop (max B 0))).exists
  rw [norm_one, mul_one, Real.norm_of_nonneg ((le_max_right _ _).trans hlarge.le)] at hm
  exact (not_lt_of_ge hm) ((le_max_left _ _).trans_lt hlarge)

private theorem tendsto_root_survival_mul {n : ℕ} (hn : 0 < n) {u v : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 0))
    (hlead : Tendsto (fun m : ℕ => (m : ℝ) * u m) atTop (𝓝 (1 / a)))
    (hv : ∀ m, v (m + 1) = 1 - (1 - u m / n) ^ (n + 1)) :
    Tendsto (fun m : ℕ => (m : ℝ) * v m) atTop (𝓝 (((n : ℝ) + 1) / (n * a))) := by
  obtain ⟨T, hT, h⟩ := exists_binomial_survival_cubic (n + 1) (by omega)
  let D (x : ℝ) :=
    let r : ℝ := (n : ℝ) + 1
    let t := x * r / n
    r / n * (1 - ((r - 1) / (2 * r)) * t + ((r - 1) * (r - 2) / (6 * r ^ 2)) * t ^ 2 + t ^ 3 * T t)
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hD₀ : D 0 = ((n : ℝ) + 1) / n := by simp [D]
  have he (x : ℝ) : 1 - (1 - x / n) ^ (n + 1) = x * D x := by
    have hr : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hx : x / (n : ℝ) = (x * ((n : ℝ) + 1) / n) / ((n : ℝ) + 1) := by
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp [hr, hn']
    rw [hx, ← Nat.cast_succ (R := ℝ), h]
    dsimp only [D]
    rw [Nat.cast_succ]
    ring
  have hDlim := hD.continuousAt.tendsto.comp hu
  rw [hD₀] at hDlim
  have hm := hlead.add hu
  rw [add_zero] at hm
  have hm' : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * u m) atTop (𝓝 (1 / a)) :=
    hm.congr fun m => by ring
  have hmul := hm'.mul hDlim
  rw [show 1 / a * (((n : ℝ) + 1) / n) = ((n : ℝ) + 1) / (n * a) by ring] at hmul
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hmul.congr fun m => ?_
  dsimp only [Function.comp_apply]
  rw [hv, he, Nat.cast_succ]
  ring

/-- The critical binomial recurrence has the logarithmic relative correction, and the
leading relative error cannot have order inverse generation. The root uses degree
one larger than the forward vertex. -/
theorem critical_binomial_survival_log_correction {n : ℕ} (hn : 2 ≤ n)
    (u v : ℕ → ℝ) (hu₀ : u 0 = 1)
    (hu : ∀ m, u (m + 1) = 1 - (1 - u m / n) ^ n) (_hv₀ : v 0 = 1)
    (hv : ∀ m, v (m + 1) = 1 - (1 - u m / n) ^ (n + 1)) :
    let a : ℝ := ((n : ℝ) - 1) / (2 * n)
    let d : ℝ := ((n : ℝ) + 1) / (3 * ((n : ℝ) - 1))
    ((fun m : ℕ => a * (m : ℝ) * u m - 1 + d * Real.log (m : ℝ) / (m : ℝ))
      =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹)) ∧
    (¬ (fun m : ℕ => a * (m : ℝ) * u m - 1) =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹)) ∧
    v ~[atTop] (fun m : ℕ => 2 * ((n : ℝ) + 1) / (((n : ℝ) - 1) * (m : ℝ))) := by
  intro a d
  have hn' : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hn₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  have ha : 0 < a := by dsimp only [a]; exact div_pos (by linarith) (by positivity)
  let b := ((n : ℝ) - 1) * ((n : ℝ) - 2) / (6 * (n : ℝ) ^ 2)
  obtain ⟨T, hT, hpoly⟩ := exists_binomial_survival_cubic n hn'
  obtain ⟨hpos, hzero⟩ := critical_binomial_recurrence_pos_tendsto hn hu₀ hu
  have hlead := PercLib.Analysis.tendsto_mul_of_quadratic_recursion ha
    (quadratic_limit_of_cubic hT hpoly) hpos hu hzero
  have hstep := (reciprocal_increment_isBigO hT hpoly).comp_tendsto
    (PercLib.Analysis.tendsto_nhdsWithin_Ioi_of_pos hpos hzero)
  have hstep' : (fun m => (u (m + 1))⁻¹ - (u m)⁻¹ - a - (a ^ 2 - b) * u m)
      =O[atTop] (fun m => (u m) ^ 2) :=
    hstep.congr (fun m => by rw [hu]; rfl) (fun _ => rfl)
  have hz := reciprocal_survival_log_correction ha hpos hzero hlead hstep'
  have hc : ((a ^ 2 - b) / a) / a = d := by
    dsimp only [a, b, d]
    field_simp
    ring
  have hrel := reciprocal_log_to_relative ha hpos hlead hz
  rw [hc] at hrel
  refine ⟨hrel, not_isBigO_relative_of_log (d := d) ?_ hrel, ?_⟩
  · dsimp only [d]
    exact div_ne_zero (by positivity) (by linarith)
  · have hroot := tendsto_root_survival_mul hn' hzero hlead hv
    have hconstant : ((n : ℝ) + 1) / (n * a) = 2 * ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
      dsimp only [a]
      field_simp
    rw [hconstant] at hroot
    apply isEquivalent_of_tendsto_one
    have h := hroot.mul_const (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1)))
    have he : 2 * ((n : ℝ) + 1) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) = 1 := by
      field_simp
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    change (m : ℝ) * v m * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) =
      v m / (2 * ((n : ℝ) + 1) / (((n : ℝ) - 1) * (m : ℝ)))
    field_simp

/-- Logarithmic correction for the actual forward Galton–Watson survival probabilities
and the root survival obtained by taking the union of its independent branches. -/
theorem critical_binomial_generationSize_log_correction {n : ℕ} (hn : 2 ≤ n) :
    let p : unitInterval := ⟨(n : ℝ)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))⟩
    let u (m : ℕ) :=
      (galtonWatsonMeasure (binomial n p).toPMF {ω | 0 < generationSize m ω}).toReal
    let v : ℕ → ℝ
      | 0 => 1
      | m + 1 => 1 - (1 - u m / n) ^ (n + 1)
    let a : ℝ := ((n : ℝ) - 1) / (2 * n)
    let d : ℝ := ((n : ℝ) + 1) / (3 * ((n : ℝ) - 1))
    (∃ e : ℕ → ℝ, e =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) ∧
      ∀ᶠ m : ℕ in atTop,
        u m = (2 * (n : ℝ) / (((n : ℝ) - 1) * (m : ℝ))) *
          (1 - d * Real.log (m : ℝ) / (m : ℝ) + e m)) ∧
    (¬ (fun m : ℕ => a * (m : ℝ) * u m - 1) =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹)) ∧
    v ~[atTop] (fun m : ℕ => 2 * ((n : ℝ) + 1) / (((n : ℝ) - 1) * (m : ℝ))) := by
  intro p u v a d
  obtain ⟨h₀, h⟩ := binomial_measureReal_generationSize_pos_recurrence n p
  have hrec (m : ℕ) : u (m + 1) = 1 - (1 - u m / n) ^ n := by
    have h' : u (m + 1) = 1 - (1 - (p : ℝ) * u m) ^ n := h m
    rw [h', show (p : ℝ) * u m = u m / n by
      change (n : ℝ)⁻¹ * u m = _
      ring]
  obtain ⟨herror, hnot, hroot⟩ :=
    critical_binomial_survival_log_correction hn u v h₀ hrec rfl (fun _ => rfl)
  let e (m : ℕ) := a * (m : ℝ) * u m - 1 + d * Real.log (m : ℝ) / (m : ℝ)
  refine ⟨⟨e, herror, ?_⟩, hnot, hroot⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hn₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  dsimp only [e, a]
  field_simp
  ring

end PercLib.Probability
