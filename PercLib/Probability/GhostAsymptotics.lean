/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New proofs, written on 2026-11-26. No upstream proof is copied and no definition is added.
Reference: H. Heydenreich, R. van der Hofstad, *Progress in high-dimensional percolation and
random graphs* (2017), Chapter 3 exercises; W. Feller, *An introduction to probability theory
and its applications II*, XIII.5.
-/
module

public import PercLib.Probability.GhostTransform
public import PercLib.Probability.DiscreteLayerCake
public import PercLib.Analysis.Tauberian.Laplace
public import PercLib.Analysis.RegularVariation.Algebra
public import Mathlib.Analysis.PSeries
public import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Exact small-field asymptotics of the ghost transform

Let `T : Ω → ℕ∞` be measurable on a probability space, `F(n) = P(T ≥ n)` and, for
`0 < γ < 1`, `m(γ) = E[1 - (1 - γ)^T]`. With `h = -log(1 - γ)` this is the ghost transform
`M(h) = E[1 - e^{-hT}]` of `GhostTransform.lean`. If `F(n) ~ A n^{-α}` with `A, α > 0`, then
`P(T = ∞) = 0` and, as `γ ↓ 0`,

* `m(γ) ~ A Γ(1-α) γ^α` for `α < 1`,
* `m(γ) ~ A γ log(1/γ)` for `α = 1`,
* `m(γ) ~ γ E T`, with `E T < ∞`, for `α > 1`.

If only `log F(n) / log n → -α`, then `log m(γ) / log γ → min(α, 1)`.

## Main results

* `tendsto_neg_log_one_sub_div`: `-log(1-γ)/γ → 1`.
* `lintegral_enat_eq_tsum`: `E T = ∑_{n ≥ 0} P(T ≥ n+1)`.
* `measure_eq_top_eq_zero_of_tendsto_div_rpow`: a power tail forces `P(T = ∞) = 0`.
* `tendsto_ghost_neg_log_div_gamma`, `tendsto_ghost_neg_log_div_of_eq_one`,
  `tendsto_ghost_neg_log_div_mean`, `tendsto_log_ghost_neg_log_div_log`: the four regimes,
  in `γ`; `tendsto_tsum_div_tsum_of_tendsto_div` compares Abel sums.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped ENNReal Topology

namespace PercLib.Probability

open PercLib.Analysis

/-! ### The change of variables `h = -log(1 - γ)` -/

/-- `-log(1 - γ) ↓ 0` as `γ ↓ 0`. -/
theorem tendsto_neg_log_one_sub_nhdsGT :
    Tendsto (fun γ : ℝ => -Real.log (1 - γ)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : ContinuousAt (fun γ : ℝ => -Real.log (1 - γ)) 0 :=
      ((continuous_const.sub continuous_id).continuousAt.log (by norm_num)).neg
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
    have := Real.log_neg (show 0 < 1 - γ by linarith [hγ.2]) (by linarith [hγ.1])
    exact neg_pos.2 this

/-- `-log(1 - γ) / γ → 1` as `γ ↓ 0`. -/
theorem tendsto_neg_log_one_sub_div :
    Tendsto (fun γ : ℝ => -Real.log (1 - γ) / γ) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun γ : ℝ => -Real.log (1 - γ)) 1 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)).neg
    convert this using 1
    · ext y; simp
    · simp
  refine hd.tendsto_slope_zero_right.congr fun t => ?_
  simp [div_eq_inv_mul]

/-- Transfer of an asymptotic equivalence in `h` to one in `γ`, through `h = -log(1 - γ)`. -/
theorem tendsto_comp_neg_log_one_sub {M g g' : ℝ → ℝ}
    (hM : Tendsto (fun h => M h / g h) (𝓝[>] 0) (𝓝 1))
    (hg : Tendsto (fun γ => g (-Real.log (1 - γ)) / g' γ) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun γ => M (-Real.log (1 - γ)) / g' γ) (𝓝[>] 0) (𝓝 1) := by
  have h := (hM.comp tendsto_neg_log_one_sub_nhdsGT).mul hg
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hg.eventually (eventually_ne_nhds one_ne_zero)] with γ hγ
  have hg0 : g (-Real.log (1 - γ)) ≠ 0 := fun h0 => hγ (by simp [h0])
  simp only [Function.comp_apply]
  field_simp [hg0]

/-! ### Tails -/

/-- If `F(n)/(A n^{-α}) → 1` with `A > 0`, then eventually
`A/2 · n^{-α} ≤ F(n) ≤ 2A n^{-α}`. -/
theorem eventually_bounds_of_tendsto_div_rpow {F : ℕ → ℝ} {A α : ℝ} (hA : 0 < A)
    (htail : Tendsto (fun n : ℕ => F n / (A * (n : ℝ) ^ (-α))) atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, A / 2 * (n : ℝ) ^ (-α) ≤ F n ∧ F n ≤ 2 * A * (n : ℝ) ^ (-α) := by
  filter_upwards [htail.eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) < 2 by norm_num)), eventually_ge_atTop 1] with n hn hn1
  have hpos : 0 < A * (n : ℝ) ^ (-α) :=
    mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _)
  have h1 := (lt_div_iff₀ hpos).1 hn.1
  have h2 := (div_lt_iff₀ hpos).1 hn.2
  constructor <;> nlinarith

/-- If `F(n)/(A n^{-α}) → 1` with `A, α > 0`, then `F(n) → 0`. -/
theorem tendsto_zero_of_tendsto_div_rpow {F : ℕ → ℝ} {A α : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hF0 : ∀ n, 0 ≤ F n)
    (htail : Tendsto (fun n : ℕ => F n / (A * (n : ℝ) ^ (-α))) atTop (𝓝 1)) :
    Tendsto F atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => 2 * A * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul (2 * A)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall hF0)
    ((eventually_bounds_of_tendsto_div_rpow hA htail).mono fun n hn => hn.2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → ℕ∞}

/-- **Mean as a sum of tails.** `E T = ∑_{n ≥ 0} P(T ≥ n + 1)`. -/
theorem lintegral_enat_eq_tsum (hT : Measurable T) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ T ω} := by
  rw [MeasureTheory.lintegral_enat_eq_tsum μ
    (fun n => hT (show MeasurableSet (Set.Ioi (n : ℕ∞)) from trivial))]
  congr 1
  ext n
  congr 1
  ext ω
  change (n : ℕ∞) < T ω ↔ ((n + 1 : ℕ) : ℕ∞) ≤ T ω
  induction T ω using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [ENat.natCast_lt_natCast, ENat.natCast_le_natCast, Nat.succ_le_iff]

/-- Tails tending to zero force `P(T = ∞) = 0`. -/
theorem measure_eq_top_eq_zero_of_tendsto [IsFiniteMeasure μ]
    (h0 : Tendsto (fun n : ℕ => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal) atTop (𝓝 0)) :
    μ {ω | T ω = ⊤} = 0 := by
  have hle : (μ {ω | T ω = ⊤}).toReal ≤ 0 :=
    ge_of_tendsto h0 (Eventually.of_forall fun n => ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun ω (hω : T ω = ⊤) => by simp [hω]))
  rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle ENNReal.toReal_nonneg) with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

/-- Under `P(T ≥ n) ~ A n^{-α}` with `A, α > 0`, `P(T = ∞) = 0`. -/
theorem measure_eq_top_eq_zero_of_tendsto_div_rpow [IsFiniteMeasure μ] {A α : ℝ} (hA : 0 < A)
    (hα : 0 < α)
    (htail : Tendsto (fun n : ℕ => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / (A * (n : ℝ) ^ (-α)))
      atTop (𝓝 1)) :
    μ {ω | T ω = ⊤} = 0 :=
  measure_eq_top_eq_zero_of_tendsto
    (tendsto_zero_of_tendsto_div_rpow hA hα (fun _ => ENNReal.toReal_nonneg) htail)

/-! ### The case `α > 1` -/

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- If `E T` is finite and positive, `M(h) ~ h E T` as `h ↓ 0`. -/
theorem tendsto_ghost_div_mul_mean (hT : Measurable T) (hfin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ ⊤)
    (hpos : ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ 0) :
    Tendsto (fun h : ℝ =>
      (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal /
        (h * (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ).toReal)) (𝓝[>] 0) (𝓝 1) := by
  have hE : 0 < (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ).toReal := ENNReal.toReal_pos hpos hfin
  have h2 := ((ENNReal.tendsto_toReal hfin).comp
    (tendsto_lintegral_ghost_div (μ := μ) hT)).div_const (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ).toReal
  rw [div_self hE.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal hh.le]
  rw [div_div]

/-- Under `P(T ≥ n) ~ A n^{-α}` with `α > 1`, the mean is finite and positive. -/
theorem lintegral_enat_ne_top_and_ne_zero (hT : Measurable T) {A α : ℝ} (hA : 0 < A)
    (hα : 1 < α)
    (htail : Tendsto (fun n : ℕ => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / (A * (n : ℝ) ^ (-α)))
      atTop (𝓝 1)) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ ⊤ ∧ ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_bounds_of_tendsto_div_rpow hA htail)
  have hfin : ∀ j : ℕ, μ {ω | (j : ℕ∞) ≤ T ω} ≠ ⊤ := fun j => measure_ne_top μ _
  rw [lintegral_enat_eq_tsum hT]
  constructor
  · have hle : ∀ n : ℕ, 1 ≤ n → (μ {ω | (n : ℕ∞) ≤ T ω}).toReal ≤
        max (2 * A) ((N : ℝ) ^ α) * (n : ℝ) ^ (-α) :=
      tail_le_of_ge (by linarith) fun n hn _ => (hN n hn).2
    have hs : Summable fun n : ℕ => (μ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ T ω}).toReal := by
      refine Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg)
        (fun n => hle (n + 1) (by omega)) ?_
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -α < -1 by linarith))
      simpa using this
    have := ENNReal.ofReal_tsum_of_nonneg (fun n => ENNReal.toReal_nonneg) hs
    simp only [ENNReal.ofReal_toReal (hfin _)] at this
    rw [← this]
    exact ENNReal.ofReal_ne_top
  · intro h0
    have hterm := (tsum_eq_zero_iff.1 h0) N
    have hpos : 0 < (μ {ω | ((N + 1 : ℕ) : ℕ∞) ≤ T ω}).toReal :=
      lt_of_lt_of_le (mul_pos (half_pos hA) (Real.rpow_pos_of_pos (by positivity) _))
        (hN (N + 1) (by omega)).1
    rw [hterm] at hpos
    simp at hpos

omit [IsProbabilityMeasure μ] in
/-- **`α > 1`, in `γ`.** `m(γ) ~ γ E T` as `γ ↓ 0` when `0 < E T < ∞`. -/
theorem tendsto_ghost_neg_log_div_mean (hT : Measurable T)
    (hfin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ ⊤) (hpos : ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ 0) :
    Tendsto (fun γ : ℝ =>
      (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
        ∂μ).toReal / (γ * (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ).toReal)) (𝓝[>] 0) (𝓝 1) := by
  have hE : 0 < (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ).toReal := ENNReal.toReal_pos hpos hfin
  refine tendsto_comp_neg_log_one_sub (g := fun h => h * (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ).toReal)
    (M := fun h => (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal)
    (tendsto_ghost_div_mul_mean (μ := μ) hT hfin hpos) ?_
  refine tendsto_neg_log_one_sub_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  field_simp

/-! ### The series in `γ` and Abel sums -/

/-- For `0 < γ < 1`, `m(γ) = γ ∑_{n ≥ 0} (1-γ)^n P(T ≥ n+1)`. -/
theorem ghost_neg_log_toReal_eq_tsum (hT : Measurable T) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
      ∂μ).toReal = γ * ∑' n : ℕ, (1 - γ) ^ n * (μ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ T ω}).toReal := by
  have hh : 0 < -Real.log (1 - γ) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  have he : Real.exp (-(-Real.log (1 - γ))) = 1 - γ := by
    rw [neg_neg, Real.exp_log (by linarith)]
  rw [lintegral_ghost_eq_tsum hT hh, he, ENNReal.toReal_mul, ENNReal.tsum_toReal_eq]
  · rw [show 1 - (1 - γ) = γ by ring, ENNReal.toReal_ofReal hγ0.le]
    congr 1
    refine tsum_congr fun n => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
  · intro n
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)

/-- **Comparison of Abel sums.** If `0 ≤ a ≤ K`, `0 < b ≤ K`, `a n / b n → 1` and
`∑ (1-γ)^n b n → ∞` as `γ ↓ 0`, then `∑ (1-γ)^n a n ~ ∑ (1-γ)^n b n`. -/
theorem tendsto_tsum_div_tsum_of_tendsto_div {a b : ℕ → ℝ} {K : ℝ}
    (ha0 : ∀ n, 0 ≤ a n) (haK : ∀ n, a n ≤ K) (hb : ∀ n, 0 < b n) (hbK : ∀ n, b n ≤ K)
    (hab : Tendsto (fun n => a n / b n) atTop (𝓝 1))
    (hdiv : Tendsto (fun γ : ℝ => ∑' n : ℕ, (1 - γ) ^ n * b n) (𝓝[>] 0) atTop) :
    Tendsto (fun γ : ℝ => (∑' n : ℕ, (1 - γ) ^ n * a n) / ∑' n : ℕ, (1 - γ) ^ n * b n)
      (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 ≤ K := (hb 0).le.trans (hbK 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hab) (ε / 2) (half_pos hε))
  have hN' : ∀ n ≥ N, (1 - ε / 2) * b n ≤ a n ∧ a n ≤ (1 + ε / 2) * b n := fun n hn => by
    have h := hN n hn
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ (hb n),
      div_lt_iff₀ (hb n)] at h
    constructor <;> nlinarith [hb n]
  set I : ℕ → ℝ := fun n => if n < N then K else 0 with hI
  have hI0 : ∀ n ∉ range N, I n = 0 := fun n hn => by
    simp only [hI, Finset.mem_range] at hn ⊢
    simp [hn]
  have hIs : Summable I := summable_of_ne_finset_zero hI0
  have hIt : ∑' n, I n = N * K := by
    rw [tsum_eq_sum hI0, Finset.sum_congr rfl fun n hn =>
      (show I n = K by simp [hI, Finset.mem_range.1 hn])]
    simp
  filter_upwards [hdiv.eventually (eventually_gt_atTop (4 * K * N / ε)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with γ hS hγ
  set x := 1 - γ with hx
  have hx0 : 0 ≤ x := by linarith [hγ.2]
  have hx1 : x < 1 := by linarith [hγ.1]
  have hgeo := summable_geometric_of_lt_one hx0 hx1
  have hsa : Summable fun n => x ^ n * a n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hx0 n) (ha0 n))
      (fun n => mul_le_mul_of_nonneg_left (haK n) (pow_nonneg hx0 n))
      (hgeo.mul_right K)
  have hsb : Summable fun n => x ^ n * b n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hx0 n) (hb n).le)
      (fun n => mul_le_mul_of_nonneg_left (hbK n) (pow_nonneg hx0 n))
      (hgeo.mul_right K)
  set Sa := ∑' n, x ^ n * a n
  set Sb := ∑' n, x ^ n * b n
  have hSpos : 0 < Sb := lt_of_le_of_lt (by positivity) hS
  have hNK : (N : ℝ) * K < ε / 4 * Sb := by
    rw [div_lt_iff₀ hε] at hS
    nlinarith
  have hup : Sa ≤ (1 + ε / 2) * Sb + N * K := by
    rw [← hIt, ← tsum_mul_left, ← Summable.tsum_add (hsb.mul_left _) hIs]
    refine Summable.tsum_le_tsum (fun n => ?_) hsa ((hsb.mul_left _).add hIs)
    have hp1 := pow_le_one₀ hx0 hx1.le (n := n)
    have hp0 := pow_nonneg hx0 n
    by_cases hn : n < N
    · simp only [hI, hn, ↓reduceIte]
      nlinarith [haK n, ha0 n, hb n, mul_nonneg hp0 (hb n).le]
    · simp only [hI, hn, ↓reduceIte, add_zero]
      have := (hN' n (not_lt.1 hn)).2
      nlinarith
  have hlow : (1 - ε / 2) * Sb - N * K ≤ Sa := by
    rw [← hIt, ← tsum_mul_left, ← Summable.tsum_sub (hsb.mul_left _) hIs]
    refine Summable.tsum_le_tsum (fun n => ?_) ((hsb.mul_left _).sub hIs) hsa
    have hp1 := pow_le_one₀ hx0 hx1.le (n := n)
    have hp0 := pow_nonneg hx0 n
    by_cases hn : n < N
    · simp only [hI, hn, ↓reduceIte]
      nlinarith [hbK n, ha0 n, hb n, mul_nonneg hp0 (hb n).le, mul_nonneg hp0 (ha0 n),
        mul_le_mul_of_nonneg_left (hbK n) hp0]
    · simp only [hI, hn, ↓reduceIte, sub_zero]
      have := (hN' n (not_lt.1 hn)).1
      nlinarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hSpos]
    nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ hSpos]
    nlinarith

/-! ### The case `α = 1` -/

/-- `∑_{n ≥ 0} x^n / (n+1) = -log(1-x)/x` for `0 < x < 1`. -/
theorem hasSum_pow_div_succ {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => x ^ n / (n + 1)) (-Real.log (1 - x) / x) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1)).div_const x
  refine h.congr_fun fun n => ?_
  field_simp
  ring

/-- **`α = 1`, in `γ`.** If `P(T ≥ n) ~ A/n`, then `m(γ) ~ A γ log(1/γ)` as `γ ↓ 0`. -/
theorem tendsto_ghost_neg_log_div_of_eq_one (hT : Measurable T) {A : ℝ} (hA : 0 < A)
    (htail : Tendsto (fun n : ℕ => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / (A * (n : ℝ) ^ (-1 : ℝ)))
      atTop (𝓝 1)) :
    Tendsto (fun γ : ℝ =>
      (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
        ∂μ).toReal / (A * γ * Real.log (1 / γ))) (𝓝[>] 0) (𝓝 1) := by
  set F : ℕ → ℝ := fun n => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal with hF
  have hF1 : ∀ n, F n ≤ 1 := fun n =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hab : Tendsto (fun n : ℕ => F (n + 1) / (A / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 htail).congr fun n => ?_
    simp [hF, Real.rpow_neg_one, div_eq_mul_inv]
  have hSb : ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∑' n : ℕ, (1 - γ) ^ n * (A / ((n : ℝ) + 1)) = A * (-Real.log γ / (1 - γ)) := by
    intro γ h0 h1
    have h := (hasSum_pow_div_succ (show 0 < 1 - γ by linarith) (by linarith)).mul_left A
    rw [sub_sub_cancel] at h
    rw [← h.tsum_eq]
    congr 1
    ext n
    ring
  have hdiv : Tendsto (fun γ : ℝ => ∑' n : ℕ, (1 - γ) ^ n * (A / ((n : ℝ) + 1))) (𝓝[>] 0)
      atTop := by
    have hlog : Tendsto (fun γ : ℝ => A * -Real.log γ) (𝓝[>] 0) atTop :=
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop hA
    refine tendsto_atTop_mono' _ ?_ hlog
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
    rw [hSb γ hγ.1 hγ.2]
    have hl : 0 ≤ -Real.log γ := neg_nonneg.2 (Real.log_nonpos hγ.1.le hγ.2.le)
    exact mul_le_mul_of_nonneg_left (le_div_self hl (by linarith [hγ.2]) (by linarith [hγ.1]))
      hA.le
  have hsq := tendsto_tsum_div_tsum_of_tendsto_div (a := fun n => F (n + 1))
    (b := fun n => A / ((n : ℝ) + 1)) (K := max 1 A) (fun n => ENNReal.toReal_nonneg)
    (fun n => (hF1 _).trans (le_max_left _ _)) (fun n => by positivity)
    (fun n => (div_le_self hA.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans
      (le_max_right _ _)) hab hdiv
  have hinv : Tendsto (fun γ : ℝ => 1 / (1 - γ)) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun γ : ℝ => 1 / (1 - γ)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have := hsq.mul hinv
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  have hl : 0 < -Real.log γ := neg_pos.2 (Real.log_neg hγ.1 hγ.2)
  have h1 : 0 < 1 - γ := by linarith [hγ.2]
  rw [ghost_neg_log_toReal_eq_tsum hT hγ.1 hγ.2, hSb γ hγ.1 hγ.2, one_div γ, Real.log_inv]
  simp only [hF]
  field_simp
  rw [mul_div_mul_left _ _ hγ.1.ne']

/-! ### The case `α < 1` -/

omit [IsProbabilityMeasure μ] in
/-- The Bochner form of the ghost transform, through the law of `T` on `ℝ`. -/
theorem integral_map_toNat_eq_ghost (hT : Measurable T) (htop : μ {ω | T ω = ⊤} = 0) {h : ℝ}
    (hh : 0 ≤ h) :
    ∫ s, (1 - Real.exp (-(h * s))) ∂(μ.map fun ω => ((T ω).toNat : ℝ)) =
      (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal := by
  have hX : Measurable fun ω => ((T ω).toNat : ℝ) :=
    (measurable_of_countable (fun t : ℕ∞ => (t.toNat : ℝ))).comp hT
  have hc : Continuous fun s : ℝ => 1 - Real.exp (-(h * s)) := by fun_prop
  have hae : ∀ᵐ ω ∂μ, T ω ≠ ⊤ := by
    rw [ae_iff]
    simpa using htop
  rw [integral_map hX.aemeasurable hc.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hω
    rw [← hm, ENat.toNat_natCast, PercLib.Percolation.Bond.exp_neg_mul_natCast_eq,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  · refine Eventually.of_forall fun ω => ?_
    change (0 : ℝ) ≤ 1 - Real.exp (-(h * ((T ω).toNat : ℝ)))
    have : (0 : ℝ) ≤ ((T ω).toNat : ℝ) := Nat.cast_nonneg _
    exact sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
  · exact (hc.measurable.comp hX).aestronglyMeasurable

/-- **`α < 1`, in `h`.** If `P(T ≥ n) ~ A n^{-α}` with `0 < α < 1`, then
`M(h) ~ A Γ(1-α) h^α` as `h ↓ 0` (Abelian half of Karamata's theorem). -/
theorem tendsto_ghost_div_gamma (hT : Measurable T) {A α : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hα1 : α < 1)
    (htail : Tendsto (fun n : ℕ => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / (A * (n : ℝ) ^ (-α)))
      atTop (𝓝 1)) :
    Tendsto (fun h : ℝ =>
      (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal /
        (A * Real.Gamma (1 - α) * h ^ α)) (𝓝[>] 0) (𝓝 1) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have htop : μ {ω | T ω = ⊤} = 0 := measure_eq_top_eq_zero_of_tendsto_div_rpow hA hα htail
  have hae : ∀ᵐ ω ∂μ, T ω ≠ ⊤ := by
    rw [ae_iff]
    simpa using htop
  set X : Ω → ℝ := fun ω => ((T ω).toNat : ℝ) with hXdef
  have hX : Measurable X := (measurable_of_countable (fun t : ℕ∞ => (t.toNat : ℝ))).comp hT
  set ν := μ.map X with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 ‹_›
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [hν, Measure.map_apply hX measurableSet_Iio]
    convert measure_empty (μ := μ) using 2
    ext ω
    simp [hXdef]
  have hνtail : ∀ x : ℝ, 0 ≤ x →
      (ν (Set.Ioi x)).toReal = (μ {ω | ((⌊x⌋₊ + 1 : ℕ) : ℕ∞) ≤ T ω}).toReal := by
    intro x hx
    rw [hν, Measure.map_apply hX measurableSet_Ioi]
    congr 1
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hω
    change (x < ((T ω).toNat : ℝ)) ↔ (((⌊x⌋₊ + 1 : ℕ) : ℕ∞) ≤ T ω)
    rw [← hm, ENat.toNat_natCast, Nat.cast_le, ← Nat.floor_lt hx]
    exact Nat.lt_iff_add_one_le
  set f : ℝ → ℝ := fun x => A * Real.Gamma (1 - α) * x ^ (-α) with hf
  have hfm : Measurable f := measurable_const.mul (measurable_id.pow_const _)
  have hrv : RegularlyVarying (-α) f := by
    have := (slowlyVarying_iff_regularlyVarying_zero.1
      (slowlyVarying_const (mul_pos hA hΓ))).mul (regularlyVarying_rpow (-α))
    rwa [zero_add] at this
  have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hq : Tendsto (fun x : ℝ => ((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    have hup : Tendsto (fun x : ℝ => 1 + x⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_inv_atTop_zero.const_add (1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [le_div_iff₀ hx, one_mul]
      push_cast
      exact (Nat.lt_floor_add_one x).le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [div_le_iff₀ hx, add_mul, inv_mul_cancel₀ hx.ne', one_mul]
      push_cast
      linarith [Nat.floor_le hx.le]
  have hq' := ((Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hq)
  have h1 := (htail.comp hfl).mul hq'
  rw [Real.one_rpow, mul_one] at h1
  have hνt : Tendsto (fun x => (ν (Set.Ioi x)).toReal / (f x / Real.Gamma (1 - α))) atTop
      (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hn : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply, hf]
    rw [hνtail x hx.le, Real.div_rpow hn.le hx.le]
    have h2 : 0 < ((⌊x⌋₊ + 1 : ℕ) : ℝ) ^ (-α) := Real.rpow_pos_of_pos hn _
    have h3 : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx _
    field_simp
  have hL := laplace_tail_asymptotic_of_tail ν hν0 hα.le hα1 hfm hrv hνt
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [integral_map_toNat_eq_ghost hT htop hh.le]
  simp only [hf]
  rw [one_div, Real.inv_rpow hh.le, Real.rpow_neg hh.le, inv_inv]

/-- **`α < 1`, in `γ`.** If `P(T ≥ n) ~ A n^{-α}` with `0 < α < 1`, then
`m(γ) ~ A Γ(1-α) γ^α` as `γ ↓ 0`. -/
theorem tendsto_ghost_neg_log_div_gamma (hT : Measurable T) {A α : ℝ} (hA : 0 < A)
    (hα : 0 < α) (hα1 : α < 1)
    (htail : Tendsto (fun n : ℕ => (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / (A * (n : ℝ) ^ (-α)))
      atTop (𝓝 1)) :
    Tendsto (fun γ : ℝ =>
      (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
        ∂μ).toReal / (A * Real.Gamma (1 - α) * γ ^ α)) (𝓝[>] 0) (𝓝 1) := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  refine tendsto_comp_neg_log_one_sub (g := fun h => A * Real.Gamma (1 - α) * h ^ α)
    (M := fun h => (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal)
    (tendsto_ghost_div_gamma hT hA hα hα1 htail) ?_
  have := (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp
    tendsto_neg_log_one_sub_div
  rw [Real.one_rpow] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  have hh : 0 < -Real.log (1 - γ) :=
    neg_pos.2 (Real.log_neg (by linarith [hγ.2]) (by linarith [hγ.1]))
  have h3 : 0 < γ ^ α := Real.rpow_pos_of_pos hγ.1 _
  simp only [Function.comp_apply]
  rw [Real.div_rpow hh.le hγ.1.le]
  field_simp

/-! ### Logarithmic exponents -/

/-- `x/2 ≤ 1 - e^{-x}` for `0 ≤ x ≤ 1`. -/
theorem half_le_one_sub_exp_neg_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 := Real.exp_pos (-x)
  nlinarith [mul_le_mul_of_nonneg_left hx1 (sub_nonneg.2 h3), mul_le_mul_of_nonneg_left h2 h4.le]

/-- A lower bound `c h^θ ≤ M(h)` beats `h^b` for `b > θ` as `h ↓ 0`. -/
theorem eventually_rpow_lt_of_mul_rpow_le {M : ℝ → ℝ} {c θ b : ℝ} (hc : 0 < c) (hθb : θ < b)
    (hM : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ^ θ ≤ M h) : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ^ b < M h := by
  have ht : Tendsto (fun h : ℝ => h ^ (b - θ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (b - θ) (Or.inr (sub_pos.2 hθb).le)).tendsto
    rw [Real.zero_rpow (sub_pos.2 hθb).ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [hM, ht.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with h h1 h2
    (hh : 0 < h)
  have he : h ^ b = h ^ (b - θ) * h ^ θ := by rw [← Real.rpow_add hh, sub_add_cancel]
  have hθ := Real.rpow_pos_of_pos hh θ
  rw [he]
  nlinarith

/-- An upper bound `M(h) ≤ C h^θ` is beaten by `h^a` for `a < θ` as `h ↓ 0`. -/
theorem eventually_lt_rpow_of_le_mul_rpow {M : ℝ → ℝ} {C θ a : ℝ} (hθa : a < θ)
    (hM : ∀ᶠ h in 𝓝[>] (0 : ℝ), M h ≤ C * h ^ θ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), M h < h ^ a := by
  set K := max C 1 with hKdef
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have ht : Tendsto (fun h : ℝ => h ^ (θ - a)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (θ - a) (Or.inr (sub_pos.2 hθa).le)).tendsto
    rw [Real.zero_rpow (sub_pos.2 hθa).ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [hM, ht.eventually (gt_mem_nhds (inv_pos.2 hK)), self_mem_nhdsWithin] with h h1 h2
    (hh : 0 < h)
  have he : h ^ θ = h ^ (θ - a) * h ^ a := by rw [← Real.rpow_add hh, sub_add_cancel]
  have ha := Real.rpow_pos_of_pos hh a
  have hθ := Real.rpow_pos_of_pos hh θ
  have hk : K * h ^ (θ - a) < 1 := by
    have := mul_lt_mul_of_pos_left h2 hK
    rwa [mul_inv_cancel₀ hK.ne'] at this
  have hCK : C * h ^ θ ≤ K * h ^ θ := mul_le_mul_of_nonneg_right (le_max_left _ _) hθ.le
  have hlt : K * h ^ (θ - a) * h ^ a < 1 * h ^ a := mul_lt_mul_of_pos_right hk ha
  rw [he] at hCK h1
  linarith

/-- From `log F(n) / log n → -α`: eventually `n^{-θ} ≤ F(n)` for every `θ > α`. -/
theorem eventually_rpow_neg_le_of_tendsto_log_div {F : ℕ → ℝ} {α θ : ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hα : 0 < α) (hθ : α < θ)
    (htail : Tendsto (fun n : ℕ => Real.log (F n) / Real.log n) atTop (𝓝 (-α))) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-θ) ≤ F n := by
  filter_upwards [htail.eventually (lt_mem_nhds (show -θ < -α by linarith)),
    htail.eventually (gt_mem_nhds (show -α < 0 by linarith)), eventually_ge_atTop 2]
    with n h1 h2 hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hn'
  have hFpos : 0 < F n := by
    rcases (hF0 n).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.log_zero, zero_div] at h2
      exact lt_irrefl _ h2
  rw [lt_div_iff₀ hlog] at h1
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) _) hFpos,
    Real.log_rpow (by linarith)]
  linarith

/-- From `log F(n) / log n → -α`: eventually `F(n) ≤ n^{-θ}` for every `θ < α`. -/
theorem eventually_le_rpow_neg_of_tendsto_log_div {F : ℕ → ℝ} {α θ : ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hθ : θ < α)
    (htail : Tendsto (fun n : ℕ => Real.log (F n) / Real.log n) atTop (𝓝 (-α))) :
    ∀ᶠ n : ℕ in atTop, F n ≤ (n : ℝ) ^ (-θ) := by
  filter_upwards [htail.eventually (gt_mem_nhds (show -α < -θ by linarith)),
    eventually_ge_atTop 2] with n h1 hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos hn'
  have hp : 0 < (n : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  rcases (hF0 n).lt_or_eq with hFpos | h
  · rw [div_lt_iff₀ hlog] at h1
    rw [← Real.log_le_log_iff hFpos hp, Real.log_rpow (by linarith)]
    linarith
  · rw [← h]
    exact hp.le

/-- **Logarithmic exponents, in `h`.** If `log P(T ≥ n) / log n → -α` with `α > 0`, then
`log M(h) / log h → min(α, 1)` as `h ↓ 0`. -/
theorem tendsto_log_ghost_div_log (hT : Measurable T) {α : ℝ} (hα : 0 < α)
    (htail : Tendsto (fun n : ℕ => Real.log (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / Real.log n)
      atTop (𝓝 (-α))) :
    Tendsto (fun h : ℝ => Real.log
      (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal /
        Real.log h) (𝓝[>] 0) (𝓝 (min α 1)) := by
  have hF0 : ∀ n : ℕ, 0 ≤ (μ {ω | (n : ℕ∞) ≤ T ω}).toReal := fun n => ENNReal.toReal_nonneg
  -- lower bounds on `M`, i.e. `M(h) > h^b` for `b > min α 1`
  have hup : ∀ b, min α 1 < b → ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ^ b <
      (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal := by
    intro b hb
    by_cases hb1 : 1 < b
    · obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
        ((eventually_rpow_neg_le_of_tendsto_log_div hF0 hα (lt_add_one α) htail).and
          (eventually_ge_atTop 1))
      have hN1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast (hN₀ N₀ le_rfl).2
      have hFN : 0 < (μ {ω | (N₀ : ℕ∞) ≤ T ω}).toReal :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (hN₀ N₀ le_rfl).1
      refine eventually_rpow_lt_of_mul_rpow_le (θ := 1) (half_pos hFN) hb1 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
      rw [Real.rpow_one]
      have e1 := half_le_one_sub_exp_neg_of_nonneg hh.1.le hh.2.le
      have e2 : Real.exp (-(h * N₀)) ≤ Real.exp (-h) := Real.exp_le_exp.2 (by nlinarith [hh.1])
      have e3 := le_ghost_toReal (μ := μ) hT hh.1 N₀
      have e4 := mul_le_mul_of_nonneg_right (show h / 2 ≤ 1 - Real.exp (-(h * N₀)) by linarith)
        hFN.le
      nlinarith
    · have hαb : α < b := by
        rcases lt_or_ge α 1 with h | h
        · rwa [min_eq_left h.le] at hb
        · rw [min_eq_right h] at hb; exact absurd hb (by linarith)
      set θ := (α + b) / 2 with hθ
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        (eventually_rpow_neg_le_of_tendsto_log_div hF0 hα (show α < θ by linarith) htail)
      have hc : 0 < (1 - Real.exp (-1)) * (2 : ℝ) ^ (-θ) := by
        have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
        exact mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)
      refine eventually_rpow_lt_of_mul_rpow_le hc (show θ < b by linarith) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((N₁ : ℝ) + 1) by positivity)]
        with h hh
      have hh1 : h ≤ 1 := hh.2.le.trans (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)])
      obtain ⟨hm1, hm2, hm3⟩ := ceil_one_div_bounds hh.1 hh1
      set m := ⌈1 / h⌉₊ with hm
      have hNm : N₁ ≤ m := by
        have hN1pos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
        have h2 : h * ((N₁ : ℝ) + 1) < 1 := by
          have := hh.2
          rwa [lt_div_iff₀ hN1pos] at this
        have h1 : (N₁ : ℝ) + 1 < 1 / h := by
          rw [lt_div_iff₀ hh.1]; linarith
        exact_mod_cast (show (N₁ : ℝ) ≤ m by linarith)
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm3
      have e1 := le_ghost_toReal (μ := μ) hT hh.1 m
      have e2 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(h * m)) := by
        have : 1 ≤ h * m := by rw [div_le_iff₀ hh.1] at hm1; linarith
        linarith [Real.exp_le_exp.2 (show -(h * m) ≤ -1 by linarith)]
      have e3 : (2 : ℝ) ^ (-θ) * h ^ θ ≤ (μ {ω | (m : ℕ∞) ≤ T ω}).toReal := by
        refine le_trans ?_ (hN₁ m hNm)
        have := Real.rpow_le_rpow_of_nonpos hmpos hm2 (show -θ ≤ 0 by linarith)
        rwa [Real.div_rpow (by norm_num) hh.1.le, Real.rpow_neg hh.1.le, div_inv_eq_mul] at this
      calc (1 - Real.exp (-1)) * (2 : ℝ) ^ (-θ) * h ^ θ
          = (1 - Real.exp (-1)) * ((2 : ℝ) ^ (-θ) * h ^ θ) := by ring
        _ ≤ (1 - Real.exp (-(h * m))) * (μ {ω | (m : ℕ∞) ≤ T ω}).toReal :=
          mul_le_mul e2 e3
            (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (Real.rpow_pos_of_pos hh.1 _).le)
            (by linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)])
        _ ≤ _ := e1
  -- upper bounds on `M`, i.e. `M(h) < h^a` for `a < min α 1`
  have hlo : ∀ a, a < min α 1 → ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      (∫⁻ ω, (1 - EReal.exp (-((h : EReal) * ((T ω : ℝ≥0∞) : EReal)))) ∂μ).toReal < h ^ a := by
    intro a ha
    set θ := (max a 0 + min α 1) / 2 with hθ
    have hm0 : 0 < min α 1 := lt_min hα one_pos
    have hmax : max a 0 < min α 1 := max_lt ha hm0
    have hθ0 : 0 < θ := by linarith [le_max_right a 0]
    have hθa : a < θ := by linarith [le_max_left a 0]
    have hθα : θ < α := by linarith [min_le_left α 1]
    have hθ1 : θ < 1 := by linarith [min_le_right α 1]
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (eventually_le_rpow_neg_of_tendsto_log_div hF0 hθα htail)
    set C₀ := max 1 ((N₂ : ℝ) ^ θ) with hC₀
    have hC0 : 0 ≤ C₀ := le_trans zero_le_one (le_max_left _ _)
    have hC : ∀ n : ℕ, 1 ≤ n → (μ {ω | (n : ℕ∞) ≤ T ω}).toReal ≤ C₀ * (n : ℝ) ^ (-θ) :=
      tail_le_of_ge hθ0 fun n hn _ => (hN₂ n hn).trans_eq (one_mul _).symm
    refine eventually_lt_rpow_of_le_mul_rpow (C := C₀ * (2 ^ (1 - θ) / (1 - θ) + 1)) hθa ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
    obtain ⟨hm1, hm2, hm3⟩ := ceil_one_div_bounds hh.1 hh.2.le
    set m := ⌈1 / h⌉₊ with hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm3
    have hup := ghost_toReal_le (μ := μ) hT hh.1 m
    have hs := sum_tail_le (μ := μ) hθ0 hθ1 hC0 hC m
    have hFm := hC (m + 1) (by omega)
    have e1 : ((m + 1 : ℕ) : ℝ) ^ (-θ) ≤ h ^ θ := by
      have := Real.rpow_le_rpow_of_nonpos (one_div_pos.2 hh.1)
        (show 1 / h ≤ ((m + 1 : ℕ) : ℝ) by push_cast; linarith) (show -θ ≤ 0 by linarith)
      rwa [one_div, Real.inv_rpow hh.1.le, Real.rpow_neg hh.1.le, inv_inv] at this
    have e2 : h * (m : ℝ) ^ (1 - θ) ≤ 2 ^ (1 - θ) * h ^ θ := by
      have := Real.rpow_le_rpow hmpos.le hm2 (show 0 ≤ 1 - θ by linarith)
      have hθp := Real.rpow_pos_of_pos hh.1 θ
      have heq : h * (2 / h) ^ (1 - θ) = 2 ^ (1 - θ) * h ^ θ := by
        rw [Real.div_rpow (by norm_num) hh.1.le, Real.rpow_sub hh.1, Real.rpow_one]
        field_simp
        exact div_self hh.1.ne'
      rw [← heq]
      exact mul_le_mul_of_nonneg_left this hh.1.le
    have h1θ : 0 < 1 - θ := by linarith
    calc _ ≤ h * ∑ k ∈ range m, (μ {ω | ((k + 1 : ℕ) : ℕ∞) ≤ T ω}).toReal +
          (μ {ω | ((m + 1 : ℕ) : ℕ∞) ≤ T ω}).toReal := hup
      _ ≤ h * (C₀ * ((m : ℝ) ^ (1 - θ) / (1 - θ))) + C₀ * ((m + 1 : ℕ) : ℝ) ^ (-θ) :=
          add_le_add (mul_le_mul_of_nonneg_left hs hh.1.le) hFm
      _ = C₀ * (h * (m : ℝ) ^ (1 - θ)) / (1 - θ) + C₀ * ((m + 1 : ℕ) : ℝ) ^ (-θ) := by ring
      _ ≤ C₀ * (2 ^ (1 - θ) * h ^ θ) / (1 - θ) + C₀ * h ^ θ :=
          add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC0) h1θ.le)
            (mul_le_mul_of_nonneg_left e1 hC0)
      _ = C₀ * (2 ^ (1 - θ) / (1 - θ) + 1) * h ^ θ := by ring
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hlo a ha, hup 2 (lt_of_le_of_lt (min_le_right α 1) one_lt_two),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h h1 h2 hh
    have hl : Real.log h < 0 := Real.log_neg hh.1 hh.2
    have hM := (Real.rpow_pos_of_pos hh.1 2).trans h2
    rw [lt_div_iff_of_neg hl, ← Real.log_rpow hh.1]
    exact Real.log_lt_log hM h1
  · filter_upwards [hup b hb, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h h1 hh
    have hl : Real.log h < 0 := Real.log_neg hh.1 hh.2
    rw [div_lt_iff_of_neg hl, ← Real.log_rpow hh.1]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hh.1 _) h1

omit [IsProbabilityMeasure μ] in
/-- `log(-log(1-γ)) / log γ → 1` as `γ ↓ 0`. -/
theorem tendsto_log_neg_log_one_sub_div_log :
    Tendsto (fun γ : ℝ => Real.log (-Real.log (1 - γ)) / Real.log γ) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun γ : ℝ => Real.log (-Real.log (1 - γ) / γ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_neg_log_one_sub_div
    rwa [Real.log_one] at this
  have := (h0.div_atBot Real.tendsto_log_nhdsGT_zero).const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  have hh : 0 < -Real.log (1 - γ) :=
    neg_pos.2 (Real.log_neg (by linarith [hγ.2]) (by linarith [hγ.1]))
  have hl : Real.log γ ≠ 0 := (Real.log_neg hγ.1 hγ.2).ne
  rw [Real.log_div hh.ne' hγ.1.ne']
  field_simp
  ring

/-- **Logarithmic exponents, in `γ`.** If `log P(T ≥ n) / log n → -α` with `α > 0`, then
`log m(γ) / log γ → min(α, 1)` as `γ ↓ 0`. -/
theorem tendsto_log_ghost_neg_log_div_log (hT : Measurable T) {α : ℝ} (hα : 0 < α)
    (htail : Tendsto (fun n : ℕ => Real.log (μ {ω | (n : ℕ∞) ≤ T ω}).toReal / Real.log n)
      atTop (𝓝 (-α))) :
    Tendsto (fun γ : ℝ => Real.log
      (∫⁻ ω, (1 - EReal.exp (-(((-Real.log (1 - γ) : ℝ) : EReal) * ((T ω : ℝ≥0∞) : EReal))))
        ∂μ).toReal / Real.log γ) (𝓝[>] 0) (𝓝 (min α 1)) := by
  have h := ((tendsto_log_ghost_div_log hT hα htail).comp tendsto_neg_log_one_sub_nhdsGT).mul
    tendsto_log_neg_log_one_sub_div_log
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_neg_log_one_sub_nhdsGT (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))]
    with γ hγ
  have hl : Real.log (-Real.log (1 - γ)) ≠ 0 := (Real.log_neg hγ.1 hγ.2).ne
  simp only [Function.comp_apply]
  field_simp

end PercLib.Probability
