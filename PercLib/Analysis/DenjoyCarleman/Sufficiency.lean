/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/Moments/DenjoyCarleman.lean
at 642cfe616ff9cac7357068d0bb3f4043ef4a7be6.
-/
module

public import PercLib.Analysis.DenjoyCarleman.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities

/-!
# Denjoy–Carleman sufficiency

## Main declarations

* `ProbabilityTheory.satisfiesCarlemanSeries_iff_not_summable_ratio` converts the
  reciprocal-root test to the ratio series for positive log-convex weights.
* `ProbabilityTheory.isQuasianalyticCarleman_of_satisfiesCarlemanSeries` proves
  sufficiency by Bang's grid argument.
-/

public section

open Filter Set Topology

namespace ProbabilityTheory

section CarlemanInequality

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Carleman's inequality** with the sharp constant $e$: for any nonnegative sequence $x$,
$\sum_{n=0}^{N-1} (\prod_{k=0}^{n} x_k)^{1/(n+1)} \le e \sum_{k=0}^{N-1} x_k$. -/
theorem sum_geom_mean_le_exp_mul_sum {x : ℕ → ℝ} (hx : ∀ k : ℕ, 0 ≤ x k) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), x k) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
      Real.exp 1 * ∑ k ∈ Finset.range N, x k := by
  let B : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ k
  have hB : ∀ k, 0 < B k := fun k ↦ pow_pos (by positivity) k
  let c : ℕ → ℝ := fun k ↦ B (k + 1) / B k
  have hc : ∀ k, 0 < c k := fun k ↦ div_pos (hB (k + 1)) (hB k)
  have hprod_c : ∀ n, ∏ k ∈ Finset.range (n + 1), c k = ((n : ℝ) + 2) ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [c, B]; norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, show ((n : ℝ) + 2) ^ (n + 1) = B (n + 1) by simp [B]; ring]
      dsimp only [c]; rw [mul_div_cancel₀ _ (hB (n + 1)).ne']
      simp only [B, Nat.cast_add, Nat.cast_one]; ring
  have hterm : ∀ n, (∏ k ∈ Finset.range (n + 1), x k) ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
      (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∑ k ∈ Finset.range (n + 1), c k * x k := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range (n + 1))
      (fun _ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (fun k ↦ c k * x k)
      (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, hn1.ne'])
      (fun k _ ↦ mul_nonneg (hc k).le (hx k))
    rw [← finset_prod_rpow_eq _ _ _ (fun k _ ↦ mul_nonneg (hc k).le (hx k)),
      Finset.prod_mul_distrib, Real.mul_rpow (Finset.prod_nonneg fun k _ ↦ (hc k).le)
        (Finset.prod_nonneg fun k _ ↦ hx k), hprod_c n, ← Real.rpow_natCast,
      ← Real.rpow_mul hn2.le, show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 by
        push_cast; field_simp, Real.rpow_one, ← Finset.mul_sum] at ham
    exact ((le_div_iff₀' hn2).mpr ham).trans_eq (by field_simp)
  have hswap : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (c k * x k) =
      ∑ k ∈ Finset.range N,
        (c k * ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) * x k := by
    trans ∑ p ∈ (Finset.range N).sigma (fun n ↦ Finset.range (n + 1)),
        (1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))) * (c p.2 * x p.2)
    · exact (Finset.sum_sigma (Finset.range N) (fun n ↦ Finset.range (n + 1))
        (fun p ↦ (1 / (((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2))) * (c p.2 * x p.2))).symm
    trans ∑ p ∈ (Finset.range N).sigma (fun k ↦ Finset.Ico k N),
        (1 / (((p.2 : ℝ) + 1) * ((p.2 : ℝ) + 2))) * (c p.1 * x p.1)
    · refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩)
        (fun ⟨n, k⟩ hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
        (fun ⟨k, n⟩ hp ↦ by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
          exact ⟨⟨n, k⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
            ⟨Finset.mem_range.mpr hp.2.2, Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2.1)⟩), rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htele : ∀ k < N, ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ≤
      1 / ((k : ℝ) + 1) := fun k hk ↦ by
    simp_rw [show ∀ n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
      -(1 / (((n + 1 : ℕ) : ℝ) + 1) - 1 / ((n : ℝ) + 1)) by intro n; push_cast; field_simp; ring]
    rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub (f := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) hk.le]
    linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
  have hck : ∀ k : ℕ, c k * (1 / ((k : ℝ) + 1)) ≤ Real.exp 1 := fun k ↦ by
    rw [show c k * (1 / ((k : ℝ) + 1)) = (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) by
      dsimp only [c, B]
      rw [show (1 : ℝ) + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) by field_simp; ring,
        div_pow, Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        pow_succ ((k : ℝ) + 1) k]; field_simp]
    calc (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1)
        ≤ (Real.exp (1 / ((k : ℝ) + 1))) ^ (k + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / ((k : ℝ) + 1))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  calc ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), x k) ^ ((1 : ℝ) / ((n : ℝ) + 1))
      ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (c k * x k) :=
        Finset.sum_le_sum fun n _ ↦ by rw [← Finset.mul_sum]; exact hterm n
    _ = ∑ k ∈ Finset.range N,
          (c k * ∑ n ∈ Finset.Ico k N, (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))) * x k := hswap
    _ ≤ ∑ k ∈ Finset.range N, Real.exp 1 * x k := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (htele k (Finset.mem_range.mp hk))
          (hc k).le).trans (hck k)) (hx k)
    _ = Real.exp 1 * ∑ k ∈ Finset.range N, x k := by rw [Finset.mul_sum]

/-- For a strictly positive log-convex sequence $M$, the Carleman root series
$\sum M_{n+1}^{-1/(n+1)}$ diverges iff the ratio series $\sum M_n / M_{n+1}$ diverges. -/
theorem satisfiesCarlemanSeries_iff_not_summable_ratio {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M n) :
    SatisfiesCarlemanSeries M ↔ ¬ Summable (fun n : ℕ ↦ M n / M (n + 1)) := by
  rw [satisfiesCarlemanSeries_iff_not_summable (fun n ↦ hpos (n + 1)), not_iff_not]
  let a : ℕ → ℝ := fun n ↦ M n / M (n + 1)
  have ha : ∀ n, 0 < a n := fun n ↦ div_pos (hpos n) (hpos (n + 1))
  have hprod : ∀ n, ∏ k ∈ Finset.range (n + 1), a k = M 0 / M (n + 1) := by
    intro n; induction n with
    | zero => simp [a]
    | succ n ih => rw [Finset.prod_range_succ, ih]; dsimp only [a]; field_simp [(hpos _).ne']
  have hroot : ∀ n, (∏ k ∈ Finset.range (n + 1), a k) ^ ((1 : ℝ) / ((n : ℝ) + 1)) =
      (M 0) ^ ((1 : ℝ) / ((n : ℝ) + 1)) * (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
    rw [hprod n, Real.div_rpow (hpos 0).le (hpos (n + 1)).le, div_eq_mul_inv,
      ← Real.rpow_neg (hpos (n + 1)).le, neg_div]
  refine ⟨fun hsum_r ↦ Summable.of_nonneg_of_le (fun n ↦ (ha n).le) (fun n ↦ ?_)
      (hsum_r.mul_left (max (M 0) 1)),
    fun hsum_a ↦ ?_⟩
  · have hpow : a n ^ (n + 1) ≤ ∏ k ∈ Finset.range (n + 1), a k := by
      rw [show a n ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), a n by simp]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ (ha n).le)
        fun k hk ↦ hlog.antitone_ratio hpos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hle := Real.rpow_le_rpow (z := (1 : ℝ) / ((n : ℝ) + 1))
      (pow_nonneg (ha n).le (n + 1)) hpow (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha n).le,
      show ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 by push_cast; field_simp,
      Real.rpow_one, hroot n] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow (hpos 0).le (le_max_left _ _) (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
          (div_le_one_of_le₀ (by linarith) (by positivity))).trans_eq (Real.rpow_one _)))
      (Real.rpow_nonneg (hpos (n + 1)).le _))
  · have hsum_gm : Summable (fun n : ℕ ↦
        (∏ k ∈ Finset.range (n + 1), a k) ^ ((1 : ℝ) / ((n : ℝ) + 1))) :=
      summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg
        (Finset.prod_nonneg fun k _ ↦ (ha k).le) _) (c := Real.exp 1 * ∑' k, a k) fun N ↦
        (sum_geom_mean_le_exp_mul_sum (fun k ↦ (ha k).le) N).trans (mul_le_mul_of_nonneg_left
          (hsum_a.sum_le_tsum (Finset.range N) (fun k _ ↦ (ha k).le)) (Real.exp_pos 1).le)
    have hmin : 0 < min (M 0) 1 := lt_min (hpos 0) one_pos
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hpos (n + 1)).le _) (fun n ↦ ?_)
      (hsum_gm.mul_left (min (M 0) 1)⁻¹)
    rw [hroot n, inv_mul_eq_div, le_div_iff₀' hmin]
    exact mul_le_mul_of_nonneg_right (((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hmin (min_le_right _ _)
        (div_le_one_of_le₀ (by linarith) (by positivity)))).trans
      (Real.rpow_le_rpow hmin.le (min_le_left _ _) (by positivity)))
      (Real.rpow_nonneg (hpos (n + 1)).le _)

end CarlemanInequality

/-! ### Section 3: Denjoy–Carleman Sufficiency (Bang's 2D-Grid Proof) -/

section DenjoyCarlemanSufficiency

private lemma eq_zero_of_iteratedDeriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) : ∀ m : ℕ, iteratedDeriv m f = 0 → f = 0 := by
  intro m; induction m with
  | zero => intro h; simpa [iteratedDeriv_zero] using h
  | succ m ih =>
    intro hm; apply ih; ext x
    rw [is_const_of_deriv_eq_zero
      (hf.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)))
      (fun y ↦ by rw [← iteratedDeriv_succ]; exact congr_fun hm y) x 0, h0 m, Pi.zero_apply]

private lemma bang_vanish_on_nonneg {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hpos : ∀ n : ℕ, 0 < M n) (hdiv : ¬ Summable (fun n : ℕ ↦ M n / M (n + 1)))
    {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h0 : ∀ k : ℕ, iteratedDeriv k g 0 = 0)
    (hbound : ∀ k : ℕ, ∀ x : ℝ, |iteratedDeriv k g x| ≤ M k) : ∀ T : ℝ, 0 < T → g T = 0 := by
  intro T hT
  let r : ℕ → ℝ := fun k ↦ M k / M (k + 1)
  have hr : ∀ k, 0 < r k := fun k ↦ div_pos (hpos k) (hpos (k + 1))
  let E : ℕ → ℝ → ℝ := fun k x ↦ sSup ((fun t ↦ |iteratedDeriv k g t| / M k) '' Set.Icc 0 x)
  have hbdd : ∀ k x, BddAbove ((fun t ↦ |iteratedDeriv k g t| / M k) '' Set.Icc 0 x) :=
    fun k _ ↦ ⟨1, by rintro _ ⟨t, _, rfl⟩; exact (div_le_one (hpos k)).mpr (hbound k t)⟩
  have hE1 : ∀ k x, 0 ≤ x → E k x ≤ 1 := fun k x hx ↦
    csSup_le ⟨|iteratedDeriv k g 0| / M k, 0, ⟨le_rfl, hx⟩, rfl⟩
      (by rintro _ ⟨t, _, rfl⟩; exact (div_le_one (hpos k)).mpr (hbound k t))
  have hE0 : ∀ k x, 0 ≤ x → 0 ≤ E k x := fun k x hx ↦
    (div_nonneg (abs_nonneg _) (hpos k).le).trans (le_csSup (hbdd k x) ⟨0, ⟨le_rfl, hx⟩, rfl⟩)
  have hE_step : ∀ k a b, 0 ≤ a → a ≤ b → E k b ≤ E k a + ((b - a) / r k) * E (k + 1) b := by
    intro k a b ha hab; have hb := ha.trans hab
    refine csSup_le ⟨|iteratedDeriv k g 0| / M k, 0, ⟨le_rfl, hb⟩, rfl⟩ ?_
    rintro _ ⟨t, ⟨ht0, htb⟩, rfl⟩
    by_cases hta : t ≤ a
    · exact (le_csSup (hbdd k a) ⟨t, ⟨ht0, hta⟩, rfl⟩).trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hab) (hr k).le) (hE0 (k + 1) b hb)))
    · push Not at hta
      have hdk := hg.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))
      obtain ⟨c, ⟨hac, hct⟩, hc⟩ := exists_deriv_eq_slope (iteratedDeriv k g) hta
        hdk.continuous.continuousOn hdk.differentiableOn
      have hsl : iteratedDeriv k g t - iteratedDeriv k g a =
          (t - a) * iteratedDeriv (k + 1) g c := by
        rw [iteratedDeriv_succ, hc, mul_div_cancel₀ _ (sub_pos.mpr hta).ne']
      have habs : |iteratedDeriv k g t| ≤
          |iteratedDeriv k g a| + (b - a) * |iteratedDeriv (k + 1) g c| := by
        have h1 : |iteratedDeriv k g t| ≤
            |iteratedDeriv k g a| + |iteratedDeriv k g t - iteratedDeriv k g a| := by
          simpa using abs_add_le (iteratedDeriv k g a) (iteratedDeriv k g t - iteratedDeriv k g a)
        rw [hsl, abs_mul, abs_of_pos (sub_pos.mpr hta)] at h1; exact h1.trans (by gcongr)
      calc |iteratedDeriv k g t| / M k
          ≤ (|iteratedDeriv k g a| + (b - a) * |iteratedDeriv (k + 1) g c|) / M k :=
            div_le_div_of_nonneg_right habs (hpos k).le
        _ = |iteratedDeriv k g a| / M k +
              ((b - a) / r k) * (|iteratedDeriv (k + 1) g c| / M (k + 1)) := by
            dsimp only [r]; field_simp [(hpos k).ne', (hpos (k + 1)).ne']
        _ ≤ E k a + ((b - a) / r k) * E (k + 1) b := by
            gcongr
            · exact le_csSup (hbdd k a) ⟨a, ⟨ha, le_rfl⟩, rfl⟩
            · exact div_nonneg (sub_nonneg.mpr hab) (hr k).le
            · exact le_csSup (hbdd (k + 1) b) ⟨c, ⟨ha.trans hac.le, hct.le.trans htb⟩, rfl⟩
  have hpow : ∀ m : ℕ, |g T| / M 0 ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hdiv_s : ¬ Summable (fun j : ℕ ↦ (1 / 4 : ℝ) * r (j + m)) := fun hsum ↦ hdiv
      ((summable_nat_add_iff m).mp (by simpa using hsum.mul_left (4 : ℝ)))
    obtain ⟨N, hSN⟩ : ∃ N : ℕ, T ≤ ∑ j ∈ Finset.range N, (1 / 4 : ℝ) * r (j + m) := by
      by_contra hlt; push Not at hlt
      exact hdiv_s (summable_of_sum_range_le
        (fun j ↦ mul_nonneg (by norm_num) (hr (j + m)).le) fun N ↦ (hlt N).le)
    let S : ℝ := ∑ j ∈ Finset.range N, (1 / 4 : ℝ) * r (j + m)
    have hS : 0 < S := hT.trans_le hSN
    let h : ℕ → ℝ := fun j ↦ (T / S) * ((1 / 4 : ℝ) * r (j + m))
    have hh0 : ∀ j, 0 ≤ h j := fun j ↦
      mul_nonneg (div_nonneg hT.le hS.le) (mul_nonneg (by norm_num) (hr (j + m)).le)
    let x : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.Ico j N, h i
    have hx0 : ∀ j, 0 ≤ x j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hh0 i
    have hgrid : ∀ d j, j ≤ N → N - j = d → ∀ s k, k + s = j + m → E k (x j) ≤ (1 / 2 : ℝ) ^ s := by
      intro d; induction d with
      | zero => intro j hj hd s k _; rw [show j = N by omega]; simp [x, E, h0 k]
      | succ d ih_d =>
        intro j hj hd s; have hjlt : j < N := by omega
        induction s with
        | zero => intro k _; simpa using hE1 k (x j) (hx0 j)
        | succ s ih_s =>
          intro k hks
          have hxs : x j - x (j + 1) = h j := by
            dsimp only [x]; rw [Finset.sum_eq_sum_Ico_succ_bot hjlt]; ring
          have hst := hE_step k (x (j + 1)) (x j) (hx0 (j + 1)) (by linarith [hxs, hh0 j])
          rw [hxs] at hst
          have hrat : h j / r k ≤ 1 / 4 := (div_le_iff₀ (hr k)).mpr
            ((mul_le_of_le_one_left (mul_nonneg (by norm_num) (hr (j + m)).le)
              ((div_le_one hS).mpr hSN)).trans
              (mul_le_mul_of_nonneg_left (hlog.antitone_ratio hpos (by omega)) (by norm_num)))
          calc E k (x j) ≤ E k (x (j + 1)) + (h j / r k) * E (k + 1) (x j) := hst
            _ ≤ (1 / 2 : ℝ) ^ (s + 2) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ s := by
                gcongr
                · exact ih_d (j + 1) (by omega) (by omega) (s + 2) k (by omega)
                · exact hE0 (k + 1) (x j) (hx0 j)
                · exact ih_s (k + 1) (by omega)
            _ = (1 / 2 : ℝ) ^ (s + 1) := by ring
    have hE0T := hgrid N 0 (Nat.zero_le N) (Nat.sub_zero N) m 0 rfl
    rw [show x 0 = T by
      dsimp only [x]; rw [Nat.Ico_zero_eq_range]; simp_rw [h]; rw [← Finset.mul_sum]
      exact div_mul_cancel₀ T hS.ne'] at hE0T
    exact (le_csSup (hbdd 0 T) ⟨T, ⟨hT.le, le_rfl⟩, rfl⟩).trans hE0T
  have hle0 : |g T| / M 0 ≤ 0 := ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (Eventually.of_forall hpow)
  exact abs_eq_zero.mp (le_antisymm ((div_nonpos_iff.mp hle0).elim
    (fun h ↦ absurd (hpos 0) (not_lt.mpr h.2)) fun h ↦ h.1) (abs_nonneg _))

/-- **Denjoy–Carleman theorem (sufficiency)**: if $M$ is log-convex and satisfies
`SatisfiesCarlemanSeries M`, then $\mathcal{C}\{M_n\}$ is quasi-analytic. -/
theorem isQuasianalyticCarleman_of_satisfiesCarlemanSeries {M : ℕ → ℝ} (hlog : IsLogConvexSeq M)
    (hcarl : SatisfiesCarlemanSeries M) : IsQuasianalyticCarleman (CarlemanClass M) := by
  by_cases hzero : ∃ n : ℕ, M (n + 1) = 0
  · obtain ⟨n, hn⟩ := hzero; intro f ⟨hdiff, _, _, _, _, hb⟩ h0
    refine eq_zero_of_iteratedDeriv_eq_zero hdiff h0 (n + 1) ?_
    ext x; have h := hb (n + 1) x; rw [hn, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · push Not at hzero
    have hpos : ∀ n, 0 < M n :=
      hlog.pos_of_forall_succ_pos fun n ↦ lt_of_le_of_ne (hlog.1 (n + 1)) (hzero n).symm
    have hdiv := (satisfiesCarlemanSeries_iff_not_summable_ratio hlog hpos).mp hcarl
    intro f ⟨hdiff, β, B, hβ, hB, hb⟩ h0
    let g : ℝ → ℝ := fun x ↦ β⁻¹ * f (B⁻¹ * x)
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_const.mul (hdiff.comp (contDiff_const.mul contDiff_id))
    have hg_it : ∀ k x, iteratedDeriv k g x = β⁻¹ * (B⁻¹) ^ k * iteratedDeriv k f (B⁻¹ * x) :=
      fun k x ↦ by
        dsimp only [g]
        rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_comp_const_mul (hdiff.of_le (WithTop.coe_le_coe.mpr le_top))]
        ring
    have hg0 : ∀ k, iteratedDeriv k g 0 = 0 := fun k ↦ by rw [hg_it, mul_zero, h0 k, mul_zero]
    have hg_b : ∀ k x, |iteratedDeriv k g x| ≤ M k := fun k x ↦ by
      rw [hg_it, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hβ),
        abs_of_pos (pow_pos (inv_pos.mpr hB) k)]
      exact (mul_le_mul_of_nonneg_left (hb k (B⁻¹ * x)) (by positivity)).trans_eq
        (by rw [inv_pow]; field_simp [hβ.ne', (pow_pos hB k).ne'])
    have hpos_v := bang_vanish_on_nonneg hlog hpos hdiv hg_cd hg0 hg_b
    have hneg_v : ∀ x, 0 < x → g (-x) = 0 := by
      have hit : ∀ k x, iteratedDeriv k (fun t ↦ g (-t)) x = (-1) ^ k * iteratedDeriv k g (-x) :=
        fun k x ↦ by simpa only [smul_eq_mul] using iteratedDeriv_comp_neg k g x
      exact bang_vanish_on_nonneg hlog hpos hdiv (hg_cd.comp contDiff_neg)
        (fun k ↦ by rw [hit, neg_zero, hg0 k, mul_zero])
        (fun k x ↦ by
          rw [hit, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hg_b k (-x))
    ext x
    have hx : g (B * x) = 0 := by
      rcases lt_trichotomy (B * x) 0 with h | h | h
      · simpa using hneg_v (-(B * x)) (neg_pos.mpr h)
      · rw [h]; simpa [iteratedDeriv_zero] using hg0 0
      · exact hpos_v (B * x) h
    dsimp only [g] at hx; rw [inv_mul_cancel_left₀ hB.ne'] at hx
    exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hβ.ne')

end DenjoyCarlemanSufficiency

/-- Under the Denjoy–Carleman hypotheses, a smooth function with a zero jet at any point
vanishes identically. -/
theorem eq_zero_of_mem_carlemanClass_of_iteratedDeriv_eq_zero {M : ℕ → ℝ}
    (hlog : IsLogConvexSeq M) (hcarl : SatisfiesCarlemanSeries M)
    {f : ℝ → ℝ} (hf : f ∈ CarlemanClass M) {x : ℝ}
    (hx : ∀ n : ℕ, iteratedDeriv n f x = 0) : f = 0 :=
  isQuasianalyticCarleman_carlemanClass_iff_forall_point.mp
    (isQuasianalyticCarleman_of_satisfiesCarlemanSeries hlog hcarl) f hf x hx

end ProbabilityTheory
