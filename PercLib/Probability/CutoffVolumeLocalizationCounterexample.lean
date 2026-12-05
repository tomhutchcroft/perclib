/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.Basic

/-!
# Spatial localization of rare large stars

A two-point law on finite subsets has uniformly localized expected spatial moments
while its expected squared volume escapes every linearly growing ball.

## Main results

* `exists_star_spatial_localization_not_second_moment`: the star, cutoff laws, and bounds.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace PercLib.Probability

open Classical in
private theorem exists_star_metric {V : Type*} (o : V) (height : V → ℝ)
    (h₀ : ∀ x, 0 ≤ height x) (hpos : ∀ {x}, x ≠ o → 0 < height x) :
    ∃ g : MetricSpace V, ∀ x y : V,
      @dist V g.toDist x y = if x = y then 0 else height x + height y := by
  let d (x y : V) : ℝ := if x = y then 0 else height x + height y
  let g : MetricSpace V :=
    { dist := d
      dist_self := fun x => by simp [d]
      dist_comm := fun x y => by simp [d, eq_comm, add_comm]
      dist_triangle := fun x y z => by
        by_cases hxz : x = z
        · subst z
          simp only [d, ite_true]
          split_ifs <;> linarith [h₀ x, h₀ y]
        by_cases hxy : x = y
        · subst y
          simp [d]
        by_cases hyz : y = z
        · subst z
          simp [d]
        simp only [d, hxz, hxy, hyz, ite_false]
        linarith [h₀ y]
      eq_of_dist_eq_zero := fun {x y} he => by
        by_contra hxy
        have hd : height x + height y = 0 := by simpa [d, hxy] using he
        by_cases hx : x = o
        · have hy : y ≠ o := fun h => hxy (hx.trans h.symm)
          exact (add_pos_of_nonneg_of_pos (h₀ x) (hpos hy)).ne' hd
        · exact (add_pos_of_pos_of_nonneg (hpos hx) (h₀ y)).ne' hd }
  exact ⟨g, fun _ _ => rfl⟩

private theorem star_spatial_ratio_le {p r N : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hbound : Real.exp (r ^ 2) ≤ N) :
    (N ^ (-(1 / 2) : ℝ) * r ^ p) / (1 + N ^ (-(1 / 2) : ℝ)) ≤ Real.exp (p / 2) ^ p := by
  have hN : 0 < N := (Real.exp_pos _).trans_le hbound
  have hlog : r ^ 2 ≤ Real.log N := by
    rw [← Real.log_exp (r ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hbound
  calc
    _ ≤ N ^ (-(1 / 2) : ℝ) * r ^ p := by
      apply div_le_self (by positivity)
      exact le_add_of_nonneg_right (Real.rpow_nonneg hN.le _)
    _ = Real.exp (-(1 / 2) * Real.log N + p * Real.log r) := by
      rw [Real.rpow_def_of_pos hN, Real.rpow_def_of_pos hr, ← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (p / 2 * p) := by
      apply Real.exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_left (Real.log_le_self hr.le) hp.le
      nlinarith only [hlog, hl, sq_nonneg (r - p)]
    _ = Real.exp (p / 2) ^ p := by rw [Real.exp_mul]

private theorem tendsto_star_second_moment {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n : ℕ => 1 + Real.sqrt (N n) + 2 / Real.sqrt (N n)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (Real.tendsto_sqrt_atTop.comp hN)
  change Real.sqrt (N n) ≤ _
  have := div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (Real.sqrt_nonneg (N n))
  linarith

open Classical in
/-- The Bernoulli law chooses the root alone or the root and its entire leaf group.
At all other real radii the subset is deterministically the root. All volume powers
are integrable, and the second moment fails localization with multiplicative error two. -/
theorem exists_star_spatial_localization_not_second_moment :
    let radius (n : ℕ) : ℝ := (n : ℝ) + 2
    let leaves (n : ℕ) := ⌈Real.exp (radius n ^ 2)⌉₊
    let Star := Option (Σ n : ℕ, Fin (leaves n))
    let height (x : Star) := Option.elim x 0 (fun a => radius a.1 ^ 2)
    ∃ g : MetricSpace Star, letI : MetricSpace Star := g
    ∃ (K : ℝ → Bool → Finset Star) (a : ℝ → unitInterval),
      let E (r : ℝ) (f : Finset Star → ℝ) :=
        ∫ b, f (K r b) ∂bernoulliMeasure true false (a r)
      let moment (C : Finset Star) := (C.card : ℝ)
      let ballPart (C : Finset Star) (R : ℝ) :=
        C.filter (fun x => x ∈ Metric.ball none R)
      Countable Star ∧
      (∀ x y : Star, dist x y = if x = y then 0 else height x + height y) ∧
      (∀ n : ℕ, (a (radius n) : ℝ) = (leaves n : ℝ) ^ (-(3 / 2) : ℝ) ∧
        (∀ x : Star, x ∈ K (radius n) true ↔ x = none ∨ ∃ i : Fin (leaves n),
          x = some ⟨n, i⟩)) ∧
      (∀ r : ℝ, K r false = {none}) ∧
      (∀ r : ℝ, (¬∃ n : ℕ, r = radius n) → ∀ b, K r b = {none}) ∧
      (∀ r : ℝ, ∀ p : ℝ, Integrable (fun b => moment (K r b) ^ p)
        (bernoulliMeasure true false (a r))) ∧
      (∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
        E r (fun A => ∑ x ∈ A, dist none x ^ p) / E r moment ≤ (C * r) ^ p) ∧
      (∀ n : ℕ, ∀ p : ℝ, 0 < p →
        E (radius n) (fun A => ∑ x ∈ A, dist none x ^ p) / E (radius n) moment /
          radius n ^ p =
          (leaves n : ℝ) ^ (-(1 / 2) : ℝ) * radius n ^ p /
            (1 + (leaves n : ℝ) ^ (-(1 / 2) : ℝ))) ∧
      (∀ C : ℝ, 0 < C → ∀ n : ℕ, C < radius n →
        E (radius n) (fun A => moment (ballPart A (C * radius n)) ^ 2) = 1) ∧
      (∀ n : ℕ, E (radius n) (fun A => moment A ^ 2) =
        1 + Real.sqrt (leaves n : ℝ) + 2 / Real.sqrt (leaves n : ℝ)) ∧
      Tendsto (fun n : ℕ => E (radius n) (fun A => moment A ^ 2)) atTop atTop ∧
      (∀ C : ℝ, 0 < C → ∃ n : ℕ,
        2 * E (radius n) (fun A => moment (ballPart A (C * radius n)) ^ 2) <
          E (radius n) (fun A => moment A ^ 2)) := by
  classical
  intro radius leaves Star height
  let : Countable Star := inferInstanceAs (Countable (Option (Σ n : ℕ, Fin (leaves n))))
  have hrad (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
  have hceil (n : ℕ) : Real.exp (radius n ^ 2) ≤ (leaves n : ℝ) := Nat.le_ceil _
  have hone (n : ℕ) : 1 ≤ (leaves n : ℝ) :=
    (Real.one_le_exp (sq_nonneg _)).trans (hceil n)
  have hNpos (n : ℕ) : 0 < (leaves n : ℝ) := zero_lt_one.trans_le (hone n)
  have hheight (x : Star) : 0 ≤ height x := by
    cases x with
    | none => exact le_rfl
    | some i => exact sq_nonneg (radius i.1)
  have hheight' {x : Star} (hx : x ≠ none) : 0 < height x := by
    cases x with
    | none => exact (hx rfl).elim
    | some i => exact pow_pos (hrad i.1) _
  obtain ⟨g, hd⟩ := exists_star_metric (none : Star) height hheight hheight'
  let : MetricSpace Star := g
  let m (r : ℝ) := ⌊r⌋₊ - 2
  let group (n : ℕ) : Finset Star :=
    Finset.univ.map ⟨fun i => some ⟨n, i⟩, by
      intro i j h
      exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2⟩
  let K (r : ℝ) (b : Bool) : Finset Star :=
    if b = true ∧ r = radius (m r) then insert none (group (m r)) else {none}
  let a (r : ℝ) : unitInterval := ⟨(leaves (m r) : ℝ) ^ (-(3 / 2) : ℝ),
    Real.rpow_nonneg (hNpos _).le _,
    Real.rpow_le_one_of_one_le_of_nonpos (hone _) (by norm_num)⟩
  have hd' (x y : Star) : dist x y = if x = y then 0 else height x + height y := by
    by_cases h : x = y <;> simpa only [h, ite_true, ite_false] using hd x y
  refine ⟨g, K, a, inferInstance, hd', ?_⟩
  let E (r : ℝ) (f : Finset Star → ℝ) := ∫ b, f (K r b) ∂bernoulliMeasure true false (a r)
  let moment (C : Finset Star) := (C.card : ℝ)
  let ballPart (C : Finset Star) (R : ℝ) := C.filter (fun x => dist x none < R)
  have hm (n : ℕ) : m (radius n) = n := by
    change ⌊(n : ℝ) + 2⌋₊ - 2 = n
    rw [← Nat.cast_two (R := ℝ), ← Nat.cast_add, Nat.floor_natCast, Nat.add_sub_cancel]
  have hgroup (n : ℕ) (x : Star) :
      x ∈ group n ↔ ∃ i : Fin (leaves n), x = some ⟨n, i⟩ := by
    simp only [group, Finset.mem_map, Finset.mem_univ, true_and]
    exact exists_congr fun _ => eq_comm
  have hf (r : ℝ) : K r false = {none} := by simp [K]
  have htrue (n : ℕ) : K (radius n) true = insert none (group n) := by simp [K, hm]
  have ha (n : ℕ) : (a (radius n) : ℝ) = (leaves n : ℝ) ^ (-(3 / 2) : ℝ) := by
    simp only [a, hm]
  have hoff (r : ℝ) (hr : ¬∃ n : ℕ, r = radius n) (b : Bool) :
      K r b = {none} := by
    exact ite_eq_right (fun h => hr ⟨m r, h.2⟩)
  have hE (r : ℝ) (f : Finset Star → ℝ) :
      E r f = (a r : ℝ) * f (K r true) + (1 - (a r : ℝ)) * f (K r false) := by
    simpa only [E, smul_eq_mul] using
      integral_bernoulliMeasure true false (a r) (fun b => f (K r b))
  have hcard (n : ℕ) : (group n).card = leaves n := by simp [group]
  have hn (n : ℕ) : none ∉ group n := by simp [hgroup]
  have hsize (n : ℕ) : moment (K (radius n) true) = (leaves n : ℝ) + 1 := by
    rw [htrue]
    simp only [moment, Finset.card_insert_of_notMem (hn n), hcard, Nat.cast_add, Nat.cast_one]
  have hsize₀ (r : ℝ) : moment (K r false) = 1 := by simp [moment, hf]
  have hfirst (n : ℕ) : E (radius n) moment = 1 + (leaves n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [hE, ha, hsize, hsize₀]
    have h := (Real.rpow_add (hNpos n) (-(3 / 2)) 1).symm
    rw [Real.rpow_one, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num] at h
    linarith only [h]
  have hdist (n : ℕ) {x : Star} (hx : x ∈ group n) : dist none x = radius n ^ 2 := by
    obtain ⟨i, rfl⟩ := (hgroup n x).mp hx
    simp [hd, height]
  have hspatial (n : ℕ) {p : ℝ} (hp : 0 < p) :
      E (radius n) (fun A => ∑ x ∈ A, dist none x ^ p) =
        (leaves n : ℝ) ^ (-(1 / 2) : ℝ) * (radius n ^ p) ^ 2 := by
    rw [hE (radius n) (fun A => ∑ x ∈ A, dist none x ^ p)]
    have hIns : (∑ x ∈ insert (none : Star) (group n), dist none x ^ p) =
        dist (none : Star) none ^ p + ∑ x ∈ group n, dist none x ^ p :=
      Finset.sum_insert (hn n)
    simp only [ha, htrue, hf, Finset.sum_singleton]
    rw [hIns]
    simp only [dist_self, Real.zero_rpow hp.ne', zero_add, mul_zero, add_zero]
    have hs : (∑ x ∈ group n, dist none x ^ p) = (leaves n : ℝ) * (radius n ^ p) ^ 2 := by
      calc
        _ = ∑ _x ∈ group n, (radius n ^ p) ^ 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hdist n hx, ← Real.rpow_natCast_mul (by positivity),
            mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul_natCast (by positivity)]
        _ = _ := by simp [hcard, nsmul_eq_mul]
    rw [hs, ← mul_assoc]
    have h := (Real.rpow_add (hNpos n) (-(3 / 2)) 1).symm
    rw [Real.rpow_one, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num] at h
    rw [h]
  have hsecond (n : ℕ) : E (radius n) (fun A => moment A ^ 2) =
      1 + Real.sqrt (leaves n : ℝ) + 2 / Real.sqrt (leaves n : ℝ) := by
    rw [hE (radius n) (fun A => moment A ^ 2)]
    simp only [ha, hsize, hsize₀, Real.sqrt_eq_rpow]
    let N : ℝ := leaves n
    have hN : 0 < N := hNpos n
    have h₁ : N ^ (-(3 / 2) : ℝ) * N = N ^ (-(1 / 2) : ℝ) := by
      have h := (Real.rpow_add hN (-(3 / 2)) 1).symm
      rwa [Real.rpow_one, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num] at h
    have h₂ : N ^ (-(3 / 2) : ℝ) * N ^ 2 = N ^ (1 / 2 : ℝ) := by
      have h := (Real.rpow_add hN (-(3 / 2)) (↑(2 : ℕ))).symm
      rwa [Real.rpow_natCast, show -(3 / 2 : ℝ) + ↑(2 : ℕ) = 1 / 2 by norm_num] at h
    change N ^ (-(3 / 2) : ℝ) * (N + 1) ^ 2 + (1 - N ^ (-(3 / 2) : ℝ)) * 1 ^ 2 =
      1 + N ^ (1 / 2 : ℝ) + 2 / N ^ (1 / 2 : ℝ)
    rw [show 2 / N ^ (1 / 2 : ℝ) = 2 * N ^ (-(1 / 2) : ℝ) by
      rw [div_eq_mul_inv, Real.rpow_neg hN.le]]
    nlinarith only [h₁, h₂]
  have hball (C : ℝ) (hC : 0 < C) (n : ℕ) (hCn : C < radius n) :
      E (radius n) (fun A => moment (ballPart A (C * radius n)) ^ 2) = 1 := by
    have hr := hrad n
    have hroot : dist (none : Star) none < C * radius n := by
      simpa only [dist_self] using mul_pos hC hr
    have hcut (x : Star) (hx : x ∈ group n) : ¬dist x none < C * radius n := by
      rw [dist_comm, hdist n hx, pow_two]
      exact not_lt_of_ge (mul_le_mul_of_nonneg_right hCn.le hr.le)
    have hfilter : ballPart (K (radius n) true) (C * radius n) = {none} := by
      ext x
      rw [htrue]
      simp only [ballPart, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hd⟩ => h.elim id (fun hx => (hcut x hx hd).elim),
        fun h => ⟨Or.inl h, h ▸ hroot⟩⟩
    have hfilter₀ : ballPart (K (radius n) false) (C * radius n) = {none} := by
      rw [hf]
      simp only [ballPart, Finset.filter_singleton, hroot, ite_true]
    rw [hE (radius n) (fun A => moment (ballPart A (C * radius n)) ^ 2)]
    simp only [hfilter, hfilter₀]
    simp [moment]
  have hrTop : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => E (radius n) (fun A => moment A ^ 2)) atTop atTop := by
    have ht : Tendsto (fun n : ℕ => (leaves n : ℝ)) atTop atTop :=
      tendsto_atTop_mono hceil
        (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp hrTop))
    simpa only [hsecond] using tendsto_star_second_moment ht
  refine ⟨fun n => ⟨ha n, fun x => by rw [htrue, Finset.mem_insert, hgroup]⟩, hf, hoff,
    fun r p => integrable_bernoulliMeasure true false _ _, ?_, ?_, hball, hsecond, hlim, ?_⟩
  · intro p hp
    refine ⟨Real.exp (p / 2), Real.exp_pos _, fun r hr => ?_⟩
    change E r (fun A => ∑ x ∈ A, dist none x ^ p) / E r moment ≤ _
    by_cases hi : ∃ n : ℕ, r = radius n
    · obtain ⟨n, rfl⟩ := hi
      rw [hspatial n hp, hfirst, Real.mul_rpow (Real.exp_pos _).le (by positivity)]
      have h := mul_le_mul_of_nonneg_right (star_spatial_ratio_le hp (hrad n) (hceil n))
        (Real.rpow_nonneg (by positivity : 0 ≤ radius n) p)
      simpa only [div_mul_eq_mul_div, mul_assoc, sq] using h
    · rw [hE r (fun A => ∑ x ∈ A, dist none x ^ p)]
      simp only [hoff r hi true, hoff r hi false, Finset.sum_singleton, dist_self,
        Real.zero_rpow hp.ne', mul_zero, add_zero, zero_div]
      exact Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans hr)) _
  · intro n p hp
    change E (radius n) (fun A => ∑ x ∈ A, dist none x ^ p) / E (radius n) moment /
      radius n ^ p = _
    rw [hspatial n hp, hfirst]
    have hpos := Real.rpow_pos_of_pos (by positivity : 0 < radius n) p
    field_simp
  · intro C hC
    obtain ⟨n, hCn, hlarge⟩ := ((hrTop.eventually_gt_atTop C).and
      (hlim.eventually_gt_atTop 2)).exists
    refine ⟨n, ?_⟩
    change 2 * E (radius n) (fun A => moment (ballPart A (C * radius n)) ^ 2) <
      E (radius n) (fun A => moment A ^ 2)
    rwa [hball C hC n hCn, mul_one]

end PercLib.Probability
