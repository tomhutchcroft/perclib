/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.OfFn
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import PercLib.Analysis.DiscreteConvolution

/-! # Non-backtracking direction words

## Main results

* `nonbacktracking_word_counts` gives the two recurrence boundaries and total counts.
* `nonbacktracking_lattice_counts` specializes to signed coordinate steps and sums
  the absolute generating series.
-/

@[expose] public section

open scoped BigOperators

namespace PercLib.Analysis

private theorem sum_fin_cons {D : Type*} [Fintype D] {n : ℕ}
    (f : (Fin (n + 1) → D) → ℝ) :
    ∑ w, f w = ∑ a : D, ∑ v : Fin n → D, f (Fin.cons a v) := by
  rw [← (Fin.consEquiv fun _ => D).sum_comp f, Fintype.sum_prod_type]
  rfl

open Classical in
/-- Prepending a direction to a valid word excludes one choice when the word is
nonempty. In the recurrence, deleting a forbidden initial reversal leaves exactly
this set of choices. For an empty remainder all directions are allowed. -/
theorem nonbacktracking_word_counts {D G : Type*} [Fintype D] [AddCommGroup G]
    (rev : D → D) (hrev : Function.Involutive rev) (s : D → G)
    (hs : ∀ a, s (rev a) = -s a) :
    let valid := fun {n : ℕ} (w : Fin n → D) =>
      (List.ofFn w).IsChain (fun a b => b ≠ rev a)
    let b := fun (n : ℕ) (x : G) =>
      ∑ w : Fin n → D, @ite ℝ (valid w ∧ (∑ i, s (w i)) = x) (Classical.propDecidable _) 1 0
    (∀ x, b 0 x = @ite ℝ (x = 0) (Classical.propDecidable _) 1 0) ∧
    (∀ x, b 1 x = ∑ a : D, if s a = x then 1 else 0) ∧
    (∀ n x, b (n + 2) x +
        (if n = 0 then (Fintype.card D : ℝ) else (Fintype.card D : ℝ) - 1) * b n x =
      ∑ a : D, b (n + 1) (x - s a)) ∧
    (∀ n x, 0 ≤ b n x) ∧ (∀ n, Summable (b n)) ∧
    ∀ n, (∑' x, b (n + 1) x) = (Fintype.card D : ℝ) * ((Fintype.card D : ℝ) - 1) ^ n := by
  classical
  intro valid b
  let e {n : ℕ} (w : Fin n → D) := ∑ i, s (w i)
  let I (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable p) 1 0
  let C (n : ℕ) := ∑ w : Fin n → D, I (valid w)
  have hb (n : ℕ) (x : G) : b n x = ∑ w : Fin n → D, I (valid w ∧ e w = x) := rfl
  have hcons (a : D) {n : ℕ} (w : Fin n → D) : e (Fin.cons a w) = s a + e w := by
    simp [e, Fin.sum_univ_succ]
  have hvalid0 (w : Fin 0 → D) : valid w := by simp [valid]
  have hvalid1 (w : Fin 1 → D) : valid w := by simp [valid, List.ofFn_succ]
  have hvalidCons {n : ℕ} (a c : D) (v : Fin n → D) :
      valid (Fin.cons a (Fin.cons c v)) ↔ c ≠ rev a ∧ valid (Fin.cons c v) := by
    simp only [valid, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.isChain_cons_cons,
      ne_eq]
  have hfirst {n : ℕ} (a : D) (w : Fin (n + 1) → D) :
      valid (Fin.cons a w) ↔ w 0 ≠ rev a ∧ valid w := by
    rw [show w = Fin.cons (w 0) (Fin.tail w) from (Fin.cons_self_tail w).symm]
    rw [hvalidCons]
    simp
  have hchoices {n : ℕ} (w : Fin n → D) :
      (∑ a : D, I (valid (Fin.cons a w))) =
        (if n = 0 then (Fintype.card D : ℝ) else (Fintype.card D : ℝ) - 1) * I (valid w) := by
    cases n with
    | zero =>
      have hh (a : D) : valid (Fin.cons a w) := hvalid1 _
      simp [I, hh, hvalid0]
    | succ n =>
      by_cases hw : valid w
      · simp_rw [hfirst, hw, and_true]
        have hiff (a : D) : w 0 ≠ rev a ↔ a ≠ rev (w 0) := by
          constructor
          · rintro h rfl
            exact h (hrev _).symm
          · intro h he
            apply h
            rw [he, hrev]
        simp_rw [hiff]
        have hh (a : D) : I (a ≠ rev (w 0)) = 1 - I (a = rev (w 0)) := by
          by_cases ha : a = rev (w 0) <;> simp [I, ha]
        simp_rw [hh]
        simp [I, Finset.sum_sub_distrib]
      · have hh (a : D) : ¬ valid (Fin.cons a w) := fun h => hw ((hfirst a w).mp h).2
        simp [I, hh, hw]
  have hweight (n : ℕ) (w : Fin n → D) (x : G) :
      (∑ a : D, I (valid (Fin.cons a w) ∧ e w = x)) =
        (if n = 0 then (Fintype.card D : ℝ) else (Fintype.card D : ℝ) - 1) *
          I (valid w ∧ e w = x) := by
    by_cases hx : e w = x
    · simpa only [hx, and_true] using hchoices w
    · simp [I, hx]
  have hrec (n : ℕ) (x : G) :
      b (n + 2) x + (if n = 0 then (Fintype.card D : ℝ) else (Fintype.card D : ℝ) - 1) * b n x =
        ∑ a : D, b (n + 1) (x - s a) := by
    let good (a c : D) (v : Fin n → D) :=
      I (valid (Fin.cons a (Fin.cons c v)) ∧ e (Fin.cons a (Fin.cons c v)) = x)
    let bad (a c : D) (v : Fin n → D) :=
      I (c = rev a ∧ valid (Fin.cons c v) ∧ e v = x)
    have hpart (a c : D) (v : Fin n → D) :
        good a c v + bad a c v =
          I (valid (Fin.cons c v) ∧ e (Fin.cons c v) = x - s a) := by
      have he : s a + e (Fin.cons c v) = x ↔ e (Fin.cons c v) = x - s a := by
        rw [eq_sub_iff_add_eq, add_comm (e _)]
      by_cases h : c = rev a
      · subst c
        have hcancel : e (Fin.cons (rev a) v) = x - s a ↔ e v = x := by
          rw [hcons, hs, sub_eq_add_neg, add_comm (-s a)]
          exact add_right_cancel_iff
        simp [good, bad, I, hvalidCons, hcancel]
      · simp [good, bad, I, hvalidCons, h, hcons a, he, add_comm]
    have hgood : b (n + 2) x = ∑ a : D, ∑ c : D, ∑ v : Fin n → D, good a c v := by
      rw [hb, sum_fin_cons]
      exact Finset.sum_congr rfl fun a _ => sum_fin_cons _
    have hbad : (∑ a : D, ∑ c : D, ∑ v : Fin n → D, bad a c v) =
        (if n = 0 then (Fintype.card D : ℝ) else (Fintype.card D : ℝ) - 1) * b n x := by
      rw [Finset.sum_comm]
      conv_lhs => enter [2, c]; rw [Finset.sum_comm]
      have hcond (a c : D) : c = rev a ↔ a = rev c :=
        ⟨fun h => by rw [h, hrev], fun h => by rw [h, hrev]⟩
      have hl (c : D) (v : Fin n → D) :
          (∑ a : D, bad a c v) = I (valid (Fin.cons c v) ∧ e v = x) := by
        have hform (a : D) : bad a c v = I (a = rev c ∧ valid (Fin.cons c v) ∧ e v = x) := by
          unfold bad
          rw [show (c = rev a) = (a = rev c) from propext (hcond a c)]
        simp_rw [hform]
        by_cases h : valid (Fin.cons c v) ∧ e v = x <;> simp [I, h]
      simp_rw [hl]
      rw [Finset.sum_comm]
      simp_rw [hweight]
      rw [← Finset.mul_sum, ← hb]
    rw [hgood, ← hbad]
    simp_rw [← Finset.sum_add_distrib, hpart, hb, sum_fin_cons]
  have htotal (n : ℕ) : (∑' x, b n x) = C n := by
    have hsum (w : Fin n → D) : Summable fun x : G => I (valid w ∧ e w = x) := by
      refine summable_of_ne_finset_zero (s := {e w}) fun x hx => ?_
      have hh : x ≠ e w := by simpa using hx
      simp [I, Ne.symm hh]
    simp_rw [hb]
    rw [Summable.tsum_finsetSum (fun w _ => hsum w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [tsum_eq_single (e w)]
    · simp [I]
    · intro x hx
      simp [I, Ne.symm hx]
  have hCs (n : ℕ) :
      C (n + 1) = (if n = 0 then (Fintype.card D : ℝ) else (Fintype.card D : ℝ) - 1) * C n := by
    change (∑ w, I (valid w)) = _
    rw [sum_fin_cons, Finset.sum_comm]
    simp_rw [hchoices]
    rw [← Finset.mul_sum]
  refine ⟨?_, ?_, hrec, ?_, ?_, ?_⟩
  · intro x
    rw [hb]
    simp [I, e, hvalid0, eq_comm]
  · intro x
    rw [hb, sum_fin_cons]
    simp [I, hvalid1, e, Fin.sum_univ_succ]
  · intro n x
    rw [hb]
    exact Finset.sum_nonneg fun _ _ => by dsimp [I]; split_ifs <;> norm_num
  · intro n
    refine summable_of_ne_finset_zero (s := Finset.univ.image (fun w : Fin n → D => e w)) ?_
    intro x hx
    rw [hb]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hne : e w ≠ x := fun h => hx (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, h⟩)
    simp [I, hne]
  · intro n
    rw [htotal]
    induction n with
    | zero => rw [hCs]; simp [C, I, hvalid0]
    | succ n ih => rw [hCs, ite_eq_right (Nat.succ_ne_zero n), ih, pow_succ]; ring

/-- The product series of nonnegative counts with geometric row sums. -/
private theorem absolute_count_series {X : Type*} (b : ℕ → X → ℝ) (q : ℝ)
    (hq₀ : 0 < q - 1) (hnonneg : ∀ n x, 0 ≤ b n x) (hsum : ∀ n, Summable (b n))
    (hzero : (∑' x, b 0 x) = 1)
    (htotal : ∀ n, (∑' x, b (n + 1) x) = q * (q - 1) ^ n)
    (z : ℂ) (hz : ‖z‖ < 1 / (q - 1)) :
    (Summable fun w : ℕ × X => ‖z ^ w.1 * (b w.1 w.2 : ℂ)‖) ∧
      (∑' w : ℕ × X, ‖z‖ ^ w.1 * b w.1 w.2) =
        (1 + ‖z‖) / (1 - (q - 1) * ‖z‖) := by
  let r := ‖z‖
  let f (n : ℕ) := ∑' x, r ^ n * b n x
  have hg₀ : 0 ≤ (q - 1) * r := mul_nonneg hq₀.le (norm_nonneg _)
  have hg₁ : (q - 1) * r < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hq₀).mp hz
  have hf0 : f 0 = 1 := by simpa only [f, pow_zero, one_mul] using hzero
  have hfS (n : ℕ) : f (n + 1) = (q * r) * ((q - 1) * r) ^ n := by
    dsimp only [f]
    rw [tsum_mul_left, htotal, mul_pow, pow_succ]
    ring
  have hf : Summable f := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa only [hfS] using (summable_geometric_of_lt_one hg₀ hg₁).mul_left (q * r)
  have hrow (n : ℕ) : Summable (fun x : X => r ^ n * b n x) :=
    (hsum n).mul_left (r ^ n)
  have hprod : Summable fun w : ℕ × (X) => r ^ w.1 * b w.1 w.2 :=
    (summable_prod_of_nonneg fun w => mul_nonneg (pow_nonneg (norm_nonneg z) _) (hnonneg _ _)).mpr
      ⟨hrow, hf⟩
  refine ⟨hprod.congr fun w => ?_, ?_⟩
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg _ _)]
  · rw [hprod.tsum_prod' hrow]
    change ∑' n, f n = _
    rw [← hf.sum_add_tsum_nat_add 1, Finset.sum_range_one, hf0, tsum_congr hfS,
      tsum_mul_left, tsum_geometric_of_lt_one hg₀ hg₁]
    change 1 + q * r * (1 - (q - 1) * r)⁻¹ = (1 + r) / (1 - (q - 1) * r)
    let den := 1 - (q - 1) * r
    have hden : den ≠ 0 := sub_ne_zero.mpr hg₁.ne'
    change 1 + (q * r) / den = (1 + r) / den
    calc
      _ = den / den + (q * r) / den := by rw [div_self hden]
      _ = _ := by rw [← add_div]; congr 1; dsimp [den]; ring

open Classical in
/-- Counts of signed unit direction words on the integer lattice, and the
absolutely convergent generating series. The real counts are cast to complex
numbers for the absolute-summability assertion. -/
theorem nonbacktracking_lattice_counts {d : ℕ} (hd : 1 ≤ d) :
    let D := Fin d × Bool
    let rev := fun a : D => (a.1, !a.2)
    let s := fun a : D => (Pi.single a.1 (if a.2 then (1 : ℤ) else -1) : Fin d → ℤ)
    let P := fun x => if ∃ a : D, s a = x then (1 : ℝ) else 0
    let δ := fun x : Fin d → ℤ => @ite ℝ (x = 0) (Classical.propDecidable _) 1 0
    let b := fun (n : ℕ) (x : Fin d → ℤ) => ∑ w : Fin n → D,
      @ite ℝ ((List.ofFn w).IsChain (fun a c => c ≠ rev a) ∧ (∑ i, s (w i)) = x)
        (Classical.propDecidable _) 1 0
    let q : ℝ := 2 * d
    b 0 = δ ∧ b 1 = P ∧
      (∀ x, b 2 x + q * δ x = ∑' y, P y * P (x - y)) ∧
      (∀ n x, b (n + 3) x + (q - 1) * b (n + 1) x = ∑' y, P y * b (n + 2) (x - y)) ∧
      (∀ n, (∑' x, b (n + 1) x) = q * (q - 1) ^ n) ∧
      ∀ z : ℂ, ‖z‖ < 1 / (q - 1) →
        (Summable fun w : ℕ × (Fin d → ℤ) => ‖z ^ w.1 * (b w.1 w.2 : ℂ)‖) ∧
        (∑' w : ℕ × (Fin d → ℤ), ‖z‖ ^ w.1 * b w.1 w.2) =
          (1 + ‖z‖) / (1 - (q - 1) * ‖z‖) := by
  classical
  intro D rev s P δ b q
  have hrev : Function.Involutive rev := by rintro ⟨i, a⟩; cases a <;> rfl
  have hs (a : D) : s (rev a) = -s a := by
    rcases a with ⟨i, a⟩
    cases a <;> simp [s, rev, Pi.single_neg]
  have hs_inj : Function.Injective s := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h
    by_cases hij : i = j
    · subst j
      have hi := congrFun h i
      cases a <;> cases c <;> simp_all [s]
    · have hi := congrFun h i
      cases a <;> cases c <;> simp_all [s]
  obtain ⟨h0, h1, hr, hnonneg, hsum, htotal⟩ := nonbacktracking_word_counts rev hrev s hs
  change (∀ x, b 0 x = δ x) at h0
  change (∀ x, b 1 x = ∑ a : D,
    @ite ℝ (s a = x) (Classical.propDecidable _) 1 0) at h1
  change (∀ n x, b (n + 2) x +
    (if n = 0 then (Fintype.card D : ℝ) else (Fintype.card D : ℝ) - 1) * b n x =
      ∑ a : D, b (n + 1) (x - s a)) at hr
  change (∀ n x, 0 ≤ b n x) at hnonneg
  change (∀ n, Summable (b n)) at hsum
  change (∀ n, (∑' x, b (n + 1) x) = (Fintype.card D : ℝ) * ((Fintype.card D : ℝ) - 1) ^ n)
    at htotal
  have hq : (Fintype.card D : ℝ) = q := by
    simp [D, q, Fintype.card_prod, mul_comm]
  rw [hq] at hr htotal
  have hP (x : Fin d → ℤ) : P x = ∑ a : D,
      @ite ℝ (s a = x) (Classical.propDecidable _) 1 0 := by
    by_cases hx : ∃ a : D, s a = x
    · obtain ⟨a, rfl⟩ := hx
      simp [P, hs_inj.eq_iff]
    · unfold P
      rw [ite_eq_right hx]
      symm
      exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun he => hx ⟨a, he⟩)
  have hb1 : b 1 = P := funext fun x => (h1 x).trans (hP x).symm
  have hconv (n : ℕ) (x : Fin d → ℤ) :
      (∑' y, P y * b n (x - y)) = ∑ a : D, b n (x - s a) := by
    simp_rw [hP, Finset.sum_mul]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [tsum_eq_single (s a)]
      · simp
      · intro y hy
        simp [Ne.symm hy]
    · intro a _
      refine summable_of_ne_finset_zero (s := {s a}) fun y hy => ?_
      have hn : y ≠ s a := by simpa using hy
      simp [Ne.symm hn]
  refine ⟨funext h0, hb1, ?_, ?_, htotal, ?_⟩
  · intro x
    have h := hr 0 x
    rw [h0, ← hconv, hb1] at h
    simpa using h
  · intro n x
    have h := hr (n + 1) x
    rw [← hconv] at h
    simpa using h
  · have hzero : (∑' x, b 0 x) = 1 := by
      simp only [h0]
      rw [tsum_eq_single 0 (fun x hx => show δ x = 0 from ite_eq_right hx)]
      exact ite_eq_left rfl
    have hq₀ : 0 < q - 1 := by
      have hh : (1 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp [q]; linarith
    exact absolute_count_series b q hq₀ hnonneg hsum hzero htotal

end PercLib.Analysis
