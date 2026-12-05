/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
New for this project. No upstream proof is copied.
-/
module

public import PercLib.Percolation.Bond.CorrelationLength
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The lattice connection distance

Positive coordinate connection probabilities give a global Lipschitz bound on the negative
logarithm of the two-point function. The bound uses the coordinate sum of absolute values.
-/

@[expose] public section

noncomputable section

open Filter PercLib.Probability
open scoped BigOperators ENNReal Topology

namespace PercLib.Percolation.Bond

variable {d : ℕ}

private theorem sum_zsmul_single (x : Fin d → ℤ) :
    (∑ i, x i • Pi.single i (1 : ℤ)) = x := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · simp

/-- A finite rational vector admits a positive integer common denominator. -/
theorem exists_clear_denominators (v : Fin d → ℚ) :
    ∃ k : ℕ, 0 < k ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = k * v i := by
  classical
  have h (s : Finset (Fin d)) : ∃ k : ℕ, 0 < k ∧ ∀ i ∈ s, ∃ z : ℤ, (z : ℚ) = k * v i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by decide, by simp⟩
    | insert i s hi ih =>
      obtain ⟨k, hk, hks⟩ := ih
      let a := v i
      have ha : (a.num : ℚ) = (a.den : ℚ) * a := by
        have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
        have hh := (div_eq_iff hd).mp a.num_div_den
        simpa only [mul_comm] using hh
      refine ⟨k * a.den, Nat.mul_pos hk a.den_pos, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine ⟨(k : ℤ) * a.num, ?_⟩
        push_cast
        rw [ha]
        ring
      · obtain ⟨z, hz⟩ := hks j hj
        refine ⟨(a.den : ℤ) * z, ?_⟩
        push_cast
        rw [hz]
        ring
  obtain ⟨k, hk, hv⟩ := h Finset.univ
  exact ⟨k, hk, fun i => hv i (Finset.mem_univ i)⟩

variable (q : Sym2 (Fin d → ℤ) → unitInterval)

local notation "D" => fun x => -Real.log (ENNReal.toReal (tau q 0 x))

variable (hinv : ∀ x y g : Fin d → ℤ, tau q (x + g) (y + g) = tau q x y)
include hinv

/-- Positivity in each coordinate direction gives positive connection probability everywhere. -/
theorem tau_zero_pos_of_coordinate_pos
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x : Fin d → ℤ) :
    0 < tau q 0 x := by
  have hadd (a b : Fin d → ℤ) (ha : 0 < tau q 0 a) (hb : 0 < tau q 0 b) :
      0 < tau q 0 (a + b) := by
    have hs := hinv 0 b a
    rw [zero_add, add_comm b a] at hs
    have h := tau_mul_tau_le q 0 a (a + b)
    rw [hs] at h
    exact (ENNReal.mul_pos ha.ne' hb.ne').trans_le h
  have hneg (a : Fin d → ℤ) (ha : 0 < tau q 0 a) : 0 < tau q 0 (-a) := by
    have hs := hinv 0 (-a) a
    rw [zero_add, neg_add_cancel, tau_comm q a 0] at hs
    rwa [← hs]
  have hzero : 0 < tau q 0 0 := by simp [tau_self]
  have hnsmul (a : Fin d → ℤ) (ha : 0 < tau q 0 a) (n : ℕ) :
      0 < tau q 0 (n • a) := by
    induction n with
    | zero => simpa using hzero
    | succ n ih => simpa only [succ_nsmul] using hadd (n • a) a ih ha
  have hzsmul (i : Fin d) (z : ℤ) : 0 < tau q 0 (z • Pi.single i 1) := by
    cases z with
    | ofNat n => simpa using hnsmul _ (hstep i) n
    | negSucc n => simpa only [negSucc_zsmul] using hneg _ (hnsmul _ (hstep i) (n + 1))
  rw [← sum_zsmul_single x]
  classical
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa using hzero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hadd _ _ (hzsmul i (x i)) ih

/-- The lattice connection distance is symmetric about the origin. -/
theorem neg_log_tau_zero_neg (x : Fin d → ℤ) : D (-x) = D x := by
  have h := hinv 0 (-x) x
  rw [zero_add, neg_add_cancel, tau_comm q x 0] at h
  exact congrArg (fun t : ℝ≥0∞ => -Real.log t.toReal) h.symm

/-- The real lattice connection distance is subadditive under coordinate positivity. -/
theorem neg_log_tau_zero_add_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x y : Fin d → ℤ) :
    D (x + y) ≤ D x + D y := by
  have hs := hinv 0 y x
  rw [zero_add, add_comm y x] at hs
  have h := neg_log_tau_le_add q 0 x (x + y)
  rw [hs] at h
  have hp z := tau_toReal_pos (tau_zero_pos_of_coordinate_pos q hinv hstep z)
  rw [ENNReal.log_pos_real' (hp (x + y)), ENNReal.log_pos_real' (hp x),
    ENNReal.log_pos_real' (hp y)] at h
  exact_mod_cast h

/-- A bound on the coordinate steps gives the corresponding bound in the lattice ℓ¹ norm. -/
theorem neg_log_tau_zero_le_sum_natAbs
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA : ∀ i : Fin d, D (Pi.single i 1) ≤ A) (x : Fin d → ℤ) :
    D x ≤ A * ∑ i, ((x i).natAbs : ℝ) := by
  have hzero : D 0 = 0 := by simp [tau_self]
  have hn (i : Fin d) (n : ℕ) :
      D (n • Pi.single i 1) ≤ A * n := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, mul_add, mul_one]
      exact (neg_log_tau_zero_add_le q hinv hstep _ _).trans (add_le_add ih (hA i))
  have hz (i : Fin d) (z : ℤ) : D (z • Pi.single i 1) ≤ A * z.natAbs := by
    cases z with
    | ofNat n => simpa using hn i n
    | negSucc n =>
      simpa only [negSucc_zsmul, Int.natAbs_negSucc, neg_log_tau_zero_neg q hinv]
        using hn i (n + 1)
  nth_rw 1 [← sum_zsmul_single x]
  classical
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [hzero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add]
    exact (neg_log_tau_zero_add_le q hinv hstep _ _).trans (add_le_add (hz i (x i)) ih)

/-- The difference of two connection distances is controlled by their lattice ℓ¹ separation. -/
theorem abs_neg_log_tau_zero_sub_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA : ∀ i : Fin d, D (Pi.single i 1) ≤ A) (x y : Fin d → ℤ) :
    |D x - D y| ≤ A * ∑ i, (((x - y) i).natAbs : ℝ) := by
  have hxy := neg_log_tau_zero_add_le q hinv hstep (x - y) y
  have hyx := neg_log_tau_zero_add_le q hinv hstep (y - x) x
  rw [sub_add_cancel] at hxy hyx
  rw [← neg_sub x y, neg_log_tau_zero_neg q hinv] at hyx
  have hb := neg_log_tau_zero_le_sum_natAbs q hinv hstep hA (x - y)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit hinv in
/-- The asymptotic connection distance in an integer direction. -/
def latticeConnectionRate (x : Fin d → ℤ) : ℝ :=
  ⨅ n : ℕ+, D ((n : ℕ) • x) / (n : ℕ)

/-- The connection distance along a lattice ray converges after division by the step count. -/
theorem tendsto_latticeConnectionRate
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x : Fin d → ℤ) :
    Tendsto (fun n : ℕ => D (n • x) / n) atTop (𝓝 (latticeConnectionRate q x)) :=
  tendsto_neg_log_tau_div q x hinv (fun n => tau_zero_pos_of_coordinate_pos q hinv hstep (n • x))

omit hinv in
/-- The limiting distance is bounded above by the one-step distance. -/
theorem latticeConnectionRate_le (x : Fin d → ℤ) : latticeConnectionRate q x ≤ D x := by
  have hb : BddBelow (Set.range fun n : ℕ+ => D ((n : ℕ) • x) / (n : ℕ)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (neg_log_tau_nonneg q _ _) (Nat.cast_nonneg _)⟩
  simpa [latticeConnectionRate] using ciInf_le hb (1 : ℕ+)

/-- The lattice rate inherits the Lipschitz constant of the connection distance. -/
theorem abs_latticeConnectionRate_sub_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA : ∀ i : Fin d, D (Pi.single i 1) ≤ A) (x y : Fin d → ℤ) :
    |latticeConnectionRate q x - latticeConnectionRate q y| ≤
      A * ∑ i, (((x - y) i).natAbs : ℝ) := by
  have hlim := ((tendsto_latticeConnectionRate q hinv hstep x).sub
    (tendsto_latticeConnectionRate q hinv hstep y)).abs
  refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hb := abs_neg_log_tau_zero_sub_le q hinv hstep hA (n • x) (n • y)
  rw [← smul_sub] at hb
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.cast_mul, ← Finset.mul_sum] at hb
  convert hb using 1
  ring

/-- The lattice rate is subadditive. -/
theorem latticeConnectionRate_add_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x y : Fin d → ℤ) :
    latticeConnectionRate q (x + y) ≤ latticeConnectionRate q x + latticeConnectionRate q y := by
  refine le_of_tendsto_of_tendsto (tendsto_latticeConnectionRate q hinv hstep (x + y))
    ((tendsto_latticeConnectionRate q hinv hstep x).add
      (tendsto_latticeConnectionRate q hinv hstep y)) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← add_div, smul_add]
  exact div_le_div_of_nonneg_right (neg_log_tau_zero_add_le q hinv hstep _ _) (Nat.cast_nonneg n)

/-- The lattice rate is symmetric. -/
theorem latticeConnectionRate_neg (x : Fin d → ℤ) :
    latticeConnectionRate q (-x) = latticeConnectionRate q x := by
  unfold latticeConnectionRate
  simp only [smul_neg, neg_log_tau_zero_neg q hinv]

/-- The lattice rate scales linearly on nonnegative integer multiples. -/
theorem latticeConnectionRate_nsmul
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x : Fin d → ℤ) (k : ℕ) :
    latticeConnectionRate q (k • x) = k * latticeConnectionRate q x := by
  by_cases hk : k = 0
  · simp [hk, latticeConnectionRate, tau_self]
  have htop : Tendsto (fun n : ℕ => n * k) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)
  have hc : Tendsto (fun _ : ℕ => (k : ℝ)) atTop (𝓝 (k : ℝ)) := tendsto_const_nhds
  have hseq := hc.mul ((tendsto_latticeConnectionRate q hinv hstep x).comp htop)
  refine tendsto_nhds_unique (tendsto_latticeConnectionRate q hinv hstep (k • x)) ?_
  convert hseq using 1
  ext n
  dsimp
  rw [smul_smul, Nat.cast_mul]
  by_cases hn : n = 0
  · simp [hn]
  · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp

/-- The lattice rate is homogeneous with the absolute value of an integer scalar. -/
theorem latticeConnectionRate_zsmul
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x : Fin d → ℤ) (k : ℤ) :
    latticeConnectionRate q (k • x) = k.natAbs * latticeConnectionRate q x := by
  cases k with
  | ofNat n => exact latticeConnectionRate_nsmul q hinv hstep x n
  | negSucc n =>
    rw [negSucc_zsmul, latticeConnectionRate_neg q hinv]
    exact latticeConnectionRate_nsmul q hinv hstep x (n + 1)

omit hinv in
/-- The lattice rate is nonnegative, including in degenerate models. -/
theorem latticeConnectionRate_nonneg (x : Fin d → ℤ) : 0 ≤ latticeConnectionRate q x := by
  exact le_ciInf fun n => div_nonneg (neg_log_tau_nonneg q _ _) (Nat.cast_nonneg _)

/-- Clearing denominators gives the same rate for any two representations of a ray point. -/
theorem latticeConnectionRate_div_eq
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    (x y : Fin d → ℤ) {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : l • x = k • y) :
    latticeConnectionRate q x / k = latticeConnectionRate q y / l := by
  have hr := congrArg (latticeConnectionRate q) h
  rw [latticeConnectionRate_nsmul q hinv hstep, latticeConnectionRate_nsmul q hinv hstep] at hr
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hl)]
  simpa only [mul_comm] using hr

omit hinv in
/-- The rate on rational vectors, obtained from a positive common denominator. -/
def rationalConnectionRate (v : Fin d → ℚ) : ℝ :=
  let h := exists_clear_denominators v
  latticeConnectionRate q (fun i => (h.choose_spec.2 i).choose) / h.choose

/-- The rational rate may be computed with any positive common denominator. -/
theorem rationalConnectionRate_eq
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    (v : Fin d → ℚ) (x : Fin d → ℤ) {k : ℕ} (hk : 0 < k)
    (hx : ∀ i, (x i : ℚ) = k * v i) :
    rationalConnectionRate q v = latticeConnectionRate q x / k := by
  unfold rationalConnectionRate
  dsimp only
  let h := exists_clear_denominators v
  apply latticeConnectionRate_div_eq q hinv hstep _ _ h.choose_spec.1.ne' hk.ne'
  ext i
  apply Int.cast_injective (α := ℚ)
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [(h.choose_spec.2 i).choose_spec, hx]
  ring

end PercLib.Percolation.Bond

end
