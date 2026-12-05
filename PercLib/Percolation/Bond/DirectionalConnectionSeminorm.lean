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

open PercLib.Probability
open scoped BigOperators ENNReal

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

end PercLib.Percolation.Bond

end
