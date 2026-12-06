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
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The lattice connection distance

Positive coordinate connection probabilities give a global Lipschitz bound on the negative
logarithm of the two-point function. Integer homogeneity of the limiting rate gives the rational
extension, and density gives a unique continuous real seminorm. A finite grid of lattice directions
makes the approximation uniform.

## Main results

* `abs_neg_log_tau_zero_sub_le` bounds the variation in the lattice ℓ¹ norm.
* `existsUnique_directionalConnectionSeminorm` gives the seminorm and both probability bounds.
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
theorem exists_clear_denominators {ι : Type*} [Fintype ι] (v : ι → ℚ) :
    ∃ k : ℕ, 0 < k ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = k * v i := by
  classical
  have h (s : Finset ι) : ∃ k : ℕ, 0 < k ∧ ∀ i ∈ s, ∃ z : ℤ, (z : ℚ) = k * v i := by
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
theorem neg_log_tau_zero_neg (x : Fin d → ℤ) : (-Real.log (tau q 0 (-x)).toReal) =
  (-Real.log (tau q 0 x).toReal) := by
  have h := hinv 0 (-x) x
  rw [zero_add, neg_add_cancel, tau_comm q x 0] at h
  exact congrArg (fun t : ℝ≥0∞ => -Real.log t.toReal) h.symm

/-- The real lattice connection distance is subadditive under coordinate positivity. -/
theorem neg_log_tau_zero_add_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x y : Fin d → ℤ) :
    (-Real.log (tau q 0 (x + y)).toReal) ≤ (-Real.log (tau q 0 x).toReal) +
      (-Real.log (tau q 0 y).toReal) := by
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
    {A : ℝ} (hA : ∀ i : Fin d, (-Real.log (tau q 0 (Pi.single i 1)).toReal) ≤ A) (x : Fin d → ℤ) :
    (-Real.log (tau q 0 x).toReal) ≤ A * ∑ i, ((x i).natAbs : ℝ) := by
  have hzero : (-Real.log (tau q 0 0).toReal) = 0 := by simp [tau_self]
  have hn (i : Fin d) (n : ℕ) :
      (-Real.log (tau q 0 (n • Pi.single i 1)).toReal) ≤ A * n := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, mul_add, mul_one]
      exact (neg_log_tau_zero_add_le q hinv hstep _ _).trans (add_le_add ih (hA i))
  have hz (i : Fin d) (z : ℤ) : (-Real.log (tau q 0 (z • Pi.single i 1)).toReal) ≤ A *
    z.natAbs := by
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
    {A : ℝ} (hA : ∀ i : Fin d, (-Real.log (tau q 0 (Pi.single i 1)).toReal) ≤ A)
    (x y : Fin d → ℤ) :
    |(-Real.log (tau q 0 x).toReal) - (-Real.log (tau q 0 y).toReal)| ≤ A *
      ∑ i, (((x - y) i).natAbs : ℝ) := by
  have hxy := neg_log_tau_zero_add_le q hinv hstep (x - y) y
  have hyx := neg_log_tau_zero_add_le q hinv hstep (y - x) x
  rw [sub_add_cancel] at hxy hyx
  rw [← neg_sub x y, neg_log_tau_zero_neg q hinv] at hyx
  have hb := neg_log_tau_zero_le_sum_natAbs q hinv hstep hA (x - y)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The connection distance along a lattice ray converges after division by the step count. -/
theorem tendsto_latticeConnectionRate
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x : Fin d → ℤ) :
    Tendsto (fun n : ℕ => -Real.log (tau q 0 (n • x)).toReal / n) atTop
      (𝓝 (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ))) :=
  tendsto_neg_log_tau_div q x hinv (fun n => tau_zero_pos_of_coordinate_pos q hinv hstep (n • x))

omit hinv in
/-- The limiting distance is bounded above by the one-step distance. -/
theorem latticeConnectionRate_le (x : Fin d → ℤ) :
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) ≤
      -Real.log (tau q 0 x).toReal := by
  have hb : BddBelow (Set.range fun n : ℕ+ =>
      (-Real.log (tau q 0 ((n : ℕ) • x)).toReal) / (n : ℕ)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (neg_log_tau_nonneg q _ _) (Nat.cast_nonneg _)⟩
  simpa using ciInf_le hb (1 : ℕ+)

/-- The lattice rate inherits the Lipschitz constant of the connection distance. -/
theorem abs_latticeConnectionRate_sub_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA : ∀ i : Fin d, (-Real.log (tau q 0 (Pi.single i 1)).toReal) ≤ A)
    (x y : Fin d → ℤ) :
    |(⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) -
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • y)).toReal / (n : ℕ))| ≤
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
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • (x + y))).toReal / (n : ℕ)) ≤
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) +
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • y)).toReal / (n : ℕ)) := by
  refine le_of_tendsto_of_tendsto (tendsto_latticeConnectionRate q hinv hstep (x + y))
    ((tendsto_latticeConnectionRate q hinv hstep x).add
      (tendsto_latticeConnectionRate q hinv hstep y)) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← add_div, smul_add]
  exact div_le_div_of_nonneg_right (neg_log_tau_zero_add_le q hinv hstep _ _) (Nat.cast_nonneg n)

/-- The lattice rate is symmetric. -/
theorem latticeConnectionRate_neg (x : Fin d → ℤ) :
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • (-x))).toReal / (n : ℕ)) =
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) := by
  simp only [smul_neg, neg_log_tau_zero_neg q hinv]

/-- The lattice rate scales linearly on nonnegative integer multiples. -/
theorem latticeConnectionRate_nsmul
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x : Fin d → ℤ) (k : ℕ) :
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • (k • x))).toReal / (n : ℕ)) = k *
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) := by
  by_cases hk : k = 0
  · simp [hk, tau_self]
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
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • (k • x))).toReal / (n : ℕ)) = k.natAbs *
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) := by
  cases k with
  | ofNat n => exact latticeConnectionRate_nsmul q hinv hstep x n
  | negSucc n =>
    rw [negSucc_zsmul, latticeConnectionRate_neg q hinv]
    exact latticeConnectionRate_nsmul q hinv hstep x (n + 1)

omit hinv in
/-- The lattice rate is nonnegative, including in degenerate models. -/
theorem latticeConnectionRate_nonneg (x : Fin d → ℤ) : 0 ≤
  (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) := by
  exact le_ciInf fun n => div_nonneg (neg_log_tau_nonneg q _ _) (Nat.cast_nonneg _)

/-- Clearing denominators gives the same rate for any two representations of a ray point. -/
theorem latticeConnectionRate_div_eq
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    (x y : Fin d → ℤ) {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : l • x = k • y) :
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) / k =
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • y)).toReal / (n : ℕ)) / l := by
  have hr : (l : ℝ) * (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) = (k : ℝ) *
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • y)).toReal / (n : ℕ)) := calc
    _ = (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • (l • x))).toReal / (n : ℕ)) :=
      (latticeConnectionRate_nsmul q hinv hstep x l).symm
    _ = (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • (k • y))).toReal / (n : ℕ)) :=
      congrArg (fun z => ⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • z)).toReal / (n : ℕ)) h
    _ = _ := latticeConnectionRate_nsmul q hinv hstep y k
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hl)]
  simpa only [mul_comm] using hr

section RationalExtension

variable (rate : (Fin d → ℚ) → ℝ)
variable (hrate : ∀ v : Fin d → ℚ,
  let h := exists_clear_denominators v
  let z : Fin d → ℤ := fun i => (h.choose_spec.2 i).choose
  rate v = (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • z)).toReal / (n : ℕ)) / h.choose)
include hrate

/-- The rational rate may be computed with any positive common denominator. -/
private theorem rationalConnectionRate_eq
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    (v : Fin d → ℚ) (x : Fin d → ℤ) {k : ℕ} (hk : 0 < k)
    (hx : ∀ i, (x i : ℚ) = k * v i) :
    rate v =
      (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) / k := by
  rw [hrate]
  let h := exists_clear_denominators v
  apply latticeConnectionRate_div_eq q hinv hstep _ _ h.choose_spec.1.ne' hk.ne'
  ext i
  apply Int.cast_injective (α := ℚ)
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [(h.choose_spec.2 i).choose_spec, hx]
  ring

omit hinv hrate in
private theorem exists_clear_denominators_pair (v w : Fin d → ℚ) :
    ∃ (k : ℕ) (x y : Fin d → ℤ), 0 < k ∧
      (∀ i, (x i : ℚ) = k * v i) ∧ (∀ i, (y i : ℚ) = k * w i) := by
  let u : Bool × Fin d → ℚ := fun p => if p.1 then v p.2 else w p.2
  obtain ⟨k, hk, hu⟩ := exists_clear_denominators u
  choose z hz using hu
  let x : Fin d → ℤ := fun i => z (true, i)
  let y : Fin d → ℤ := fun i => z (false, i)
  have hx (i : Fin d) : (x i : ℚ) = k * v i := by simpa [u, x] using hz (true, i)
  have hy (i : Fin d) : (y i : ℚ) = k * w i := by simpa [u, y] using hz (false, i)
  exact ⟨k, x, y, hk, hx, hy⟩

/-- The rational connection rate is Lipschitz in the coordinate ℓ¹ norm. -/
private theorem abs_rationalConnectionRate_sub_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA : ∀ i : Fin d, (-Real.log (tau q 0 (Pi.single i 1)).toReal) ≤ A)
    (v w : Fin d → ℚ) :
    |rate v - rate w| ≤
      A * ∑ i, |(v i : ℝ) - (w i : ℝ)| := by
  obtain ⟨k, x, y, hk, hx, hy⟩ := exists_clear_denominators_pair v w
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [rationalConnectionRate_eq q hinv rate hrate hstep v x hk hx,
    rationalConnectionRate_eq q hinv rate hrate hstep w y hk hy, ← sub_div, abs_div,
    abs_of_pos hk', div_le_iff₀ hk']
  have hc (i : Fin d) : (((x - y) i).natAbs : ℝ) =
      (k : ℝ) * |(v i : ℝ) - (w i : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
    have hx' : (x i : ℝ) = (k : ℝ) * (v i : ℝ) := by exact_mod_cast hx i
    have hy' : (y i : ℝ) = (k : ℝ) * (w i : ℝ) := by exact_mod_cast hy i
    rw [hx', hy', ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have h := abs_latticeConnectionRate_sub_le q hinv hstep hA x y
  simp_rw [hc, ← Finset.mul_sum] at h
  convert h using 1
  ring

/-- The connection rate is subadditive on rational vectors. -/
private theorem rationalConnectionRate_add_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (v w : Fin d → ℚ) :
    rate (v + w) ≤ rate v + rate w :=
      by
  obtain ⟨k, x, y, hk, hx, hy⟩ := exists_clear_denominators_pair v w
  have hxy (i : Fin d) : ((x + y) i : ℚ) = k * (v + w) i := by
    simp only [Pi.add_apply, Int.cast_add, hx, hy, mul_add]
  rw [rationalConnectionRate_eq q hinv rate hrate hstep _ _ hk hxy,
    rationalConnectionRate_eq q hinv rate hrate hstep _ _ hk hx,
    rationalConnectionRate_eq q hinv rate hrate hstep _ _ hk hy, ← add_div]
  exact div_le_div_of_nonneg_right (latticeConnectionRate_add_le q hinv hstep x y)
    (Nat.cast_nonneg k)

/-- The rational connection rate scales by the absolute value of a rational scalar. -/
private theorem rationalConnectionRate_smul
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (a : ℚ) (v : Fin d → ℚ) :
    rate (a • v) = |(a : ℝ)| * rate v := by
  obtain ⟨k, hk, hv⟩ := exists_clear_denominators v
  choose x hx using hv
  have ha : (a.num : ℚ) = (a.den : ℚ) * a := by
    have hd : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    simpa only [mul_comm] using (div_eq_iff hd).mp a.num_div_den
  have hax (i : Fin d) : ((a.num • x) i : ℚ) = (a.den * k : ℕ) * (a • v) i := by
    simp only [Pi.smul_apply, Int.cast_mul, Nat.cast_mul, smul_eq_mul, hx, ha]
    ring
  rw [rationalConnectionRate_eq q hinv rate hrate hstep _ _ (Nat.mul_pos a.den_pos hk) hax,
    rationalConnectionRate_eq q hinv rate hrate hstep _ _ hk hx]
  have hrate : (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • (a.num • x))).toReal / (n : ℕ)) =
    (a.num.natAbs : ℝ) * (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) :=
    latticeConnectionRate_zsmul q hinv hstep x a.num
  rw [hrate, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
  have ha' : (a.num : ℝ) = (a.den : ℝ) * (a : ℝ) := by exact_mod_cast ha
  rw [ha', abs_mul, abs_of_nonneg (Nat.cast_nonneg a.den)]
  have hd' : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

/-- The rational rates determine a unique continuous function on real vectors. -/
private theorem existsUnique_continuous_extending_rationalConnectionRate
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i : Fin d, (-Real.log (tau q 0 (Pi.single i 1)).toReal) ≤ A) :
    ∃! f : (Fin d → ℝ) → ℝ, Continuous f ∧
      ∀ v : Fin d → ℚ, f (fun i => (v i : ℝ)) = rate v := by
  classical
  let coeVec : (Fin d → ℚ) → (Fin d → ℝ) := fun v i => v i
  have hinj : Function.Injective coeVec := fun v w h => by
    ext i
    exact Rat.cast_injective (congrFun h i)
  let g : (Fin d → ℝ) → ℝ := fun x =>
    if h : x ∈ Set.range coeVec then rate h.choose else 0
  have hg (v : Fin d → ℚ) : g (coeVec v) = rate v := by
    have hv : coeVec v ∈ Set.range coeVec := ⟨v, rfl⟩
    rw [show g (coeVec v) = _ from dite_eq_left hv, hinj hv.choose_spec]
  let K : NNReal := ⟨A * d, mul_nonneg hA0 (Nat.cast_nonneg _)⟩
  have hK : LipschitzOnWith K g (Set.range coeVec) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [hg, hg, Real.dist_eq]
    refine (abs_rationalConnectionRate_sub_le q hinv rate hrate hstep hA v w).trans ?_
    have hsum : ∑ i, |(v i : ℝ) - (w i : ℝ)| ≤ d * dist (coeVec v) (coeVec w) := by
      calc
        _ ≤ ∑ _ : Fin d, dist (coeVec v) (coeVec w) :=
          Finset.sum_le_sum fun i _ => by
            simpa only [coeVec, Real.dist_eq] using dist_le_pi_dist (coeVec v) (coeVec w) i
        _ = _ := by simp [nsmul_eq_mul]
    change _ ≤ (A * d) * _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum hA0
  obtain ⟨f, hf, hfg⟩ := hK.extend_real
  have hfq (v : Fin d → ℚ) : f (coeVec v) = rate v :=
    (hfg ⟨v, rfl⟩).symm.trans (hg v)
  refine ⟨f, ⟨hf.continuous, hfq⟩, fun f' ⟨hf'c, hf'q⟩ => ?_⟩
  have hd : DenseRange coeVec := DenseRange.piMap fun _ => Rat.denseRange_cast
  exact hd.equalizer hf'c hf.continuous (funext fun v => (hf'q v).trans (hfq v).symm)

/-- The lattice directional rate extends to a unique continuous real seminorm. -/
private theorem existsUnique_continuous_seminorm_extending_rationalConnectionRate
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i : Fin d, -Real.log (tau q 0 (Pi.single i 1)).toReal ≤ A) :
    ∃! m : Seminorm ℝ (Fin d → ℝ), Continuous m ∧
      ∀ v : Fin d → ℚ, m (fun i => (v i : ℝ)) = rate v := by
  let coeVec : (Fin d → ℚ) → (Fin d → ℝ) := fun v i => v i
  have hd : DenseRange coeVec := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨f, ⟨hf, hfq⟩, huniq⟩ :=
    existsUnique_continuous_extending_rationalConnectionRate q hinv rate hrate
      hstep hA0 hA
  have hadd (x y : Fin d → ℝ) : f (x + y) ≤ f x + f y := by
    have hclosed : IsClosed {p : (Fin d → ℝ) × (Fin d → ℝ) |
        f (p.1 + p.2) ≤ f p.1 + f p.2} :=
      isClosed_le (hf.comp (continuous_fst.add continuous_snd))
        ((hf.comp continuous_fst).add (hf.comp continuous_snd))
    refine (hd.prodMap hd).induction_on
      (p := fun p => f (p.1 + p.2) ≤ f p.1 + f p.2) (x, y) hclosed (fun p => ?_)
    rcases p with ⟨v, w⟩
    change f (coeVec v + coeVec w) ≤ f (coeVec v) + f (coeVec w)
    have hco : coeVec v + coeVec w = coeVec (v + w) := by
      ext i
      exact (Rat.cast_add _ _).symm
    rw [hco, hfq, hfq, hfq]
    exact rationalConnectionRate_add_le q hinv rate hrate hstep v w
  have hsmul (a : ℝ) (x : Fin d → ℝ) : f (a • x) = ‖a‖ * f x := by
    have hclosed : IsClosed {p : ℝ × (Fin d → ℝ) | f (p.1 • p.2) = ‖p.1‖ * f p.2} :=
      isClosed_eq (hf.comp (continuous_fst.smul continuous_snd))
        (continuous_fst.norm.mul (hf.comp continuous_snd))
    refine (Rat.denseRange_cast.prodMap hd).induction_on
      (p := fun p => f (p.1 • p.2) = ‖p.1‖ * f p.2) (a, x) hclosed (fun p => ?_)
    rcases p with ⟨b, v⟩
    change f ((b : ℝ) • coeVec v) = ‖(b : ℝ)‖ * f (coeVec v)
    have hco : (b : ℝ) • coeVec v = coeVec (b • v) := by
      ext i
      exact (Rat.cast_mul _ _).symm
    rw [hco, hfq, hfq, Real.norm_eq_abs]
    exact rationalConnectionRate_smul q hinv rate hrate hstep b v
  refine ⟨Seminorm.of f hadd hsmul, ⟨hf, hfq⟩, fun m hm => ?_⟩
  ext x
  exact congrFun (huniq m hm) x

/-- Every continuous extension of the rational rate inherits its coordinate ℓ¹ bound. -/
private theorem abs_continuous_extension_sub_le
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA : ∀ i : Fin d, -Real.log (tau q 0 (Pi.single i 1)).toReal ≤ A)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hfq : ∀ v : Fin d → ℚ, f (fun i => (v i : ℝ)) = rate v)
    (x y : Fin d → ℝ) :
    |f x - f y| ≤ A * ∑ i, |x i - y i| := by
  let coeVec : (Fin d → ℚ) → (Fin d → ℝ) := fun v i => v i
  have hd : DenseRange coeVec := DenseRange.piMap fun _ => Rat.denseRange_cast
  have hs : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      A * ∑ i, |p.1 i - p.2 i|) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_snd)).abs)
  refine (hd.prodMap hd).induction_on
    (p := fun p => |f p.1 - f p.2| ≤ A * ∑ i, |p.1 i - p.2 i|) (x, y)
    (isClosed_le (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs) hs) ?_
  rintro ⟨v, w⟩
  change |f (coeVec v) - f (coeVec w)| ≤ A * ∑ i, |(v i : ℝ) - (w i : ℝ)|
  rw [hfq, hfq]
  exact abs_rationalConnectionRate_sub_le q hinv rate hrate hstep hA v w

/-- On lattice vectors, an extension of the rational rate agrees with the directional infimum. -/
private theorem rationalConnectionRate_intCast
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) (x : Fin d → ℤ) :
    rate (fun i => (x i : ℚ)) =
      ⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ) := by
  simpa only [Nat.cast_one, one_mul, div_one] using
    rationalConnectionRate_eq q hinv rate hrate hstep (fun i => (x i : ℚ)) x Nat.one_pos
      (fun i => by simp)

omit hinv hrate in
/-- A finite coordinate grid approximates lattice points by large multiples of its vectors. -/
private theorem lattice_grid_approximation
    (B : ℕ) (hB : 0 < B) (x : Fin d → ℤ)
    (r : ℝ) (hr : 0 < r) (hx : ∀ i, |(x i : ℝ)| ≤ r) :
    ∃ v ∈ Finset.Icc (fun _ : Fin d => -(B : ℤ)) (fun _ => (B : ℤ)),
      ∑ i, (((x - ⌊r / B⌋₊ • v) i).natAbs : ℝ) ≤ d * (r / B + B) := by
  let z (i : Fin d) : ℝ := (B : ℝ) * (x i : ℝ) / r
  let v (i : Fin d) : ℤ := ⌊z i⌋
  let k : ℕ := ⌊r / B⌋₊
  have bpos : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hz (i : Fin d) : |z i| ≤ B := by
    dsimp [z]
    rw [abs_div, abs_of_pos hr, abs_mul, abs_of_pos bpos, div_le_iff₀ hr]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hx i) bpos.le
  have hvlo (i : Fin d) : -(B : ℤ) ≤ v i :=
    Int.le_floor.mpr (by exact_mod_cast (abs_le.mp (hz i)).1)
  have hvhi (i : Fin d) : v i ≤ (B : ℤ) := by
    have h := (Int.floor_le (z i)).trans (abs_le.mp (hz i)).2
    exact_mod_cast h
  refine ⟨v, Finset.mem_Icc.mpr ⟨hvlo, hvhi⟩, ?_⟩
  change (∑ i, (((x - k • v) i).natAbs : ℝ)) ≤ _
  have hk : (k : ℝ) ≤ r / B := Nat.floor_le (div_nonneg hr.le bpos.le)
  have hk' : r / B - (k : ℝ) ≤ 1 := (Nat.self_sub_floor_lt_one (r / B)).le
  have hcoord (i : Fin d) : (((x - k • v) i).natAbs : ℝ) ≤ r / B + B := by
    rw [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
    have hcast : ((k • v) i : ℝ) = (k : ℝ) * (v i : ℝ) := by
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [hcast]
    have hv : |(v i : ℝ)| ≤ B := abs_le.mpr ⟨by exact_mod_cast hvlo i, by exact_mod_cast hvhi i⟩
    have he : |z i - (v i : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using (Int.lt_floor_add_one (z i)).le)
    have hscale : (r / (B : ℝ)) * z i = x i := by
      dsimp [z]
      field_simp
    calc
      _ = |(r / (B : ℝ)) * (z i - v i) + (r / B - (k : ℝ)) * v i| := by
        congr 1
        linear_combination -hscale
      _ ≤ |(r / (B : ℝ)) * (z i - v i)| + |(r / B - (k : ℝ)) * v i| :=
        abs_add_le _ _
      _ ≤ r / B + B := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hr.le bpos.le),
          abs_of_nonneg (sub_nonneg.mpr hk)]
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_left he (div_nonneg hr.le bpos.le))
          (by simpa using mul_le_mul hk' hv (abs_nonneg _) zero_le_one)
  calc
    _ ≤ ∑ _ : Fin d, (r / B + B) := Finset.sum_le_sum fun i _ => hcoord i
    _ = _ := by simp [nsmul_eq_mul, mul_add]

/-- The asymptotic seminorm approximates the connection distance uniformly on the lattice. -/
private theorem eventually_uniform_connection_distance
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1))
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i : Fin d, -Real.log (tau q 0 (Pi.single i 1)).toReal ≤ A)
    (m : Seminorm ℝ (Fin d → ℝ)) (hm : Continuous m)
    (hmq : ∀ v : Fin d → ℚ, m (fun i => (v i : ℝ)) = rate v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x : Fin d → ℤ, R ≤ (∑ i, ((x i).natAbs : ℝ)) →
      0 ≤ -Real.log (tau q 0 x).toReal - m (fun i => (x i : ℝ)) ∧
      -Real.log (tau q 0 x).toReal - m (fun i => (x i : ℝ)) ≤ ε * ∑ i, ((x i).natAbs : ℝ) := by
  let coeVec : (Fin d → ℤ) → (Fin d → ℝ) := fun x i => x i
  let D : (Fin d → ℤ) → ℝ := fun x => -Real.log (tau q 0 x).toReal
  have hmz (x : Fin d → ℤ) : m (coeVec x) = rate (fun i => (x i : ℚ)) := by
    simpa only [Rat.cast_intCast] using hmq (fun i => (x i : ℚ))
  have hlim (v : Fin d → ℤ) :
      Tendsto (fun n : ℕ => D (n • v) / n) atTop (𝓝 (m (coeVec v))) := by
    rw [hmz, rationalConnectionRate_intCast q hinv rate hrate hstep]
    exact tendsto_latticeConnectionRate q hinv hstep v
  have hlow (x : Fin d → ℤ) : m (coeVec x) ≤ D x := by
    rw [hmz, rationalConnectionRate_intCast q hinv rate hrate hstep]
    exact latticeConnectionRate_le q x
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (8 * A * d / ε))
  have hB1 : (1 : ℝ) ≤ B := ((le_max_left _ _).trans hB.le)
  have hB0 : 0 < (B : ℝ) := zero_lt_one.trans_le hB1
  have hBnat : 0 < B := Nat.cast_pos.mp hB0
  have hcoeff : 2 * A * d / (B : ℝ) ≤ ε / 4 := by
    have hb := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hB.le)
    exact (div_le_iff₀ hB0).mpr (by nlinarith only [hb])
  let T : Finset (Fin d → ℤ) := Finset.Icc (fun _ => -(B : ℤ)) (fun _ => (B : ℤ))
  have hfinite : ∀ᶠ n : ℕ in atTop, ∀ v ∈ T, D (n • v) / n < m (coeVec v) + ε / 4 := by
    refine (eventually_all_finset T).2 fun v _ => ?_
    exact (hlim v).eventually_lt_const (by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hfinite
  let R : ℝ := (B : ℝ) * (M + 1) + 8 * A * d * B / ε
  refine ⟨R, fun x hx => ⟨sub_nonneg.mpr (hlow x), ?_⟩⟩
  let r : ℝ := ∑ i, ((x i).natAbs : ℝ)
  have hconst : 0 ≤ 8 * A * d * B / ε :=
    div_nonneg (by positivity) hε.le
  have hR₁ : (B : ℝ) * (M + 1) ≤ r := (le_add_of_nonneg_right hconst).trans hx
  have hr : 0 < r := (mul_pos hB0 (by positivity : 0 < (M : ℝ) + 1)).trans_le hR₁
  have hR₂ : 8 * A * d * B / ε ≤ r :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (B : ℝ) * (M + 1))).trans hx
  have herr : 2 * A * d * B ≤ ε / 4 * r :=
    by nlinarith only [(div_le_iff₀ hε).mp hR₂]
  have hxcoord (i : Fin d) : |(x i : ℝ)| ≤ r := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact Finset.single_le_sum (fun j _ => Nat.cast_nonneg (x j).natAbs) (Finset.mem_univ i)
  obtain ⟨v, hvT, hvx⟩ := lattice_grid_approximation B hBnat x r hr hxcoord
  let k : ℕ := ⌊r / B⌋₊
  let y : Fin d → ℤ := k • v
  have hk : M + 1 ≤ k := (Nat.le_floor_iff (div_nonneg hr.le hB0.le)).2 (by
    rw [Nat.cast_add, Nat.cast_one]
    exact (le_div_iff₀ hB0).2 (by simpa only [mul_comm] using hR₁))
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr : (k : ℝ) ≤ r := (Nat.floor_le (div_nonneg hr.le hB0.le)).trans
    (div_le_self hr.le hB1)
  have hclose : ∑ i, (((x - y) i).natAbs : ℝ) ≤ d * (r / B + B) := hvx
  have hD := abs_neg_log_tau_zero_sub_le q hinv hstep hA x y
  have hmxy :=
    abs_continuous_extension_sub_le q hinv rate hrate hstep hA hm hmq (coeVec x) (coeVec y)
  have hdist : ∑ i, |coeVec x i - coeVec y i| = ∑ i, (((x - y) i).natAbs : ℝ) := by
    simp only [coeVec, Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub]
  rw [hdist] at hmxy
  have hry : m (coeVec y) = (k : ℝ) * m (coeVec v) := by
    have hcoe : coeVec y = (k : ℝ) • coeVec v := by
      ext i
      change ((k • v i : ℤ) : ℝ) = (k : ℝ) * (v i : ℝ)
      simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [hcoe, map_smul_eq_mul, Real.norm_of_nonneg hk0.le]
  have hvlim := hM k (by omega) v hvT
  have hy : D y - m (coeVec y) ≤ ε / 4 * r := by
    have h := (div_lt_iff₀ hk0).mp hvlim
    rw [hry]
    change D (k • v) - (k : ℝ) * m (coeVec v) ≤ _
    nlinarith only [h, mul_le_mul_of_nonneg_left hkr (by positivity : 0 ≤ ε / 4)]
  have hmesh : 2 * A * (d * (r / B + B)) ≤ ε / 2 * r := calc
    _ = (2 * A * d / B) * r + 2 * A * d * B := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hcoeff hr.le, herr]
  change D x - m (coeVec x) ≤ ε * r
  have hclose' := mul_le_mul_of_nonneg_left hclose hA0
  change |D x - D y| ≤ _ at hD
  linarith only [hD, hmxy, hy, hmesh, hclose', mul_nonneg hε.le hr.le,
    le_abs_self (D x - D y), neg_abs_le (m (coeVec x) - m (coeVec y))]

end RationalExtension

/-- The directional connection limit defines a continuous seminorm with uniform lattice error. -/
theorem existsUnique_directionalConnectionSeminorm [Nonempty (Fin d)]
    (hstep : ∀ i : Fin d, 0 < tau q 0 (Pi.single i 1)) :
    let A := (Finset.univ : Finset (Fin d)).sup' Finset.univ_nonempty
      (fun i => -Real.log (tau q 0 (Pi.single i 1)).toReal)
    ∃! m : Seminorm ℝ (Fin d → ℝ), Continuous m ∧
      (∀ x : Fin d → ℤ, m (fun i => (x i : ℝ)) =
        ⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • x)).toReal / (n : ℕ)) ∧
      (∀ v : Fin d → ℝ, m v ≤ A * ∑ i, |v i|) ∧
      ∀ ε > 0, ∃ R : ℝ, ∀ x : Fin d → ℤ, R ≤ (∑ i, ((x i).natAbs : ℝ)) →
        let r : ℝ := ∑ i, ((x i).natAbs : ℝ)
        let mₓ := m (fun i => (x i : ℝ))
        (0 ≤ -Real.log (tau q 0 x).toReal - mₓ ∧
          -Real.log (tau q 0 x).toReal - mₓ ≤ ε * r) ∧
        Real.exp (-mₓ - ε * r) ≤ (tau q 0 x).toReal ∧
          (tau q 0 x).toReal ≤ Real.exp (-mₓ) := by
  intro A
  let rate (v : Fin d → ℚ) : ℝ :=
    let h := exists_clear_denominators v
    let z : Fin d → ℤ := fun i => (h.choose_spec.2 i).choose
    (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • z)).toReal / (n : ℕ)) / h.choose
  have hrate (v : Fin d → ℚ) :
      let h := exists_clear_denominators v
      let z : Fin d → ℤ := fun i => (h.choose_spec.2 i).choose
      rate v = (⨅ n : ℕ+, -Real.log (tau q 0 ((n : ℕ) • z)).toReal / (n : ℕ)) / h.choose :=
    rfl
  have hA (i : Fin d) : -Real.log (tau q 0 (Pi.single i 1)).toReal ≤ A :=
    Finset.le_sup' (fun j : Fin d => -Real.log (tau q 0 (Pi.single j 1)).toReal)
      (Finset.mem_univ i)
  have hA0 : 0 ≤ A :=
    (neg_log_tau_nonneg q 0 _).trans (hA (Classical.choice ‹Nonempty (Fin d)›))
  obtain ⟨m, ⟨hm, hmq⟩, huniq⟩ :=
    existsUnique_continuous_seminorm_extending_rationalConnectionRate q hinv rate hrate
      hstep hA0 hA
  refine ⟨m, ⟨hm, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [show m (fun i => (x i : ℝ)) = rate (fun i => (x i : ℚ)) by
      simpa only [Rat.cast_intCast] using hmq (fun i => (x i : ℚ))]
    exact rationalConnectionRate_intCast q hinv rate hrate hstep x
  · intro v
    simpa [abs_of_nonneg (apply_nonneg m v)] using
      abs_continuous_extension_sub_le q hinv rate hrate hstep hA hm hmq v 0
  · intro ε hε
    obtain ⟨R, hR⟩ :=
      eventually_uniform_connection_distance q hinv rate hrate hstep hA0 hA m hm hmq hε
    refine ⟨R, fun x hx => ?_⟩
    have hτ := tau_toReal_pos (tau_zero_pos_of_coordinate_pos q hinv hstep x)
    refine ⟨hR x hx, ?_, ?_⟩
    · rw [← Real.exp_log hτ]
      exact Real.exp_le_exp.mpr (by linarith [(hR x hx).2])
    · rw [← Real.exp_log hτ]
      exact Real.exp_le_exp.mpr (by linarith [(hR x hx).1])
  · rintro m' ⟨hm'c, hm'z, _, _⟩
    refine huniq m' ⟨hm'c, fun v => ?_⟩
    obtain ⟨k, hk, hv⟩ := exists_clear_denominators v
    choose x hx using hv
    have hcoe : (fun i => (x i : ℝ)) = (k : ℝ) • (fun i => (v i : ℝ)) := by
      ext i
      change (x i : ℝ) = (k : ℝ) * (v i : ℝ)
      exact_mod_cast hx i
    have hz := hm'z x
    rw [hcoe, map_smul_eq_mul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hz
    rw [rationalConnectionRate_eq q hinv rate hrate hstep v x hk hx]
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hk.ne')]
    simpa only [mul_comm] using hz

end PercLib.Percolation.Bond

end
