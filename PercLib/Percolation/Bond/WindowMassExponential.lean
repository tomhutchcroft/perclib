/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Percolation.Bond.LargestClusterTail
public import PercLib.Percolation.Bond.WindowMassMoments
public import PercLib.Combinatorics.Finpartition.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Exponential bounds for squared component mass

The partition coefficient has factorial growth. The even-moment bound then controls
the exponential moment of the square root through the hyperbolic cosine series.

## Main results

* `Finpartition.sum_prod_factorial_two_mul_card_le` bounds the partition coefficient.
* `lintegral_sum_component_sq_pow_le_factorial` bounds the integer moments.
* `lintegral_exp_sqrt_sum_component_sq_div_le` bounds the exponential moment at the
  susceptibility scale.
* `law_sum_component_sq_ge_le` gives the explicit tail bound.
* `lintegral_exp_normalized_sqrt_sum_component_sq_le` gives the critical-window bound.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal Nat

namespace Finpartition

/-- The sum of the doubled block factorials over all partitions of `s` is bounded by
`2 ^ #s * (2 * #s)!`. -/
theorem sum_prod_factorial_two_mul_card_le {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ P : Finpartition s, ∏ B ∈ P.parts, (2 * #B)!) ≤ 2 ^ #s * (2 * #s)! := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      let : Unique (Finpartition (∅ : Finset α)) :=
        (inferInstance : Unique (Finpartition (⊥ : Finset α)))
      simp [show ∀ P : Finpartition (∅ : Finset α), P.parts = ∅ from
        fun P ↦ P.parts_eq_empty_iff.mpr rfl]
  | @insert a s ha ih =>
      rw [Finpartition.sum_insert_eq_sum_add_sum ha, card_insert_of_notMem ha]
      -- Inserting into a nonempty block of size b costs at most c * b.
      let c := (2 * #s + 2) * 3
      calc
        _ ≤ ∑ P : Finpartition s,
            (2 + c * #s) * ∏ B ∈ P.parts, (2 * #B)! := by
          refine Finset.sum_le_sum fun P _ ↦ ?_
          have hinsert : ∀ (B : Finset α) (hB : B ∈ P.parts),
              (∏ D ∈ (P.insertIntoPart ha B hB).parts, (2 * #D)!) ≤
                c * #B * ∏ D ∈ P.parts, (2 * #D)! := by
            intro B hB
            have haB := P.notMem_of_mem_parts ha hB
            have hBpos := card_pos.mpr (P.nonempty_of_mem_parts hB)
            have hBs := card_le_card (P.le hB)
            have hnew : insert a B ∉ P.parts.erase B := fun h ↦
              P.notMem_of_mem_parts ha (mem_of_mem_erase h) (mem_insert_self a B)
            rw [P.parts_insertIntoPart, prod_insert hnew, card_insert_of_notMem haB,
              show 2 * (#B + 1) = 2 * #B + 1 + 1 by omega,
              Nat.factorial_succ, Nat.factorial_succ]
            rw [← prod_erase_mul P.parts (fun D ↦ (2 * #D)!) hB]
            calc
              _ = (2 * #B + 2) * (2 * #B + 1) *
                  (∏ D ∈ P.parts.erase B, (2 * #D)!) * (2 * #B)! := by ring
              _ ≤ (c * #B) * (∏ D ∈ P.parts.erase B, (2 * #D)!) * (2 * #B)! := by
                apply Nat.mul_le_mul_right
                apply Nat.mul_le_mul_right
                dsimp [c]
                rw [mul_assoc]
                exact Nat.mul_le_mul (by omega) (by omega)
              _ = _ := by ring
          rw [P.parts_extendSingleton, prod_insert (P.singleton_notMem_parts ha), add_mul]
          simp only [card_singleton, show (2 * 1)! = 2 by decide]
          gcongr
          calc
            _ ≤ ∑ B ∈ P.parts.attach, c * #B.1 * ∏ D ∈ P.parts, (2 * #D)! :=
              Finset.sum_le_sum fun B _ ↦ hinsert B.1 B.2
            _ = _ := by
              rw [sum_attach P.parts (fun B ↦ c * #B * ∏ D ∈ P.parts, (2 * #D)!),
                ← sum_mul, ← mul_sum, P.sum_card_parts]
        _ = (2 + c * #s) * ∑ P : Finpartition s, ∏ B ∈ P.parts, (2 * #B)! := by
          rw [mul_sum]
        _ ≤ (2 + c * #s) * (2 ^ #s * (2 * #s)!) := Nat.mul_le_mul_left _ ih
        _ ≤ _ := by
          rw [pow_succ, show 2 * (#s + 1) = 2 * #s + 1 + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ]
          calc
            _ ≤ (2 * ((2 * #s + 2) * (2 * #s + 1))) * (2 ^ #s * (2 * #s)!) := by
              gcongr
              dsimp [c]
              nlinarith
            _ = _ := by ring

end Finpartition

namespace PercLib.Probability

/-- A factorial bound on all even moments gives an exponential bound by the series for
`cosh`, for any measure. -/
theorem lintegral_exp_le_of_even_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ ω, 0 ≤ X ω)
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθC : C * θ ^ 2 < 1)
    (hmom : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (X ω ^ (2 * m)) ∂μ ≤
      ENNReal.ofReal (C ^ m * (2 * m)!)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂μ ≤
      ENNReal.ofReal (2 / (1 - C * θ ^ 2)) := by
  have hcosh ω : ENNReal.ofReal (Real.cosh (θ * X ω)) =
      ∑' m : ℕ, ENNReal.ofReal (θ ^ (2 * m) / (2 * m)!) *
        ENNReal.ofReal (X ω ^ (2 * m)) := by
    have hω := hX₀ ω
    rw [Real.cosh_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (Real.hasSum_cosh (θ * X ω)).summable]
    congr 1 with m
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (2 * Real.cosh (θ * X ω)) ∂μ := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      rw [Real.cosh_eq]
      linarith [Real.exp_nonneg (-(θ * X ω))]
    _ = 2 * ∑' m : ℕ, ENNReal.ofReal (θ ^ (2 * m) / (2 * m)!) *
        ∫⁻ ω, ENNReal.ofReal (X ω ^ (2 * m)) ∂μ := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      rw [lintegral_const_mul _ ((hX.const_mul _).cosh.ennreal_ofReal)]
      simp_rw [hcosh]
      rw [lintegral_tsum fun m ↦ ((hX.pow_const _).ennreal_ofReal.const_mul _).aemeasurable]
      congr 1
      congr 1 with m
      rw [lintegral_const_mul _ (hX.pow_const _).ennreal_ofReal]
    _ ≤ 2 * ∑' m : ℕ, ENNReal.ofReal ((C * θ ^ 2) ^ m) := by
      refine mul_le_mul_of_nonneg_left (tsum_le_tsum (fun m ↦ ?_)) zero_le
      refine (mul_le_mul_of_nonneg_left (hmom m) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_pow, pow_mul]
      congr 1
      have hn : ((2 * m)! : ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by
      have hnn : 0 ≤ C * θ ^ 2 := by positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one hnn hθC), tsum_geometric_of_lt_one hnn hθC,
        div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]

end PercLib.Probability

namespace PercLib.Percolation.Bond

private theorem doubleFactorial_odd_le_even (k : ℕ) : (2 * k + 1)‼ ≤ (2 * (k + 1))‼ := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega,
        Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
      exact Nat.mul_le_mul (by omega) ih

private theorem doubleFactorial_block_le (s : ℕ) (hs : 0 < s) :
    (4 * s - 5)‼ ≤ 4 ^ s * (2 * s)! := by
  have hodd : (4 * s - 5)‼ ≤ (4 * s - 1)‼ := by
    by_cases h : s = 1
    · subst s
      decide
    · rw [show 4 * s - 1 = (4 * s - 5) + 2 + 2 by omega,
        Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
      exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
  refine hodd.trans ?_
  have h := doubleFactorial_odd_le_even (2 * s - 1)
  rw [show 2 * (2 * s - 1) + 1 = 4 * s - 1 by omega,
    show 2 * (2 * s - 1 + 1) = 2 * (2 * s) by omega, Nat.doubleFactorial_two_mul,
    pow_mul] at h
  exact h

variable {V : Type*} [Fintype V]

/-- The integer moments of the total squared component mass are bounded by
`(8 H)^m (2 * m)!` with `H = max (N * M) (M ^ 4)`. -/
theorem lintegral_sum_component_sq_pow_le_factorial (q : Sym2 V → unitInterval) (m : ℕ) :
    let M := ⨆ x, chi q x
    let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
    ∫⁻ ω, ((∑' C : (openGraph ω).ConnectedComponent, C.supp.ncard ^ 2 : ℕ) : ℝ≥0∞) ^ m
        ∂law q ≤ (8 * H) ^ m * ((2 * m)! : ℕ) := by
  classical
  let M := ⨆ x, chi q x
  let N := (Fintype.card V : ℝ≥0∞)
  let H := max (N * M) (M ^ 4)
  change _ ≤ (8 * H) ^ m * ((2 * m)! : ℕ)
  refine (lintegral_sum_component_sq_pow_le q m).trans ?_
  calc
    _ ≤ ∑ π : Finpartition (univ : Finset (Fin m)),
        H ^ m * (4 ^ m * ∏ B ∈ π.parts, (((2 * #B)! : ℕ) : ℝ≥0∞)) := by
      refine Finset.sum_le_sum fun π _ ↦ ?_
      have hs : ∑ B ∈ π.parts, #B = m := by
        rw [π.sum_card_parts, card_univ, Fintype.card_fin]
      have hk : #π.parts ≤ m := by
        calc
          #π.parts = ∑ B ∈ π.parts, 1 := card_eq_sum_ones _
          _ ≤ ∑ B ∈ π.parts, #B :=
            Finset.sum_le_sum fun B hB ↦ card_pos.mpr (π.nonempty_of_mem_parts hB)
          _ = m := hs
      have hscale : N ^ #π.parts * M ^ (4 * m - 3 * #π.parts) ≤ H ^ m := by
        calc
          _ = (N * M) ^ #π.parts * (M ^ 4) ^ (m - #π.parts) := by
            rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
            congr 2
            omega
          _ ≤ H ^ #π.parts * H ^ (m - #π.parts) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
          _ = H ^ m := by rw [← pow_add, Nat.add_sub_of_le hk]
      have hcoeff : (∏ B ∈ π.parts, (((4 * #B - 5)‼ : ℕ) : ℝ≥0∞)) ≤
          4 ^ m * ∏ B ∈ π.parts, (((2 * #B)! : ℕ) : ℝ≥0∞) := by
        calc
          _ ≤ ∏ B ∈ π.parts, (4 : ℝ≥0∞) ^ #B * ((2 * #B)! : ℕ) := by
            refine prod_le_prod fun B hB ↦ ?_
            exact_mod_cast doubleFactorial_block_le #B (card_pos.mpr (π.nonempty_of_mem_parts hB))
          _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum, hs]
      exact mul_le_mul' hscale hcoeff
    _ = (H ^ m * 4 ^ m) *
        ∑ π : Finpartition (univ : Finset (Fin m)),
          ∏ B ∈ π.parts, (((2 * #B)! : ℕ) : ℝ≥0∞) := by
      rw [mul_sum]
      simp only [mul_assoc]
    _ ≤ (H ^ m * 4 ^ m) * (2 ^ m * ((2 * m)! : ℕ)) := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact_mod_cast (Finpartition.sum_prod_factorial_two_mul_card_le
        (univ : Finset (Fin m))).trans_eq (by simp)
    _ = _ := by
      rw [← mul_pow, ← mul_assoc, ← mul_pow]
      congr 2
      ring

private theorem massScale_ne_top (q : Sym2 V → unitInterval) :
    let M := ⨆ x, chi q x
    max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4) ≠ ⊤ :=
  ne_top_of_lt (max_lt
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (iSup_chi_ne_top q)).lt_top
    (ENNReal.pow_ne_top (iSup_chi_ne_top q)).lt_top)

private theorem lintegral_exp_scaled_sqrt_sum_component_sq_le (q : Sym2 V → unitInterval)
    {a C θ : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθC : C * θ ^ 2 < 1)
    (hscale :
      let M := ⨆ x, chi q x
      let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
      8 * H.toReal * a ^ 2 ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (a * Real.sqrt
      (∑' D : (openGraph ω).ConnectedComponent, D.supp.ncard ^ 2 : ℕ)))) ∂law q ≤
      ENNReal.ofReal (2 / (1 - C * θ ^ 2)) := by
  classical
  let M := ⨆ x, chi q x
  let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
  let T : Config V → ℝ≥0∞ := fun ω ↦
    (∑' D : (openGraph ω).ConnectedComponent, D.supp.ncard ^ 2 : ℕ)
  have hT : Measurable T := measurable_sum_component_sq
  have hTreal ω : (T ω).toReal =
      (∑' D : (openGraph ω).ConnectedComponent, D.supp.ncard ^ 2 : ℕ) := by
    simp only [T, ENNReal.toReal_natCast]
  have hscale' : (8 * H) * ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal C := by
    have h := ENNReal.ofReal_le_ofReal hscale
    change ENNReal.ofReal (8 * H.toReal * a ^ 2) ≤ _ at h
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (massScale_ne_top q)] at h
  simp_rw [← hTreal]
  refine PercLib.Probability.lintegral_exp_le_of_even_moments
    (hT.ennreal_toReal.sqrt.const_mul _) (fun _ ↦ by positivity) hC hθ hθC fun m ↦ ?_
  have hpow ω : ENNReal.ofReal ((a * Real.sqrt (T ω).toReal) ^ (2 * m)) =
      (ENNReal.ofReal (a ^ 2)) ^ m * T ω ^ m := by
    rw [pow_mul, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact ENNReal.natCast_ne_top _
  simp_rw [hpow]
  rw [lintegral_const_mul _ (hT.pow_const _)]
  calc
    _ ≤ ENNReal.ofReal (a ^ 2) ^ m * ((8 * H) ^ m * ((2 * m)! : ℕ)) :=
      mul_le_mul_of_nonneg_left (lintegral_sum_component_sq_pow_le_factorial q m) zero_le
    _ = ((8 * H) * ENNReal.ofReal (a ^ 2)) ^ m * ((2 * m)! : ℕ) := by
      rw [← mul_assoc, ← mul_pow, mul_comm (ENNReal.ofReal (a ^ 2)) (8 * H)]
    _ ≤ ENNReal.ofReal C ^ m * ((2 * m)! : ℕ) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hC, ENNReal.ofReal_natCast]

variable [Nonempty V]

private theorem massScale_toReal_pos (q : Sym2 V → unitInterval) :
    let M := ⨆ x, chi q x
    0 < (max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)).toReal := by
  let M := ⨆ x, chi q x
  have hM : 0 < M := (zero_lt_one.trans_le
    (one_le_chi q (Classical.arbitrary V))).trans_le (le_iSup (chi q) _)
  have hpow : 0 < M ^ 4 := by
    exact bot_lt_iff_ne_bot.mpr (pow_ne_zero _ hM.ne')
  exact ENNReal.toReal_pos (hpow.trans_le (le_max_right _ _)).ne' (massScale_ne_top q)

private theorem mul_sq_lt_one_of_lt_one_div_sqrt {C θ : ℝ}
    (hC : 0 < C) (hθ : 0 ≤ θ) (h : θ < 1 / Real.sqrt C) : C * θ ^ 2 < 1 := by
  have hlt := (lt_div_iff₀ (Real.sqrt_pos.2 hC)).mp h
  have hs := sq_lt_sq₀ (by positivity : 0 ≤ θ * Real.sqrt C) (by norm_num : (0 : ℝ) ≤ 1)
  simpa [mul_pow, Real.sq_sqrt hC.le, mul_comm] using hs.mpr hlt

/-- The square root of the squared component mass, divided by the square root of
`H = max (N * M) (M ^ 4)`, has the stated exponential moment. -/
theorem lintegral_exp_sqrt_sum_component_sq_div_le (q : Sym2 V → unitInterval)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1 / Real.sqrt 8) :
    let M := ⨆ x, chi q x
    let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Real.sqrt
      (((∑' D : (openGraph ω).ConnectedComponent, D.supp.ncard ^ 2 : ℕ) : ℝ) / H.toReal)))
      ∂law q ≤ ENNReal.ofReal (2 / (1 - 8 * θ ^ 2)) := by
  classical
  let M := ⨆ x, chi q x
  let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
  have hH : 0 < H.toReal := massScale_toReal_pos q
  have hθ₂ := mul_sq_lt_one_of_lt_one_div_sqrt (by norm_num) hθ hθ₁
  have hs : 8 * H.toReal * (Real.sqrt H.toReal)⁻¹ ^ 2 ≤ (8 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt hH.le, ← div_eq_mul_inv]
    exact (div_le_iff₀ hH).2 (le_refl _)
  convert lintegral_exp_scaled_sqrt_sum_component_sq_le q (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (by norm_num) hθ hθ₂ hs using 2 with ω
  funext ω
  dsimp only [H, M]
  rw [Real.sqrt_div (by positivity), div_eq_inv_mul]

/-- The upper tail of the total squared component mass at scale `H u²`. -/
theorem law_sum_component_sq_ge_le (q : Sym2 V → unitInterval)
    {u : ℝ} (hu : 0 ≤ u) :
    let M := ⨆ x, chi q x
    let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
    law q {ω | H.toReal * u ^ 2 ≤
      ((∑' D : (openGraph ω).ConnectedComponent, D.supp.ncard ^ 2 : ℕ) : ℝ)} ≤
        min 1 (ENNReal.ofReal (4 * Real.exp (-u / 4))) := by
  classical
  let M := ⨆ x, chi q x
  let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
  let T : Config V → ℝ := fun ω ↦
    (∑' D : (openGraph ω).ConnectedComponent, D.supp.ncard ^ 2 : ℕ)
  let f : Config V → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp ((1 / 4) * Real.sqrt (T ω / H.toReal)))
  have hT : Measurable T := by
    simpa only [T, ENNReal.toReal_natCast] using
      (measurable_sum_component_sq (V := V)).ennreal_toReal
  have hf : Measurable f :=
    (((hT.div_const _).sqrt.const_mul _).exp.ennreal_ofReal)
  have hH : 0 < H.toReal := massScale_toReal_pos q
  have hθ : (1 / 4 : ℝ) < 1 / Real.sqrt 8 := by
    have hs := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)).2 (by norm_num : (8 : ℝ) < 4 ^ 2)
    apply (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 8))).2
    linarith
  have hint : ∫⁻ ω, f ω ∂law q ≤ 4 := by
    simpa only [f, T, show (2 / (1 - 8 * (1 / 4 : ℝ) ^ 2)) = 4 by norm_num,
      ENNReal.ofReal_ofNat] using
      lintegral_exp_sqrt_sum_component_sq_div_le q (by norm_num) hθ
  change law q {ω | H.toReal * u ^ 2 ≤ T ω} ≤ _
  refine le_min prob_le_one ?_
  have hsub : {ω | H.toReal * u ^ 2 ≤ T ω} ⊆ {ω | ENNReal.ofReal (Real.exp (u / 4)) ≤ f ω} := by
    intro ω hω
    change H.toReal * u ^ 2 ≤ T ω at hω
    have hroot : u ≤ Real.sqrt (T ω / H.toReal) := by
      rw [← Real.sqrt_sq hu]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hH).2 (by simpa only [mul_comm] using hω))
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div hf.aemeasurable
    (by positivity : ENNReal.ofReal (Real.exp (u / 4)) ≠ 0) ENNReal.ofReal_ne_top).trans ?_
  calc
    _ ≤ (4 : ℝ≥0∞) / ENNReal.ofReal (Real.exp (u / 4)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      congr 1
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring

/-- Under the critical-window susceptibility bound, the square-root mass scaled by
`N ^ (-2 / 3)` has an exponential moment independent of the vertex count. -/
theorem lintegral_exp_normalized_sqrt_sum_component_sq_le (q : Sym2 V → unitInterval)
    {K : ℝ≥0} (hK : (⨆ x, chi q x) ≤ (K : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) ^ (1 / 3 : ℝ))
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ₁ : θ < 1 / Real.sqrt (8 * max (K : ℝ) ((K : ℝ) ^ 4))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((Fintype.card V : ℝ) ^ (-(2 / 3 : ℝ)) *
      Real.sqrt (∑' D : (openGraph ω).ConnectedComponent, D.supp.ncard ^ 2 : ℕ)))) ∂law q ≤
      ENNReal.ofReal (2 / (1 - 8 * max (K : ℝ) ((K : ℝ) ^ 4) * θ ^ 2)) := by
  classical
  let N : ℝ := Fintype.card V
  let M := ⨆ x, chi q x
  let H := max ((Fintype.card V : ℝ≥0∞) * M) (M ^ 4)
  let κ := max (K : ℝ) ((K : ℝ) ^ 4)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := V)
  have hMtop : M ≠ ⊤ := iSup_chi_ne_top q
  have hNtop : ((Fintype.card V : ℝ≥0∞) ^ (1 / 3 : ℝ)) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)).ne
  have hM : M.toReal ≤ (K : ℝ) * N ^ (1 / 3 : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hNtop) hK
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at h
    exact h
  have hKpos : 0 < (K : ℝ) := by
    have hpos : 0 < (K : ℝ) * N ^ (1 / 3 : ℝ) :=
      zero_lt_one.trans_le ((one_le_toReal_iSup_chi q).trans hM)
    exact pos_of_mul_pos_left hpos (by positivity)
  have hκ : 0 < κ := hKpos.trans_le (le_max_left _ _)
  have hscale : H.toReal ≤ κ * N ^ (4 / 3 : ℝ) := by
    have hpow₁ : N * N ^ (1 / 3 : ℝ) = N ^ (4 / 3 : ℝ) := by
      calc
        _ = N ^ (1 : ℝ) * N ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hN]
          norm_num
    have hpow₄ : (N ^ (1 / 3 : ℝ)) ^ (4 : ℕ) = N ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
      norm_num
    have hH : H.toReal = max (N * M.toReal) (M.toReal ^ 4) := by
      have ha : ((Fintype.card V : ℝ≥0∞) * M) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hMtop
      have hb : M ^ 4 ≠ ⊤ := ENNReal.pow_ne_top hMtop
      dsimp only [H]
      rw [ENNReal.toReal_max ha hb, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_pow]
    rw [hH]
    refine max_le ?_ ?_
    · calc
        N * M.toReal ≤ N * ((K : ℝ) * N ^ (1 / 3 : ℝ)) := by gcongr
        _ = (K : ℝ) * N ^ (4 / 3 : ℝ) := by
          rw [← hpow₁]
          ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · calc
        M.toReal ^ 4 ≤ ((K : ℝ) * N ^ (1 / 3 : ℝ)) ^ (4 : ℕ) := by gcongr
        _ = (K : ℝ) ^ 4 * N ^ (4 / 3 : ℝ) := by rw [mul_pow, hpow₄]
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hcancel : N ^ (4 / 3 : ℝ) * (N ^ (-(2 / 3 : ℝ))) ^ (2 : ℕ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
    norm_num
  have hs : 8 * H.toReal * (N ^ (-(2 / 3 : ℝ))) ^ 2 ≤ 8 * κ := by
    calc
      _ ≤ 8 * (κ * N ^ (4 / 3 : ℝ)) * (N ^ (-(2 / 3 : ℝ))) ^ 2 := by gcongr
      _ = (8 * κ) * (N ^ (4 / 3 : ℝ) * (N ^ (-(2 / 3 : ℝ))) ^ 2) := by ring
      _ = _ := by rw [hcancel, mul_one]
  exact lintegral_exp_scaled_sqrt_sum_component_sq_le q (by positivity) (by positivity) hθ
    (mul_sq_lt_one_of_lt_one_div_sqrt (by positivity) hθ hθ₁) hs

end PercLib.Percolation.Bond
