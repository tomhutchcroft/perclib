/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.SpatialMoments.Localization
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weak cutoff localization from moment ratios

The expected volume lost outside a ball and the ratio of moments of orders
`2q - 1`, `1` and `q` bound the relative loss of the moment of order `q`.
This is the argument of wiki assertion 39MV in `cutoff-localization`.

## Main results

* `lintegral_pow_succ_le_add_moment_loss` bounds the moment lost when part of a mass is removed.
* `cluster_moment_relative_ball_loss` turns a spatial bound and a moment ratio into relative loss.
* `exists_cluster_moments_le_mul_ball_of_moment_ratios` chooses a uniform radius multiplier.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PercLib.Percolation.Bond

variable {V : Type*}

private theorem pow_succ_le_add_loss (y d : ℝ≥0∞) (n : ℕ) :
    (y + d) ^ (n + 1) ≤ y ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * (y + d) ^ n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (y + d) ^ (n + 1 + 1) = (y + d) ^ (n + 1) * y + (y + d) ^ (n + 1) * d := by
        rw [pow_succ, mul_add]
      _ ≤ (y ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * (y + d) ^ n * d) * y +
          (y + d) ^ (n + 1) * d := by gcongr
      _ = y ^ (n + 1 + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * (y + d) ^ n * d * y +
          (y + d) ^ (n + 1) * d := by rw [add_mul, ← pow_succ]
      _ ≤ y ^ (n + 1 + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * (y + d) ^ n * d * (y + d) +
          (y + d) ^ (n + 1) * d := by
        gcongr
        exact le_self_add
      _ = _ := by
        push_cast
        nth_rewrite 2 [pow_succ (y + d) n]
        ring

/-- The loss in a moment of order `n+1` is bounded by `n+1` times the
geometric mean of the moment of order `2*n+1` and the mean of the lost mass. -/
theorem lintegral_pow_succ_le_add_moment_loss {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X Y D : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (hD : Measurable D) (hsplit : ∀ ω, X ω = Y ω + D ω) (n : ℕ) :
    (∫⁻ ω, X ω ^ (n + 1) ∂μ) ≤ (∫⁻ ω, Y ω ^ (n + 1) ∂μ) +
      ((n + 1 : ℕ) : ℝ≥0∞) *
        (((∫⁻ ω, X ω ^ (2 * n + 1) ∂μ) * (∫⁻ ω, D ω ∂μ)) ^ (1 / 2 : ℝ)) := by
  let F := fun ω => X ω ^ (2 * n) * D ω
  have hF : Measurable F := (hX.pow_const _).mul hD
  have hFG := ENNReal.lintegral_mul_norm_pow_le hF.aemeasurable hD.aemeasurable
    (μ := μ) (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hprod (ω : Ω) : F ω ^ (1 / 2 : ℝ) * D ω ^ (1 / 2 : ℝ) = X ω ^ n * D ω := by
    have hpow : X ω ^ (2 * n) = (X ω ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
    rw [show F ω = _ from rfl, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_assoc, hsqrt]
    norm_num
  have hFle : (∫⁻ ω, F ω ∂μ) ≤ ∫⁻ ω, X ω ^ (2 * n + 1) ∂μ := by
    apply lintegral_mono
    intro ω
    change X ω ^ (2 * n) * D ω ≤ X ω ^ (2 * n + 1)
    rw [pow_succ]
    gcongr
    rw [hsplit]
    exact le_add_self
  have hCS : (∫⁻ ω, X ω ^ n * D ω ∂μ) ≤
      ((∫⁻ ω, X ω ^ (2 * n + 1) ∂μ) * (∫⁻ ω, D ω ∂μ)) ^ (1 / 2 : ℝ) := by
    simp only [hprod] at hFG
    refine hFG.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
    gcongr
  calc
    (∫⁻ ω, X ω ^ (n + 1) ∂μ) ≤ ∫⁻ ω,
        Y ω ^ (n + 1) + ((n + 1 : ℕ) : ℝ≥0∞) * (X ω ^ n * D ω) ∂μ := by
      refine lintegral_mono fun ω => ?_
      rw [hsplit ω, ← mul_assoc]
      exact pow_succ_le_add_loss _ _ n
    _ = (∫⁻ ω, Y ω ^ (n + 1) ∂μ) + ((n + 1 : ℕ) : ℝ≥0∞) *
        (∫⁻ ω, X ω ^ n * D ω ∂μ) := by
      rw [lintegral_add_left (hY.pow_const _)]
      congr 1
      exact lintegral_const_mul _ (show Measurable (fun ω => X ω ^ n * D ω) from
        (hX.pow_const n).mul hD)
    _ ≤ _ := by gcongr

private theorem measurable_encard_cluster_inter [Countable V] (o : V) (B : Set V) :
    Measurable fun ω : Config V => ((cluster ω o ∩ B).encard : ℝ≥0∞) :=
  (measurable_of_countable (fun n : ℕ∞ => (n : ℝ≥0∞))).comp <|
    measurable_encard.comp (Measurable.of_mem fun x => by
      by_cases hx : x ∈ B
      · simp only [mem_inter_iff, hx, and_true]
        exact (measurableSet_conn o x).mem
      · simp only [mem_inter_iff, hx, and_false]
        exact measurable_const)

private theorem one_le_lintegral_cluster_encard_pow (ρ : Sym2 V → unitInterval) (o : V)
    (j : ℕ) : 1 ≤ ∫⁻ ω, ((cluster ω o).encard : ℝ≥0∞) ^ j ∂law ρ := calc
  1 = ∫⁻ _ : Config V, 1 ∂law ρ := by simp
  _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (by
    rw [← ENat.toENNReal_one, ENat.toENNReal_le]
    exact one_le_encard_cluster ω o)

/-- Relative loss in the `(n+1)`st moment of a cutoff cluster when only
vertices in the ball of radius `C*r` are counted. The cutoff profile `ρ`
can vary with `r`. The root guarantees the denominator is positive. -/
theorem cluster_moment_relative_ball_loss [AddGroup V] [Countable V]
    (ρ : Sym2 V → unitInterval) (o : V) {N : V → ℝ} {p Cp r C A : ℝ}
    (hp : 0 < p) (hCp : 0 ≤ Cp) (hr : 0 < r) (hC : 0 < C) (n : ℕ)
    (hA₀ : n = 0 → A = 1)
    (hspatial : spatialMoment ρ o (fun z => ENNReal.ofReal (N z ^ p)) ≤
      ENNReal.ofReal ((Cp * r) ^ p) * chi ρ o) :
    let M := fun j : ℕ => ∫⁻ ω, ((cluster ω o).encard : ℝ≥0∞) ^ j ∂law ρ
    let L := (∫⁻ ω, ((cluster ω o ∩ {x | N (x - o) ≤ C * r}).encard : ℝ≥0∞) ^
      (n + 1) ∂law ρ).toReal
    chi ρ o < ⊤ → M (n + 1) < ⊤ → M (2 * n + 1) < ⊤ →
    (n ≠ 0 → (M (2 * n + 1)).toReal * (chi ρ o).toReal / (M (n + 1)).toReal ^ 2 ≤ A) →
    0 ≤ ((M (n + 1)).toReal - L) / (M (n + 1)).toReal ∧
    ((M (n + 1)).toReal - L) / (M (n + 1)).toReal ≤
      (n + 1 : ℕ) * Real.sqrt A * (Cp / C) ^ (p / 2) := by
  let B : Set V := {x | N (x - o) ≤ C * r}
  let X := fun ω : Config V => ((cluster ω o).encard : ℝ≥0∞)
  let Y := fun ω : Config V => ((cluster ω o ∩ B).encard : ℝ≥0∞)
  let D := fun ω : Config V => ((cluster ω o \ B).encard : ℝ≥0∞)
  intro M L hχ hM hHigh hRatio
  let I : ℝ≥0∞ := M (n + 1)
  let J : ℝ≥0∞ := ∫⁻ ω, Y ω ^ (n + 1) ∂law ρ
  have hX : Measurable X :=
    (measurable_of_countable (fun k : ℕ∞ => (k : ℝ≥0∞))).comp (measurable_encard_cluster o)
  have hY : Measurable Y := measurable_encard_cluster_inter o B
  have hD : Measurable D := measurable_encard_cluster_inter o Bᶜ
  have split (ω : Config V) : X ω = Y ω + D ω := by
    have hc := Set.encard_union_eq (s := cluster ω o ∩ B) (t := cluster ω o \ B)
      (Set.disjoint_left.2 fun x hx hD => hD.2 hx.2)
    rw [Set.inter_union_sdiff] at hc
    change ((cluster ω o).encard : ℝ≥0∞) =
      ((cluster ω o ∩ B).encard : ℝ≥0∞) + ((cluster ω o \ B).encard : ℝ≥0∞)
    rw [hc, ENat.toENNReal_add]
  have hJI : J ≤ I := by
    refine lintegral_mono fun ω => ?_
    change Y ω ^ (n + 1) ≤ X ω ^ (n + 1)
    gcongr
    rw [split]
    exact le_self_add
  have hIone : 1 ≤ I := one_le_lintegral_cluster_encard_pow ρ o _
  have hIpos : 0 < I.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hIone)) hM.ne
  have hJfin : J ≠ ⊤ := ne_top_of_le_ne_top hM.ne hJI
  have hout := lintegral_encard_diff_ball_le ρ o hp hr hC hCp hspatial
  have hratio : (M (2 * n + 1)).toReal * (chi ρ o).toReal / I.toReal ^ 2 ≤ A := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hfirst : M 1 = chi ρ o := by simp only [M, pow_one, chi]
      change (M 1).toReal * (chi ρ o).toReal / (M 1).toReal ^ 2 ≤ A
      rw [hfirst, hA₀ rfl, ← pow_two]
      exact div_self_le_one (a := (chi ρ o).toReal ^ 2)
    · exact hRatio hn
  have hA : 0 ≤ A := le_trans (by positivity) hratio
  have hquot : M (2 * n + 1) * chi ρ o ≤ ENNReal.ofReal A * I ^ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hHigh.ne hχ.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hM.ne))).1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, ENNReal.toReal_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hIpos)).1 hratio
  have hbase : 0 ≤ Cp / C := div_nonneg hCp hC.le
  have hprod : M (2 * n + 1) * (∫⁻ ω, D ω ∂law ρ) ≤
      (ENNReal.ofReal A * ENNReal.ofReal ((Cp / C) ^ p)) * I ^ 2 := calc
    _ ≤ M (2 * n + 1) * (ENNReal.ofReal ((Cp / C) ^ p) * chi ρ o) := by
      gcongr
    _ = (M (2 * n + 1) * chi ρ o) * ENNReal.ofReal ((Cp / C) ^ p) := by ac_rfl
    _ ≤ (ENNReal.ofReal A * I ^ 2) * ENNReal.ofReal ((Cp / C) ^ p) := by gcongr
    _ = _ := by ac_rfl
  let Bnd : ℝ := (n + 1 : ℕ) * Real.sqrt A * (Cp / C) ^ (p / 2)
  have hBnd : 0 ≤ Bnd := by dsimp [Bnd]; positivity
  have hsimp :
      ((n + 1 : ℕ) : ℝ≥0∞) *
        ((ENNReal.ofReal A * ENNReal.ofReal ((Cp / C) ^ p)) * I ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal Bnd * I := by
    have hsq : (I ^ 2) ^ (1 / 2 : ℝ) = I := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    have hcoef : ENNReal.ofReal A ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt A) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hA (by norm_num)]
    have hcut : ENNReal.ofReal ((Cp / C) ^ p) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((Cp / C) ^ (p / 2)) := by
      rw [div_eq_mul_one_div p, Real.rpow_mul hbase,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hbase _) (by norm_num)]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ (1 / 2 : ℝ) by norm_num),
      hsq, hcoef, hcut]
    dsimp [Bnd]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
    ac_rfl
  have hsum : I ≤ J + ENNReal.ofReal Bnd * I := by
    rw [← hsimp]
    refine (lintegral_pow_succ_le_add_moment_loss (law ρ) hX hY hD split n).trans ?_
    gcongr
  have hir := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hJfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne⟩) hsum
  rw [ENNReal.toReal_add hJfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hBnd] at hir
  change 0 ≤ (I.toReal - J.toReal) / I.toReal ∧ (I.toReal - J.toReal) / I.toReal ≤ Bnd
  exact ⟨div_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hM.ne hJI)) hIpos.le,
    (div_le_iff₀ hIpos).2 (by linarith)⟩

/-- For each tolerance, one radius multiplier localizes the first four moments
simultaneously at all cutoffs `r ≥ 1`. The constants `A i` index moment orders
`i+1`, with `A 0 = 1` and no ratio assumption needed for order one. -/
theorem exists_cluster_moments_le_mul_ball_of_moment_ratios
    [AddGroup V] [Countable V] (ρ : ℝ → Sym2 V → unitInterval) (o : V) {N : V → ℝ}
    {p Cp ε : ℝ} (hp : 0 < p) (hCp : 0 ≤ Cp) (hε : 0 < ε) (A : Fin 4 → ℝ)
    (hA₀ : A 0 = 1)
    (hspatial : ∀ r, 1 ≤ r → spatialMoment (ρ r) o (fun z => ENNReal.ofReal (N z ^ p)) ≤
      ENNReal.ofReal ((Cp * r) ^ p) * chi (ρ r) o) :
    let M := fun (r : ℝ) (j : ℕ) =>
      ∫⁻ ω, ((cluster ω o).encard : ℝ≥0∞) ^ j ∂law (ρ r)
    (∀ r, 1 ≤ r → ∀ j ≤ 7, M r j < ⊤) →
    (∀ r, 1 ≤ r → ∀ i : Fin 4, i ≠ 0 →
      (M r (2 * (i : ℕ) + 1)).toReal * (chi (ρ r) o).toReal /
        (M r ((i : ℕ) + 1)).toReal ^ 2 ≤ A i) →
    ∃ C : ℝ, 0 < C ∧ ∀ r, 1 ≤ r → ∀ i : Fin 4,
      M r ((i : ℕ) + 1) ≤ ENNReal.ofReal (1 + ε) *
        ∫⁻ ω, ((cluster ω o ∩ {x | N (x - o) ≤ C * r}).encard : ℝ≥0∞) ^
          ((i : ℕ) + 1) ∂law (ρ r) := by
  intro M hfin hratio
  let K : ℝ := 4 * (1 + ∑ i : Fin 4, Real.sqrt (A i))
  have hK : 0 < K := by dsimp [K]; positivity
  have hKbound (i : Fin 4) : ((i : ℕ) + 1 : ℕ) * Real.sqrt (A i) ≤ K := by
    have hi : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast i.isLt
    have hs : Real.sqrt (A i) ≤ ∑ j : Fin 4, Real.sqrt (A j) :=
      Finset.single_le_sum (f := fun j => Real.sqrt (A j)) (fun j _ => Real.sqrt_nonneg (A j))
        (Finset.mem_univ i)
    dsimp [K]
    gcongr
    linarith
  let δ := ε / (1 + ε)
  have hδε : 0 < 1 + ε := by positivity
  have hδ : 0 < δ := div_pos hε hδε
  let β := δ / K
  have hβ : 0 < β := div_pos hδ hK
  let C := (Cp + 1) / β ^ (p / 2)⁻¹
  have hpow : 0 < β ^ (p / 2)⁻¹ := Real.rpow_pos_of_pos hβ _
  have hC : 0 < C := div_pos (by linarith) hpow
  have hsmall : (Cp / C) ^ (p / 2) ≤ β := by
    have hbase : Cp / C ≤ β ^ (p / 2)⁻¹ := by
      change Cp / ((Cp + 1) / β ^ (p / 2)⁻¹) ≤ β ^ (p / 2)⁻¹
      rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [hpow.le]
    calc
      _ ≤ (β ^ (p / 2)⁻¹) ^ (p / 2) :=
        Real.rpow_le_rpow (div_nonneg hCp hC.le) hbase (by positivity)
      _ = β := by rw [← Real.rpow_mul hβ.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  refine ⟨C, hC, fun r hr i => ?_⟩
  have hfirst : M r 1 = chi (ρ r) o := by simp only [M, pow_one, chi]
  have hi : (i : ℕ) < 4 := i.isLt
  have hm := hfin r hr _ (show (i : ℕ) + 1 ≤ 7 by omega)
  have hlarge := hfin r hr _ (show 2 * (i : ℕ) + 1 ≤ 7 by omega)
  have hchi : chi (ρ r) o < ⊤ := hfirst ▸ hfin r hr 1 (by decide)
  let I := M r ((i : ℕ) + 1)
  let J := ∫⁻ ω, ((cluster ω o ∩ {x | N (x - o) ≤ C * r}).encard : ℝ≥0∞) ^
    ((i : ℕ) + 1) ∂law (ρ r)
  have hJI : J ≤ I := by
    refine lintegral_mono fun ω => ?_
    exact pow_le_pow_left₀ zero_le (ENat.toENNReal_le.2 (Set.encard_mono inter_subset_left)) _
  have hJfin : J ≠ ⊤ := ne_top_of_le_ne_top hm.ne hJI
  have hIone : 1 ≤ I := one_le_lintegral_cluster_encard_pow (ρ r) o _
  have hIpos := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hIone)) hm.ne
  have hi₀ (h : (i : ℕ) = 0) : A i = 1 := (Fin.ext h : i = 0).symm ▸ hA₀
  have hLoss := (cluster_moment_relative_ball_loss (ρ r) o hp hCp (by linarith) hC (i : ℕ)
    hi₀ (hspatial r hr) hchi hm hlarge
    (fun h => hratio r hr i (fun e => h (congrArg Fin.val e)))).2
  change (I.toReal - J.toReal) / I.toReal ≤ _ at hLoss
  have hFactor : ((i : ℕ) + 1 : ℕ) * Real.sqrt (A i) * (Cp / C) ^ (p / 2) ≤ δ := calc
    _ ≤ K * β := mul_le_mul (hKbound i) hsmall (by positivity) hK.le
    _ = δ := by dsimp [β]; field_simp
  have hKey := (div_le_iff₀ hIpos).1 (hLoss.trans hFactor)
  have hEq : (1 + ε) * (1 - δ) = 1 := by dsimp [δ]; field_simp; ring
  have hscaled := mul_le_mul_of_nonneg_left hKey hδε.le
  have hreal : I.toReal ≤ (1 + ε) * J.toReal := by nlinarith
  exact (ENNReal.toReal_le_toReal hm.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin)).1
    (by simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδε.le] using hreal)

end PercLib.Percolation.Bond
