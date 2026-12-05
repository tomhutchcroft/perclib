/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import PercLib.Models.CompoundedLattice

/-! # Compound laws with the origin included in lattice sampling

## Main results

* `summable_compactSupport_lattice_sample` shows that compact support gives finitely many samples.
* `all_lattice_compound_mass_eq_one` normalizes the step law and the mixture.
* `eventually_pos_lattice_sample_sum` obtains positivity from a Riemann integral of one.
* `cube_compound_laws_mass_and_support` gives the cube normalization and support properties.
-/

@[expose] public section

open scoped ENNReal BigOperators Topology
open Set Filter MeasureTheory BoxIntegral

namespace PercLib

variable {d : ℕ}

/-- Compact support gives only finitely many nonzero samples at every positive scale. -/
theorem finite_support_lattice_sample {h : (Fin d → ℝ) → ℝ} (hh : HasCompactSupport h)
    {L : ℝ} (hL : 0 < L) :
    (Function.support fun x : Fin d → ℤ => h (fun i => (x i : ℝ) / L)).Finite := by
  classical
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hh.isBounded
  let N : ℤ := ⌈R * L⌉
  let B := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-N) N)
  refine B.finite_toSet.subset fun x hx => ?_
  change h (fun i => (x i : ℝ) / L) ≠ 0 at hx
  have hb := hR _ (subset_tsupport h hx)
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  have hi := (norm_le_pi_norm (fun i => (x i : ℝ) / L) i).trans hb
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hL, div_le_iff₀ hL] at hi
  have hi' := hi.trans (Int.le_ceil (R * L))
  exact_mod_cast hi'

theorem summable_compactSupport_lattice_sample {h : (Fin d → ℝ) → ℝ}
    (hh : HasCompactSupport h) {L : ℝ} (hL : 0 < L) :
    Summable fun x : Fin d → ℤ => h (fun i => (x i : ℝ) / L) := by
  classical
  let S := (finite_support_lattice_sample hh hL).toFinset
  refine summable_of_ne_finset_zero (s := S) fun x hx => ?_
  by_contra hne
  apply hx
  dsimp only [S]
  rwa [Set.Finite.mem_toFinset]

/-- Include every lattice point in the sampling sum. The zeta coefficient starts
at integer one, indexed by `t + 1`, and normalizes the mixture of convolution powers. -/
theorem all_lattice_compound_mass_eq_one {h : (Fin d → ℝ) → ℝ}
    (hh : HasCompactSupport h) (h₀ : ∀ u, 0 ≤ h u) {L α : ℝ} (hL : 0 < L)
    (hα : 0 < α) (hH : 0 < ∑' x : Fin d → ℤ, h (fun i => (x i : ℝ) / L)) :
    let w := fun x : Fin d → ℤ => h (fun i => (x i : ℝ) / L)
    let U := fun x => ENNReal.ofReal (w x / ∑' y, w y)
    let Z := ∑' t : ℕ, ((t : ℝ) + 1) ^ (-(1 + α / 2))
    let T := fun t : ℕ => ENNReal.ofReal (((t : ℝ) + 1) ^ (-(1 + α / 2)) / Z)
    let P : ℕ → (Fin d → ℤ) → ℝ≥0∞ := Nat.rec (fun z : Fin d → ℤ => if z = 0 then (1 : ℝ≥0∞) else 0)
      (fun _ v z => ∑' y, v y * U (z - y))
    (∑' x, U x) = 1 ∧ (∑' x, ∑' t, T t * P (t + 1) x) = 1 := by
  intro w U Z T P
  have hw : Summable w := summable_compactSupport_lattice_sample hh hL
  have hU : (∑' x, U x) = 1 := by
    change (∑' x, ENNReal.ofReal (w x / ∑' y, w y)) = 1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (h₀ _) hH.le) (hw.div_const _),
      tsum_div_const, div_self hH.ne', ENNReal.ofReal_one]
  have hzs := summable_add_one_rpow_neg hα
  have hZ : 0 < Z := hzs.tsum_pos (fun _ => by positivity) 0 (by positivity)
  have hT : (∑' t, T t) = 1 := by
    change (∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + 1) ^ (-(1 + α / 2)) / Z)) = 1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hzs.div_const Z),
      tsum_div_const, show (∑' t : ℕ, ((t : ℝ) + 1) ^ (-(1 + α / 2))) = Z from rfl,
      div_self hZ.ne', ENNReal.ofReal_one]
  refine ⟨hU, ?_⟩
  have hm := tsum_tsum_mul_convPow_add T (fun t => t + 1) U
  change (∑' x, ∑' t, T t * P (t + 1) x) = _ at hm
  rw [hm]
  simp [hU, hT]

/-- For a box with integral vertices, use fine uniform partitions and choose each tag
from the lattice with mesh `1/L`. The tags are allowed at the boundary of their cell.
A Riemann integral of one then forces a positive sample for every sufficiently large
real scale, since the tagged sum cannot be zero. -/
theorem eventually_pos_lattice_sample_sum {h : (Fin d → ℝ) → ℝ} (hh : HasCompactSupport h)
    (h₀ : ∀ u, 0 ≤ h u) (B : Box (Fin d)) (hB : hasIntegralVertices B)
    (hR : HasIntegral B IntegrationParams.Riemann h
      ((volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul) 1) :
    ∀ᶠ L : ℝ in atTop, 0 < ∑' x : Fin d → ℤ, h (fun i => (x i : ℝ) / L) := by
  classical
  obtain ⟨r, hr₁, hr₂⟩ := hasIntegral_iff.mp hR (1 / 2) (by norm_num)
  let R := (r 0 0 : ℝ)
  have hR0 : 0 < R := (r 0 0).prop
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 R⁻¹)
  have hn₀ : 0 < n := by exact_mod_cast (lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn))
  let : NeZero n := ⟨Nat.ne_of_gt hn₀⟩
  have hnR : 1 / (n : ℝ) ≤ R := by
    rw [one_div, inv_le_comm₀ (by exact_mod_cast hn₀) hR0]
    exact (le_max_right _ _).trans hn.le
  filter_upwards [eventually_ge_atTop (n : ℝ)] with L hL
  have hL0 : 0 < L := (by exact_mod_cast hn₀ : (0 : ℝ) < n).trans_le hL
  let π₀ := unitPartition.prepartition n B
  let sample (I : Box (Fin d)) (i : Fin d) : ℤ := ⌊L * I.upper i⌋
  let tag (I : Box (Fin d)) (i : Fin d) : ℝ := (sample I i : ℝ) / L
  have htag (I : Box (Fin d)) (hI : I ∈ π₀) : tag I ∈ Box.Icc I := by
    obtain ⟨z, _, rfl⟩ := unitPartition.mem_prepartition_iff.mp hI
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hw := unitPartition.box.upper_sub_lower n z i
      have hw' : (1 : ℝ) ≤ L * ((unitPartition.box n z).upper i -
          (unitPartition.box n z).lower i) := by
        rw [hw, mul_one_div, le_div_iff₀ (by exact_mod_cast hn₀)]
        simpa using hL
      rw [show tag (unitPartition.box n z) i = (⌊L * (unitPartition.box n z).upper i⌋ : ℤ) /
        L from rfl, le_div_iff₀ hL0]
      have hfloor := Int.lt_floor_add_one (L * (unitPartition.box n z).upper i)
      nlinarith
    · change (⌊L * (unitPartition.box n z).upper i⌋ : ℤ) / L ≤ _
      have hf := Int.floor_le (L * (unitPartition.box n z).upper i)
      exact (div_le_iff₀ hL0).mpr (hf.trans_eq (mul_comm _ _))
  let π : TaggedPrepartition B :=
    { π₀.toPrepartition with
      tag := fun I => if I ∈ π₀ then tag I else π₀.tag I
      tag_mem_Icc := fun I => by
        split_ifs with hI
        · have hIB := Box.le_iff_bounds.mp (π₀.le_of_mem hI)
          exact Icc_subset_Icc hIB.1 hIB.2 (htag I hI)
        · exact π₀.tag_mem_Icc I }
  have hp (I : Box (Fin d)) (hI : I ∈ π) : π.tag I = tag I := by
    dsimp only [π]
    exact ite_eq_left (show I ∈ π₀ from hI)
  have hH : π.IsHenstock := by
    intro I hI
    rw [hp I hI]
    exact htag I hI
  have hsub : π.IsSubordinate (r 0) := by
    rw [show r 0 = fun _ => r 0 0 from funext_iff.mpr (hr₁ 0 rfl)]
    intro I hI x hx
    obtain ⟨z, _, rfl⟩ := unitPartition.mem_prepartition_iff.mp (show I ∈ π₀ from hI)
    exact (Metric.dist_le_diam_of_mem (Box.isBounded_Icc _) hx (hH _ hI)).trans
      ((unitPartition.diam_boxIcc n _).trans hnR)
  have hπ : π.IsPartition := unitPartition.prepartition_isPartition n hB
  have hbase : IntegrationParams.Riemann.MemBaseSet B 0 (r 0) π := by
    refine ⟨hsub, fun _ => hH, ?_, ?_⟩
    · simp [IntegrationParams.Riemann]
    · simp [IntegrationParams.Riemann]
  have happ := hr₂ 0 π hbase hπ
  have hs : Summable (fun x : Fin d → ℤ => h (fun i => (x i : ℝ) / L)) :=
    summable_compactSupport_lattice_sample hh hL0
  by_contra hneg
  have hz (x : Fin d → ℤ) : h (fun i => (x i : ℝ) / L) = 0 :=
    le_antisymm (le_of_not_gt fun hx => hneg (hs.tsum_pos (fun _ => h₀ _) x hx)) (h₀ _)
  have hsum : integralSum h ((volume : Measure (Fin d → ℝ)).toBoxAdditive.toSMul) π = 0 := by
    unfold integralSum
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [hp I hI, show h (tag I) = 0 from hz (sample I), map_zero]
  rw [hsum] at happ
  norm_num [Real.dist_eq] at happ

private theorem compound_support {d : ℕ} (hd : 1 ≤ d) (U : (Fin d → ℤ) → ℝ≥0∞)
    (hU : ∀ z, U (-z) = U z) (hstep : ∀ i : Fin d, 0 < U (Pi.single i 1))
    (T : ℕ → ℝ≥0∞) (hT₁ : 0 < T 0) (hT₂ : 0 < T 1) :
    let pow : ((Fin d → ℤ) → ℝ≥0∞) → ℕ → (Fin d → ℤ) → ℝ≥0∞ := fun p =>
      Nat.rec (fun z => if z = 0 then (1 : ℝ≥0∞) else 0)
        (fun _ v z => ∑' y, v y * p (z - y))
    let D := fun z => ∑' t, T t * pow U (t + 1) z
    (∀ z, D (-z) = D z) ∧ (∃ z ≠ 0, 0 < D z) ∧
      (∀ z, ∃ n : ℕ, 0 < n ∧ 0 < pow D n z) ∧ 0 < D 0 := by
  classical
  intro pow D
  have hp₁ (p : (Fin d → ℤ) → ℝ≥0∞) (z : Fin d → ℤ) : pow p 1 z = p z := by
    change (∑' y, (if y = 0 then (1 : ℝ≥0∞) else 0) * p (z - y)) = _
    rw [tsum_eq_single 0]
    · simp
    · intro y hy
      simp [hy]
  have hsym (n : ℕ) (z : Fin d → ℤ) : pow U n (-z) = pow U n z := by
    induction n generalizing z with
    | zero => change (if -z = 0 then (1 : ℝ≥0∞) else 0) = (if z = 0 then 1 else 0); simp
    | succ n ih =>
      change (∑' y, pow U n y * U (-z - y)) = ∑' y, pow U n y * U (z - y)
      rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq (fun y => pow U n y * U (-z - y))]
      exact tsum_congr fun y => by
        change pow U n (-y) * U (-z - -y) = _
        rw [ih y, show -z - -y = -(z - y) by abel, hU]
  have hD (z : Fin d → ℤ) : D (-z) = D z :=
    tsum_congr fun t => congrArg (T t * ·) (hsym (t + 1) z)
  have hDstep (i : Fin d) : 0 < D (Pi.single i 1) := by
    have hp : 0 < pow U 1 (Pi.single i 1) := by rw [hp₁]; exact hstep i
    refine (ENNReal.mul_pos hT₁.ne' hp.ne').trans_le ?_
    exact le_tsum (fun t => T t * pow U (t + 1) (Pi.single i 1)) 0
  let i : Fin d := ⟨0, by omega⟩
  let e : Fin d → ℤ := Pi.single i 1
  have he : e ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [e] at hi
  have htwo : 0 < pow U 2 0 := by
    change 0 < ∑' y, pow U 1 y * U (0 - y)
    refine (show 0 < pow U 1 e * U (0 - e) by
      rw [hp₁, zero_sub, hU]
      exact ENNReal.mul_pos (hstep i).ne' (hstep i).ne').trans_le
      (le_tsum (fun y => pow U 1 y * U (0 - y)) e)
  have hzero : 0 < D 0 :=
    (ENNReal.mul_pos hT₂.ne' htwo.ne').trans_le (le_tsum (fun t => T t * pow U (t + 1) 0) 1)
  refine ⟨hD, ⟨e, he, hDstep i⟩, ?_, hzero⟩
  let R (z : Fin d → ℤ) := ∃ n : ℕ, 0 < n ∧ 0 < pow D n z
  have hR0 : R 0 := ⟨1, by decide, by rwa [hp₁]⟩
  have hRstep {u v : Fin d → ℤ} (hu : R u) (hv : 0 < D v) : R (u + v) := by
    obtain ⟨n, _, hn⟩ := hu
    refine ⟨n + 1, by omega, ?_⟩
    change 0 < ∑' y, pow D n y * D (u + v - y)
    refine (show 0 < pow D n u * D (u + v - u) by
      rw [add_sub_cancel_left]; exact ENNReal.mul_pos hn.ne' hv.ne').trans_le
      (le_tsum (fun y => pow D n y * D (u + v - y)) u)
  have hRi (i : Fin d) (u : Fin d → ℤ) (hu : R u) (s : ℤ) :
      R (u + Pi.single i s) := by
    induction s using Int.induction_on with
    | zero => simpa using hu
    | succ n ih =>
      simpa only [Pi.single_add, ← add_assoc] using hRstep ih (hDstep i)
    | pred n ih =>
      have hh : 0 < D (Pi.single i (-1)) := by
        rw [Pi.single_neg, hD]; exact hDstep i
      simpa only [sub_eq_add_neg, Pi.single_add, ← add_assoc] using hRstep ih hh
  intro z
  have hFinset (s : Finset (Fin d)) : R (∑ i ∈ s, Pi.single i (z i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hR0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm]
      exact hRi a _ ih (z a)
  simpa only [Finset.univ_sum_single] using hFinset Finset.univ

/-- Sampling the cubical density at lattice mesh `1/L` gives the indicator
of the integer cube, multiplied by its density. -/
theorem cube_density_lattice_sample_eq (x : Fin d → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    (if ‖(fun i => (x i : ℝ) / L : Fin d → ℝ)‖ ≤ 1 then ((2 : ℝ)⁻¹) ^ d else 0) =
      if ∀ i, |x i| ≤ (L : ℤ) then ((2 : ℝ)⁻¹) ^ d else 0 := by
  simp only [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  have hpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hcond (i : Fin d) : ‖(x i : ℝ) / L‖ ≤ 1 ↔ |x i| ≤ (L : ℤ) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact_mod_cast Iff.rfl
  simp only [hcond]

/-- Both cube mixtures have mass one, are symmetric and nondegenerate, reach every
displacement with positive probability in some positive convolution power, and
have positive mass at zero. The punctured mixture uses a two-step return. -/
theorem cube_compound_laws_mass_and_support {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    {α : ℝ} (hα : 0 < α) :
    let w := fun x : Fin d → ℤ => if ∀ i, |x i| ≤ (L : ℤ) then ((2 : ℝ)⁻¹) ^ d else 0
    let w' := fun x => if x = 0 then 0 else w x
    let U := fun x => ENNReal.ofReal (w x / ∑' z, w z)
    let U' := fun x => ENNReal.ofReal (w' x / ∑' z, w' z)
    let Z := ∑' t : ℕ, ((t : ℝ) + 1) ^ (-(1 + α / 2))
    let T := fun t : ℕ => ENNReal.ofReal (((t : ℝ) + 1) ^ (-(1 + α / 2)) / Z)
    let pow : ((Fin d → ℤ) → ℝ≥0∞) → ℕ → (Fin d → ℤ) → ℝ≥0∞ := fun p =>
      Nat.rec (fun z => if z = 0 then (1 : ℝ≥0∞) else 0)
        (fun _ v z => ∑' y, v y * p (z - y))
    let D := fun p z => ∑' t, T t * pow p (t + 1) z
    ∀ p ∈ ({U, U'} : Set ((Fin d → ℤ) → ℝ≥0∞)),
      (∑' z, D p z) = 1 ∧ (∀ z, D p (-z) = D p z) ∧
      (∃ z ≠ 0, 0 < D p z) ∧ (∀ z, ∃ n : ℕ, 0 < n ∧ 0 < pow (D p) n z) ∧ 0 < D p 0 := by
  classical
  intro w w' U U' Z T pow D
  let B := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) L)
  have hB (x : Fin d → ℤ) : x ∈ B ↔ ∀ i, |x i| ≤ (L : ℤ) := by
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  have h₀ (x : Fin d → ℤ) : 0 ≤ w x := by dsimp [w]; split_ifs <;> positivity
  have h₀' (x : Fin d → ℤ) : 0 ≤ w' x := by
    dsimp only [w']; split_ifs
    · exact le_rfl
    · exact h₀ x
  have hw : Summable w := summable_of_ne_finset_zero (s := B) fun x hx =>
    ite_eq_right (fun hx' => hx ((hB x).2 hx'))
  have hw' : Summable w' := hw.of_nonneg_of_le h₀' fun x => by
    dsimp only [w']; split_ifs
    · exact h₀ x
    · exact le_rfl
  have hb (i : Fin d) : 0 < w (Pi.single i 1) := by
    have hcoord : ∀ j, |(Pi.single i 1 : Fin d → ℤ) j| ≤ (L : ℤ) := by
      intro j
      by_cases hij : j = i
      · subst j; simpa using hL
      · simp [Pi.single_eq_of_ne hij]
    dsimp only [w]
    rw [ite_eq_left hcoord]
    positivity
  have hb' (i : Fin d) : 0 < w' (Pi.single i 1) := by
    have hne : (Pi.single i 1 : Fin d → ℤ) ≠ 0 := by
      intro h
      simpa using congrFun h i
    dsimp only [w']
    rw [ite_eq_right hne]
    exact hb i
  let i : Fin d := ⟨0, by omega⟩
  have hsum : 0 < ∑' x, w x := hw.tsum_pos h₀ (Pi.single i 1) (hb i)
  have hsum' : 0 < ∑' x, w' x := hw'.tsum_pos h₀' (Pi.single i 1) (hb' i)
  have hn (x : Fin d → ℤ) : w (-x) = w x := by
    simp [w, Pi.neg_apply, abs_neg]
  have hn' (x : Fin d → ℤ) : w' (-x) = w' x := by simp [w', hn]
  have hzp : 0 < Z := (summable_add_one_rpow_neg hα).tsum_pos (fun _ => by positivity) 0
    (by positivity)
  have hT (t : ℕ) : 0 < T t := ENNReal.ofReal_pos.mpr (div_pos (by positivity) hzp)
  have hu : (∑' x, U x) = 1 := by
    change (∑' x, ENNReal.ofReal (w x / ∑' z, w z)) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => div_nonneg (h₀ x) hsum.le) (hw.div_const _),
      tsum_div_const, div_self hsum.ne', ENNReal.ofReal_one]
  have hmass : (∑' x, D U x) = 1 := by
    have hh := tsum_tsum_mul_convPow_add T (fun t => t + 1) U
    change (∑' x, D U x) = _ at hh
    rw [hh, hu]
    simp only [one_pow, mul_one]
    change (∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + 1) ^ (-(1 + α / 2)) / Z)) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_add_one_rpow_neg hα).div_const _), tsum_div_const,
      show (∑' t : ℕ, ((t : ℝ) + 1) ^ (-(1 + α / 2))) = Z from rfl, div_self hzp.ne',
      ENNReal.ofReal_one]
  have hmass' : (∑' x, D U' x) = 1 :=
    compoundedLattice_mass_eq_one w h₀ hw hsum' hα
  intro p hp
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨hmass, compound_support hd U (fun z => by simp [U, hn])
      (fun i => ENNReal.ofReal_pos.mpr (div_pos (hb i) hsum)) T (hT 0) (hT 1)⟩
  · exact ⟨hmass', compound_support hd U' (fun z => by simp [U', hn'])
      (fun i => ENNReal.ofReal_pos.mpr (div_pos (hb' i) hsum')) T (hT 0) (hT 1)⟩

end PercLib
