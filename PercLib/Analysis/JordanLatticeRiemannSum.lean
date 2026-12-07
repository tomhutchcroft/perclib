/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lattice Riemann sums on Jordan measurable sets

We use the half-open cells given by the coordinatewise floor at scale `R`.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PercLib.Analysis

private theorem floor_cell_eq_pi_Ico {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z} =
      univ.pi (fun i => Ico ((z i : ℝ) / R) (((z i : ℝ) + 1) / R)) := by
  ext u
  simp only [mem_ofPred_eq, funext_iff, Int.floor_eq_iff, mem_univ_pi, mem_Ico]
  apply forall_congr'
  intro i
  rw [div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm (u i) R]

private theorem volume_floor_cell {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    (volume {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z}).toReal = (R ^ n)⁻¹ := by
  rw [floor_cell_eq_pi_Ico hR, Real.volume_pi_Ico_toReal (fun i =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hR.le)]
  calc
    _ = ∏ _ : Fin n, R⁻¹ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← sub_div, add_sub_cancel_left, one_div]
    _ = _ := by simp

private theorem volume_floor_cell_ne_top {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    volume {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z} ≠ ∞ := by
  rw [floor_cell_eq_pi_Ico hR, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

private theorem measurableSet_floor_cell {n : ℕ} {R : ℝ} (hR : 0 < R) (z : Fin n → ℤ) :
    MeasurableSet {u : Fin n → ℝ | (fun i => ⌊R * u i⌋) = z} := by
  rw [floor_cell_eq_pi_Ico hR]
  exact MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)

private theorem norm_floor_sample_sub_le {n : ℕ} {R : ℝ} (hR : 0 < R) (u : Fin n → ℝ) :
    ‖(fun i => (⌊R * u i⌋ : ℤ) / R) - u‖ ≤ R⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hR.le)).mpr
  intro i
  change |(⌊R * u i⌋ : ℤ) / R - u i| ≤ R⁻¹
  have hlo : (⌊R * u i⌋ : ℤ) / R ≤ u i := by
    rw [div_le_iff₀ hR, mul_comm]
    exact Int.floor_le _
  have hhi : u i ≤ (((⌊R * u i⌋ : ℤ) : ℝ) + 1) / R := by
    rw [le_div_iff₀ hR, mul_comm]
    exact (Int.lt_floor_add_one _).le
  rw [add_div, one_div] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith [inv_nonneg.mpr hR.le]⟩

private theorem tendsto_floor_sample {n : ℕ} (u : Fin n → ℝ) :
    Tendsto (fun R : ℝ => fun i => (⌊R * u i⌋ : ℤ) / R) atTop (𝓝 u) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact norm_floor_sample_sub_le hR u

private theorem tendsto_indicator_floor_sample {n : ℕ} {A : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {u : Fin n → ℝ} (hu : u ∉ frontier A) :
    Tendsto (fun R : ℝ => A.indicator g (fun i => (⌊R * u i⌋ : ℤ) / R)) atTop
      (𝓝 (A.indicator g u)) := by
  classical
  rw [frontier] at hu
  by_cases huA : u ∈ A
  · have hui : u ∈ interior A := by
      by_contra h
      exact hu ⟨subset_closure huA, h⟩
    rw [indicator_of_mem huA]
    have hmem := (tendsto_floor_sample u).eventually (mem_interior_iff_mem_nhds.mp hui)
    exact ((hg.tendsto u).comp (tendsto_floor_sample u)).congr'
      (hmem.mono (fun _ h => (indicator_of_mem h g).symm))
  · have huc : u ∉ closure A := fun hc => hu ⟨hc, fun hi => huA (interior_subset hi)⟩
    rw [indicator_of_notMem huA]
    have hmem := (tendsto_floor_sample u).eventually
      (isClosed_closure.isOpen_compl.mem_nhds (show u ∈ (closure A)ᶜ from huc))
    exact tendsto_const_nhds.congr'
      (hmem.mono (fun _ h => (indicator_of_notMem (fun hA => h (subset_closure hA)) g).symm))

private theorem indicator_floor_sample_eq_sum {n : ℕ} {A : Set (Fin n → ℝ)}
    (g : (Fin n → ℝ) → ℝ) {R : ℝ} {F : Finset (Fin n → ℤ)}
    (hF : ∀ z, z ∈ F ↔ (fun i => (z i : ℝ) / R) ∈ A) (u : Fin n → ℝ) :
    A.indicator g (fun i => (⌊R * u i⌋ : ℤ) / R) =
      ∑ z ∈ F, {v : Fin n → ℝ | (fun i => ⌊R * v i⌋) = z}.indicator
        (fun _ => g (fun i => (z i : ℝ) / R)) u := by
  classical
  let k : Fin n → ℤ := fun i => ⌊R * u i⌋
  change A.indicator g (fun i => (k i : ℝ) / R) = _
  by_cases hk : k ∈ F
  · rw [indicator_of_mem ((hF k).mp hk), Finset.sum_eq_single_of_mem k hk]
    · rw [indicator_of_mem (show u ∈ {v : Fin n → ℝ | (fun i => ⌊R * v i⌋) = k} from rfl)]
    · intro z _ hz
      exact indicator_of_notMem (show k ≠ z from Ne.symm hz) _
  · rw [indicator_of_notMem (fun h => hk ((hF k).mpr h))]
    apply Eq.symm
    refine Finset.sum_eq_zero fun z hz => ?_
    exact indicator_of_notMem (show k ≠ z from fun he => hk (he ▸ hz)) _

private theorem integral_indicator_floor_sample {n : ℕ} {A : Set (Fin n → ℝ)}
    (g : (Fin n → ℝ) → ℝ) {R : ℝ} {F : Finset (Fin n → ℤ)} (hR : 0 < R)
    (hF : ∀ z, z ∈ F ↔ (fun i => (z i : ℝ) / R) ∈ A) :
    (∫ u : Fin n → ℝ, A.indicator g (fun i => (⌊R * u i⌋ : ℤ) / R)) =
      (R ^ n)⁻¹ * ∑ z ∈ F, g (fun i => (z i : ℝ) / R) := by
  classical
  simp_rw [indicator_floor_sample_eq_sum g hF]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_indicator (measurableSet_floor_cell hR z), setIntegral_const,
      measureReal_def, volume_floor_cell hR z, smul_eq_mul]
  · intro z _
    exact (integrable_indicator_iff (measurableSet_floor_cell hR z)).mpr
      (integrableOn_const (volume_floor_cell_ne_top hR z))

public section

/-- The weighted grid sums of a continuous function over a bounded set of null frontier
converge to its set integral as the positive real scale tends to infinity. -/
theorem tendsto_jordan_lattice_riemann_sum {n : ℕ} {A : Set (Fin n → ℝ)}
    (hbounded : Bornology.IsBounded A) (hfrontier : volume (frontier A) = 0)
    (hA : NullMeasurableSet A volume) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    (F : ℝ → Finset (Fin n → ℤ))
    (hF : ∀ R > 0, ∀ z, z ∈ F R ↔ (fun i => (z i : ℝ) / R) ∈ A) :
    Tendsto (fun R : ℝ => (R ^ n)⁻¹ * ∑ z ∈ F R, g (fun i => (z i : ℝ) / R))
      atTop (𝓝 (∫ u in A, g u)) := by
  classical
  let f (R : ℝ) (u : Fin n → ℝ) := A.indicator g (fun i => (⌊R * u i⌋ : ℤ) / R)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbounded
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) r).exists_bound_of_continuousOn
    hg.continuousOn
  let C := max M 0
  let K := Metric.closedBall (0 : Fin n → ℝ) (r + 1)
  have hK : Integrable (K.indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hlim : Tendsto (fun R => ∫ u, f R u) atTop (𝓝 (∫ u, A.indicator g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := f)
      (f := A.indicator g) _ ?_ ?_ hK ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      -- The measurable cells give a measurable function even when A is only null measurable.
      have hf : f R = fun u => ∑ z ∈ F R,
          {v : Fin n → ℝ | (fun i => ⌊R * v i⌋) = z}.indicator
            (fun _ => g (fun i => (z i : ℝ) / R)) u :=
        funext (indicator_floor_sample_eq_sum g (hF R hR))
      rw [hf]
      exact (Finset.measurable_sum _ fun z _ =>
        measurable_const.indicator (measurableSet_floor_cell hR z)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hRpos : 0 < R := zero_lt_one.trans_le hR
      apply Eventually.of_forall
      intro u
      let v : Fin n → ℝ := fun i => (⌊R * u i⌋ : ℤ) / R
      change ‖A.indicator g v‖ ≤ K.indicator (fun _ => C) u
      by_cases hv : v ∈ A
      · have hvball := hr hv
        have hvnorm := mem_closedBall_zero_iff.mp hvball
        have hd : ‖v - u‖ ≤ 1 :=
          (norm_floor_sample_sub_le hRpos u).trans ((inv_le_one₀ hRpos).mpr hR)
        -- A nonzero sample can only come from within distance one of A.
        have hu : u ∈ K := mem_closedBall_zero_iff.mpr (calc
          ‖u‖ = ‖(u - v) + v‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - u‖ + ‖v‖ := by rw [norm_sub_rev v u]; exact norm_add_le _ _
          _ ≤ r + 1 := by linarith)
        rw [indicator_of_mem hv, indicator_of_mem hu]
        exact (hM v hvball).trans (le_max_left M 0)
      · rw [indicator_of_notMem hv, norm_zero]
        apply indicator_nonneg
        intro _ _
        exact le_max_right M 0
    · have hboundary : ∀ᵐ u ∂(volume : Measure (Fin n → ℝ)), u ∉ frontier A := by
        rw [ae_iff]
        simpa using hfrontier
      filter_upwards [hboundary] with u hu
      exact tendsto_indicator_floor_sample hg hu
  rw [integral_indicator₀ hA] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact integral_indicator_floor_sample g hR (hF R hR)

/-- The normalized number of grid points in a bounded set of null frontier converges to
its real-valued volume, including when the set is empty or null. -/
theorem tendsto_jordan_lattice_count {n : ℕ} {A : Set (Fin n → ℝ)}
    (hbounded : Bornology.IsBounded A) (hfrontier : volume (frontier A) = 0)
    (hA : NullMeasurableSet A volume) (F : ℝ → Finset (Fin n → ℤ))
    (hF : ∀ R > 0, ∀ z, z ∈ F R ↔ (fun i => (z i : ℝ) / R) ∈ A) :
    Tendsto (fun R : ℝ => (R ^ n)⁻¹ * (F R).card) atTop (𝓝 (volume A).toReal) := by
  simpa [setIntegral_const, measureReal_def] using
    (tendsto_jordan_lattice_riemann_sum hbounded hfrontier hA
      (g := fun _ => (1 : ℝ)) continuous_const F hF)

end

end PercLib.Analysis
