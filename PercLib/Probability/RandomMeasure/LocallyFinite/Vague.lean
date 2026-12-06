/-
Copyright (c) 2026 The PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from PaperLib/Probability/RandomMeasure/VagueConvergence.lean at
642cfe616ff9cac7357068d0bb3f4043ef4a7be6 (Apache-2.0).
-/
module

public import PercLib.Probability.RandomMeasure.LocallyFinite.Defs
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.MeasureTheory.Measure.Vague
public import TauCeti.MeasureTheory.Measure.Measurability
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Metrization and measurable structure of locally finite measures

This module constructs a countable family of compactly supported continuous tests that determines
the vague topology on locally compact second-countable Hausdorff spaces.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal

namespace PercLib.Probability.RandomMeasure
namespace LocallyFiniteMeasure

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [LocallyCompactSpace X] in
private lemma integral_abs_sub_le_of_tsupport_subset {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) {f g : C_c(X, ℝ)} {ε : ℝ}
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) (hfg : ∀ x, |f x - g x| ≤ ε) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ε * μ.real K := by
  rw [← integral_sub f.integrable g.integrable]
  calc |∫ x, (f x - g x) ∂μ|
      ≤ ∫ x, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, K.indicator (fun _ ↦ ε) x ∂μ := by
        refine integral_mono (f.integrable.sub g.integrable).norm
          ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
            hK.isClosed.measurableSet) fun x ↦ ?_
        by_cases hx : x ∈ K
        · simp [hx, hfg x]
        · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf hm)
          have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hg hm)
          simp [hx, hf0, hg0]
    _ = ε * μ.real K := by
        rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

omit [SecondCountableTopology X] [LocallyCompactSpace X] in
private lemma measureReal_le_integral_of_eqOn_one {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) {χ : C_c(X, ℝ)} (hχ0 : ∀ x, 0 ≤ χ x)
    (hχ1 : Set.EqOn χ 1 K) : μ.real K ≤ ∫ x, χ x ∂μ := by
  have hind : μ.real K = ∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind]
  refine integral_mono
    ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
      hK.isClosed.measurableSet) χ.integrable fun x ↦ ?_
  by_cases hx : x ∈ K
  · simp [hx, hχ1 hx]
  · simp [hx, hχ0 x]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_countable_dense_compactlySupported :
    ∃ G : ℕ → ℕ → C_c(X, ℝ),
      (∀ n, (∀ x, 0 ≤ G n 0 x) ∧
        Set.EqOn (G n 0) 1 ((CompactExhaustion.choice X) (n + 1))) ∧
      (∀ n (f : C_c(X, ℝ)), tsupport f ⊆ (CompactExhaustion.choice X) n → ∀ ε > 0, ∃ k,
        tsupport (G n k) ⊆ (CompactExhaustion.choice X) (n + 1) ∧
        ∀ x, |f x - G n k x| ≤ ε) := by
  let K := CompactExhaustion.choice X
  have hcut : ∀ n, ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (K (n + 1)) ∧
      tsupport χ ⊆ interior (K (n + 2)) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨g, hg1, hgcomp, hgsupp, hgIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact (n + 1)) isOpen_interior (K.subset_interior_succ (n + 1))
    exact ⟨⟨g, hgcomp⟩, hg1, hgsupp, hgIcc⟩
  choose χ hχ1 hχsupp hχIcc using hcut
  have hcut0 : ∀ n, ∃ ψ : C_c(X, ℝ), Set.EqOn ψ 1 (K n) ∧
      tsupport ψ ⊆ interior (K (n + 1)) ∧ ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨g, hg1, hgcomp, hgsupp, hgIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
    exact ⟨⟨g, hgcomp⟩, hg1, hgsupp, hgIcc⟩
  choose ψ hψ1 hψsupp hψIcc using hcut0
  have hdense : ∀ n, ∃ d : ℕ → C_c(X, ℝ),
      (∀ k, tsupport (d k) ⊆ K (n + 1)) ∧
      ∀ (f : C_c(X, ℝ)), tsupport f ⊆ K n → ∀ ε > 0, ∃ k, ∀ x, |f x - d k x| ≤ ε := fun n ↦ by
    have : CompactSpace ↥(K (n + 1)) := isCompact_iff_compactSpace.mp (K.isCompact (n + 1))
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq C(↥(K (n + 1)), ℝ)
    have hext : ∀ k, ∃ h : C(X, ℝ), ∀ x : ↥(K (n + 1)), h x = u k x := fun k ↦ by
      obtain ⟨h, hh⟩ := (u k).exists_restrict_eq (K.isCompact (n + 1)).isClosed
      exact ⟨h, fun x ↦ by simpa using congrFun (congrArg DFunLike.coe hh) x⟩
    choose h hh using hext
    let d : ℕ → C_c(X, ℝ) := fun k ↦
      ⟨⟨fun x ↦ ψ n x * h k x, (ψ n).continuous.mul (h k).continuous⟩,
        (ψ n).hasCompactSupport.mul_right⟩
    refine ⟨d, fun k ↦ (tsupport_mul_subset_left (f := ⇑(ψ n)) (g := ⇑(h k))).trans
      ((hψsupp n).trans interior_subset), fun f hf ε hε ↦ ?_⟩
    let fK : C(↥(K (n + 1)), ℝ) := f.toContinuousMap.restrict (K (n + 1))
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu fK ε hε
    refine ⟨k, fun x ↦ ?_⟩
    by_cases hx : x ∈ K (n + 1)
    · have hfx : f x = ψ n x * f x := by
        by_cases hxn : x ∈ K n
        · rw [hψ1 n hxn, Pi.one_apply, one_mul]
        · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxn (hf hmem)
          simp [hfz]
      have hdist : |h k x - f x| < ε := by
        have h1 : dist (u k ⟨x, hx⟩) (fK ⟨x, hx⟩) ≤ dist (u k) fK :=
          ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : ↥(K (n + 1)))
        have h2 := h1.trans_lt (by rwa [dist_comm])
        rw [← hh k ⟨x, hx⟩, Real.dist_eq] at h2
        exact h2
      have hsub : f x - d k x = ψ n x * (f x - h k x) := by
        change f x - ψ n x * h k x = ψ n x * (f x - h k x)
        conv_lhs => rw [hfx]
        ring
      calc |f x - d k x| = |ψ n x * (f x - h k x)| := by rw [hsub]
        _ = |ψ n x| * |f x - h k x| := abs_mul _ _
        _ ≤ 1 * ε := by
            rw [abs_of_nonneg (hψIcc n x).1, abs_sub_comm]
            exact mul_le_mul (hψIcc n x).2 hdist.le (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · have hf0 : f x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (K.subset_succ n (hf hmem))
      have hd0 : d k x = 0 := by
        have hψ0 : ψ n x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (interior_subset (hψsupp n hmem))
        simp [d, hψ0]
      simp [hf0, hd0, hε.le]
  choose d hd_supp hd_approx using hdense
  let G : ℕ → ℕ → C_c(X, ℝ) := fun n k ↦ Nat.casesOn k (χ n) (d n)
  refine ⟨G, fun n ↦ ⟨fun x ↦ (hχIcc n x).1, hχ1 n⟩, fun n f hf ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := hd_approx n f hf ε hε
  exact ⟨k + 1, hd_supp n k, hk⟩

/-- The vague space embeds into a countable product of real lines by integration against a
countable family of compactly supported continuous tests. -/
theorem exists_isEmbedding_pi_nat_prod :
    ∃ G : ℕ → ℕ → C_c(X, ℝ),
      IsEmbedding (fun (μ : LocallyFiniteMeasure X) (p : ℕ × ℕ) =>
        ∫ x, G p.1 p.2 x ∂(μ : Measure X)) := by
  obtain ⟨G, hG0, hGapprox⟩ := exists_countable_dense_compactlySupported (X := X)
  let K := CompactExhaustion.choice X
  let Φ : LocallyFiniteMeasure X → (ℕ × ℕ) → ℝ :=
    fun μ p => ∫ x, G p.1 p.2 x ∂(μ : Measure X)
  have hΦ_cont : Continuous Φ := continuous_pi fun p => continuous_integral (G p.1 p.2)
  have hΦ_tendsto : ∀ {ι : Type _} {l : Filter ι} {μs : ι → LocallyFiniteMeasure X}
      {μ : LocallyFiniteMeasure X},
      Tendsto (Φ ∘ μs) l (𝓝 (Φ μ)) → Tendsto μs l (𝓝 μ) := by
    intro ι l μs μ hlim
    rw [tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨n, hfn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
    have hM_nn : 0 ≤ ∫ x, G n 0 x ∂(μ : Measure X) := integral_nonneg (hG0 n).1
    let M : ℝ := (∫ x, G n 0 x ∂(μ : Measure X)) + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := δ / (3 * M)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨k, hGnk, happrox⟩ := hGapprox n f hfn ε hε_pos
    have hχ_ev := Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp hlim) (n, 0)) 1 zero_lt_one
    have hg_ev := Metric.tendsto_nhds.mp ((tendsto_pi_nhds.mp hlim) (n, k)) (δ / 3) (by positivity)
    filter_upwards [hχ_ev, hg_ev] with i hiχ hig
    rw [Real.dist_eq] at hiχ hig ⊢
    dsimp only [Φ, Function.comp_apply] at hiχ hig
    have hμ_mass : (μ : Measure X).real (K (n + 1)) ≤ M := by
      have h1 := measureReal_le_integral_of_eqOn_one (μ := (μ : Measure X))
        (K.isCompact (n + 1)) (hG0 n).1 (hG0 n).2
      dsimp only [M]; linarith
    have hμi_mass : (μs i : Measure X).real (K (n + 1)) ≤ M := by
      have h1 := measureReal_le_integral_of_eqOn_one (μ := (μs i : Measure X))
        (K.isCompact (n + 1)) (hG0 n).1 (hG0 n).2
      have h2 : ∫ x, G n 0 x ∂(μs i : Measure X) < M := by
        dsimp only [M]; linarith [(abs_lt.mp hiχ).2]
      linarith
    have herr_i :
        |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| ≤ ε * M :=
      (integral_abs_sub_le_of_tsupport_subset (μ := (μs i : Measure X))
        (K.isCompact (n + 1)) (hfn.trans (K.subset_succ n)) hGnk happrox).trans
          (mul_le_mul_of_nonneg_left hμi_mass hε_pos.le)
    have herr_0 :
        |∫ x, f x ∂(μ : Measure X) - ∫ x, G n k x ∂(μ : Measure X)| ≤ ε * M :=
      (integral_abs_sub_le_of_tsupport_subset (μ := (μ : Measure X))
        (K.isCompact (n + 1)) (hfn.trans (K.subset_succ n)) hGnk happrox).trans
          (mul_le_mul_of_nonneg_left hμ_mass hε_pos.le)
    have hεM : ε * M = δ / 3 := by dsimp only [ε]; field_simp
    calc |∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)|
        ≤ |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| +
          |∫ x, G n k x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)| := abs_sub_le _ _ _
      _ ≤ |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| +
            (|∫ x, G n k x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μ : Measure X)| +
              |∫ x, G n k x ∂(μ : Measure X) - ∫ x, f x ∂(μ : Measure X)|) := by
            gcongr; exact abs_sub_le _ _ _
      _ = |∫ x, f x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μs i : Measure X)| +
            (|∫ x, G n k x ∂(μs i : Measure X) - ∫ x, G n k x ∂(μ : Measure X)| +
              |∫ x, f x ∂(μ : Measure X) - ∫ x, G n k x ∂(μ : Measure X)|) := by
            rw [abs_sub_comm (∫ x, G n k x ∂(μ : Measure X))]
      _ < δ := by linarith
  have hind : IsInducing Φ := by
    rw [isInducing_iff_nhds]
    intro μ
    refine le_antisymm (hΦ_cont.continuousAt.tendsto.le_comap) ?_
    exact hΦ_tendsto (l := Filter.comap Φ (𝓝 (Φ μ))) (μs := id) (μ := μ) tendsto_comap
  have hinj : Function.Injective Φ := by
    intro μ ν hμν
    refine toMeasure_injective (Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_)
    have hconv : Tendsto (fun _ : LocallyFiniteMeasure X => μ) ⊤ (𝓝 ν) :=
      hΦ_tendsto (by simp [Function.comp_def, hμν])
    have hf : Tendsto (fun _ : LocallyFiniteMeasure X => ∫ x, f x ∂(μ : Measure X)) ⊤
        (𝓝 (∫ x, f x ∂(ν : Measure X))) := (tendsto_iff_forall_integral_tendsto.mp hconv) f
    exact tendsto_nhds_unique
      (f := fun _ : LocallyFiniteMeasure X => ∫ x, f x ∂(μ : Measure X))
      (l := (⊤ : Filter (LocallyFiniteMeasure X))) tendsto_const_nhds hf
  exact ⟨G, ⟨hind, hinj⟩⟩

instance instT2Space : T2Space (LocallyFiniteMeasure X) :=
  let ⟨_, h⟩ := exists_isEmbedding_pi_nat_prod (X := X)
  h.t2Space

instance instSecondCountableTopology : SecondCountableTopology (LocallyFiniteMeasure X) :=
  let ⟨_, h⟩ := exists_isEmbedding_pi_nat_prod (X := X)
  h.secondCountableTopology

instance instMetrizableSpace : MetrizableSpace (LocallyFiniteMeasure X) :=
  let ⟨_, h⟩ := exists_isEmbedding_pi_nat_prod (X := X)
  h.metrizableSpace

noncomputable instance instMeasurableSpace {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] :
    MeasurableSpace (LocallyFiniteMeasure Y) := borel (LocallyFiniteMeasure Y)

instance instBorelSpace {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] :
    BorelSpace (LocallyFiniteMeasure Y) := ⟨rfl⟩
/-- The vague Borel structure is the Giry measurable structure pulled back along the coercion. -/
theorem borel_eq_comap_toMeasure :
    borel (LocallyFiniteMeasure X) =
      MeasurableSpace.comap (toMeasure : LocallyFiniteMeasure X → Measure X) inferInstance := by
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hG⟩ := exists_isEmbedding_pi_nat_prod (X := X)
    let Φ : LocallyFiniteMeasure X → (ℕ × ℕ) → ℝ := fun μ p ↦ ∫ x, G p.1 p.2 x ∂(μ : Measure X)
    have hborel_eq : borel (LocallyFiniteMeasure X) =
        MeasurableSpace.comap Φ (borel ((ℕ × ℕ) → ℝ)) := by
      rw [hG.isInducing.eq_induced, borel_comap]
    rw [hborel_eq, ← BorelSpace.measurable_eq (α := (ℕ × ℕ) → ℝ)]
    refine @Measurable.comap_le _ _ (MeasurableSpace.comap toMeasure inferInstance) _ Φ ?_
    let : MeasurableSpace (LocallyFiniteMeasure X) := MeasurableSpace.comap toMeasure inferInstance
    refine measurable_pi_iff.mpr fun p ↦ ?_
    let f : C_c(X, ℝ) := G p.1 p.2
    have heq : (fun μ : LocallyFiniteMeasure X ↦ ∫ x, f x ∂(μ : Measure X)) =
        fun μ : LocallyFiniteMeasure X ↦
          (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)).toReal -
          (∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X)).toReal :=
      funext fun μ ↦ integral_eq_lintegral_pos_part_sub_lintegral_neg_part f.integrable
    rw [heq]
    have hm_to : @Measurable (LocallyFiniteMeasure X) (Measure X)
        (MeasurableSpace.comap toMeasure inferInstance) _ toMeasure :=
      measurable_iff_comap_le.mpr le_rfl
    have h1 : @Measurable (LocallyFiniteMeasure X) ℝ
        (MeasurableSpace.comap toMeasure inferInstance) _
        (fun μ ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)).toReal) :=
      ((Measure.measurable_lintegral (f.continuous.measurable.ennreal_ofReal)).comp
        hm_to).ennreal_toReal
    have h2 : @Measurable (LocallyFiniteMeasure X) ℝ
        (MeasurableSpace.comap toMeasure inferInstance) _
        (fun μ ↦ (∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X)).toReal) :=
      ((Measure.measurable_lintegral (f.continuous.neg.measurable.ennreal_ofReal)).comp
        hm_to).ennreal_toReal
    exact h1.sub h2
  · refine Measurable.comap_le (f := toMeasure) ?_
    let K := CompactExhaustion.choice X
    have hgen : (inferInstance : MeasurableSpace X) =
        MeasurableSpace.generateFrom {C : Set X | IsCompact C} := by
      rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun C hC ↦
        MeasurableSpace.measurableSet_generateFrom hC.isClosed)
      refine MeasurableSpace.generateFrom_le fun F hF ↦ ?_
      have hF_eq : F = ⋃ n, F ∩ K n := by
        ext x
        simp only [mem_iUnion, mem_inter_iff]
        exact ⟨fun hx ↦ let ⟨n, hn⟩ := K.exists_mem x; ⟨n, hx, hn⟩,
          fun ⟨_, hx, _⟩ ↦ hx⟩
      rw [hF_eq]
      exact MeasurableSet.iUnion fun n ↦
        MeasurableSpace.measurableSet_generateFrom ((K.isCompact n).inter_left hF)
    have hpi : IsPiSystem {C : Set X | IsCompact C} := fun _ hA _ hB _ ↦ hA.inter hB
    refine Measurable.measure_of_isPiSystem_of_iUnion hgen hpi (fun n ↦ K.isCompact n) K.iUnion_eq
      (fun μ n ↦ (K.isCompact n).measure_lt_top.ne) fun C hC ↦ ?_
    obtain ⟨χ, hχ1, hχcomp, -, hχIcc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (subset_univ C)
    let g : ℕ → C_c(X, ℝ) := fun m ↦
      ⟨⟨fun x ↦ χ x * (hC.isClosed.apprSeq m x : ℝ),
          χ.continuous.mul (NNReal.continuous_coe.comp (hC.isClosed.apprSeq m).continuous)⟩,
        HasCompactSupport.mul_right hχcomp⟩
    have hg_nonneg (m : ℕ) (x : X) : 0 ≤ g m x :=
      mul_nonneg (hχIcc x).1 (NNReal.coe_nonneg _)
    have hg_lim (μ : LocallyFiniteMeasure X) :
        Tendsto (fun m ↦ ENNReal.ofReal (∫ x, g m x ∂(μ : Measure X))) atTop
          (𝓝 ((μ : Measure X) C)) := by
      let w : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (χ x)
      have hw : Measurable w := χ.continuous.measurable.ennreal_ofReal
      have hfinite : IsFiniteMeasure ((μ : Measure X).withDensity w) :=
        isFiniteMeasure_withDensity <|
        (lintegral_ofReal_ne_top_iff_integrable χ.continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ (hχIcc x).1)).2
          (χ.continuous.integrable_of_hasCompactSupport hχcomp)
      have hC_eq : (μ : Measure X).withDensity w C = (μ : Measure X) C := by
        rw [withDensity_apply _ hC.isClosed.measurableSet]
        calc ∫⁻ x in C, w x ∂(μ : Measure X)
            = ∫⁻ _ in C, 1 ∂(μ : Measure X) :=
                setLIntegral_congr_fun hC.isClosed.measurableSet fun x hx ↦ by simp [w, hχ1 hx]
          _ = (μ : Measure X) C := by simp
      have hm_eq (m : ℕ) : ENNReal.ofReal (∫ x, g m x ∂(μ : Measure X)) =
          ∫⁻ x, (hC.isClosed.apprSeq m x : ℝ≥0∞) ∂((μ : Measure X).withDensity w) := by
        rw [ofReal_integral_eq_lintegral_ofReal (g m).integrable (ae_of_all _ (hg_nonneg m)),
          lintegral_withDensity_eq_lintegral_mul (μ : Measure X) hw
            (g := fun x ↦ (hC.isClosed.apprSeq m x : ℝ≥0∞))
            (ENNReal.continuous_coe.comp (hC.isClosed.apprSeq m).continuous).measurable]
        refine lintegral_congr fun x ↦ ?_
        simp only [g, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, w,
          Pi.mul_apply, ENNReal.ofReal_mul (hχIcc x).1, ENNReal.ofReal_coe_nnreal]
      simp_rw [hm_eq, ← hC_eq]
      exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hC.isClosed
        ((μ : Measure X).withDensity w)
    have hrw : (fun μ : LocallyFiniteMeasure X ↦ (μ : Measure X) C) =
        fun μ : LocallyFiniteMeasure X ↦
          liminf (fun m ↦ ENNReal.ofReal (∫ x, g m x ∂(μ : Measure X))) atTop :=
      funext fun μ ↦ (hg_lim μ).liminf_eq.symm
    rw [hrw]
    exact Measurable.liminf fun m ↦
      ENNReal.measurable_ofReal.comp (continuous_integral (g m)).measurable

/-- A locally finite measure is measurable as a random measure exactly when its underlying measure
is Giry measurable. -/
theorem measurable_iff_toMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → LocallyFiniteMeasure X} :
    Measurable ξ ↔ Measurable (fun ω ↦ (ξ ω : Measure X)) := by
  refine ⟨fun h ↦ (measurable_iff_comap_le.mpr borel_eq_comap_toMeasure.ge).comp h, ?_⟩
  intro h
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap ξ (borel (LocallyFiniteMeasure X)) ≤ _
  rw [borel_eq_comap_toMeasure, MeasurableSpace.comap_comp]
  exact h.comap_le
end LocallyFiniteMeasure
end PercLib.Probability.RandomMeasure
