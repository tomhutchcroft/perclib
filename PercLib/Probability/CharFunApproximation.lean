/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.

Adapted from google-deepmind/formal-papers (Apache-2.0), revision
642cfe616ff9cac7357068d0bb3f4043ef4a7be6, file
PaperLib/Probability/CentralLimitTheorem/CharFunApproximation.lean.
-/

module

public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Double-limit approximation in distribution

Characteristic-function error bounds transfer convergence in distribution from
approximating random variables. The inner filter is countably generated for
the distributional results, and the outer filter is nontrivial.

## Main results

* `MeasureTheory.tendsto_charFun_of_doubleLimit` proves convergence at a fixed frequency.
* `MeasureTheory.tendstoInDistribution_of_charFun_approx` uses convergence at every frequency.
* `MeasureTheory.tendstoInDistribution_of_integral_sq_doubleLimit` bounds the approximation
  error by the mean-square discrepancy.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section CharFunPerturbation

private lemma norm_cexp_inner_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y x t : E) :
    ‖Complex.exp (⟪y, t⟫ * Complex.I) - Complex.exp (⟪x, t⟫ * Complex.I)‖ ≤ ‖t‖ * ‖y - x‖ := by
  have hexp : Complex.exp (⟪y, t⟫ * Complex.I) - Complex.exp (⟪x, t⟫ * Complex.I) =
      Complex.exp (⟪x, t⟫ * Complex.I) * (Complex.exp (Complex.I * (⟪y - x, t⟫ : ℝ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    rw [inner_sub_left, Complex.ofReal_sub]
    ring
  rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    (by simpa [Real.norm_eq_abs, mul_comm] using abs_real_inner_le_norm (y - x) t)

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

private lemma charFun_map_sub_eq_integral [IsFiniteMeasure P] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (t : E) :
    charFun (P.map Y) t - charFun (P.map X) t =
      ∫ ω, (Complex.exp (⟪Y ω, t⟫ * Complex.I) - Complex.exp (⟪X ω, t⟫ * Complex.I)) ∂P := by
  have hcont : Continuous fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I) := by fun_prop
  have h_int {Z : Ω → E} (hZ : AEMeasurable Z P) :
      Integrable (fun ω ↦ Complex.exp (⟪Z ω, t⟫ * Complex.I)) P :=
    Integrable.of_bound (hcont.measurable.comp_aemeasurable hZ).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply, charFun_apply, integral_map hY hcont.aestronglyMeasurable,
    integral_map hX hcont.aestronglyMeasurable, ← integral_sub (h_int hY) (h_int hX)]

/-- **$L^1$ characteristic-function stability bound**: on a finite measure space `(Ω, P)`,
`‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ ‖t‖ * ∫ ω, ‖Y ω - X ω‖ ∂P`. -/
theorem norm_charFun_map_sub_le_integral_norm_sub [IsFiniteMeasure P] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hint : Integrable (fun ω ↦ ‖Y ω - X ω‖) P) (t : E) :
    ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ ‖t‖ * ∫ ω, ‖Y ω - X ω‖ ∂P := by
  rw [charFun_map_sub_eq_integral hX hY t]
  exact (norm_integral_le_of_norm_le (hint.const_mul ‖t‖)
    (ae_of_all _ fun ω ↦ norm_cexp_inner_sub_le (Y ω) (X ω) t)).trans_eq (integral_const_mul ‖t‖ _)

/-- **$L^2$ characteristic-function stability bound**: on a probability space `(Ω, P)`,
`‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤ ‖t‖ * Real.sqrt (∫ ω, ‖Y ω - X ω‖ ^ 2 ∂P)`. -/
theorem norm_charFun_map_sub_le_sqrt_integral_sq [IsProbabilityMeasure P] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : MemLp (fun ω ↦ Y ω - X ω) 2 P) (t : E) :
    ‖charFun (P.map Y) t - charFun (P.map X) t‖ ≤
      ‖t‖ * Real.sqrt (∫ ω, ‖Y ω - X ω‖ ^ 2 ∂P) := by
  let g : Ω → ℝ := fun ω ↦ ‖Y ω - X ω‖
  have hg_int := hXY.norm.integrable one_le_two
  have hg_sq := hXY.norm.integrable_sq
  let m : ℝ := ∫ ω, g ω ∂P
  have h_eq : ∫ ω, (g ω - m) ^ 2 ∂P = ∫ ω, g ω ^ 2 ∂P - m ^ 2 := by
    rw [show (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * m * g ω) + m ^ 2 from by ext ω; ring,
      integral_add (f := fun ω ↦ g ω ^ 2 - 2 * m * g ω) (g := fun _ ↦ m ^ 2)
        (hg_sq.sub (hg_int.const_mul (2 * m))) (integrable_const _),
      integral_sub hg_sq (hg_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, g ω ^ 2 ∂P - 2 * m * m) + m ^ 2 = _
    ring
  exact (norm_charFun_map_sub_le_integral_norm_sub hX hY hg_int t).trans <|
    mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (by linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (g ω - m)])) (norm_nonneg t)

end CharFunPerturbation

end ProbabilityTheory

namespace MeasureTheory

section FilterLevyContinuity

variable {ι Ω' E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Forward Lévy continuity for probability measures along an arbitrary filter `l`: weak
convergence `μ → μ₀` implies pointwise convergence of characteristic functions. -/
theorem ProbabilityMeasure.tendsto_charFun_of_tendsto [OpensMeasurableSpace E]
    {l : Filter ι} {μ : ι → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h : Tendsto μ l (𝓝 μ₀)) (t : E) :
    Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (charFun μ₀ t)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simp_rw [charFun_eq_integral_innerProbChar]
  exact h (BoundedContinuousFunction.innerProbChar t)

/-- Convergence in distribution along an arbitrary filter `l` implies pointwise convergence of
characteristic functions of the pushforward laws. -/
theorem TendstoInDistribution.tendsto_charFun_filter [OpensMeasurableSpace E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z P P') (t : E) :
    Tendsto (fun i ↦ charFun ((P i).map (X i)) t) l (𝓝 (charFun (P'.map Z) t)) := by
  simpa only [ProbabilityMeasure.coe_mk] using
    ProbabilityMeasure.tendsto_charFun_of_tendsto h.tendsto t

section Borel

variable [FiniteDimensional ℝ E] [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated]

/-- **Filter-indexed Lévy convergence theorem**: along any countably generated filter `l`, pointwise
convergence of characteristic functions implies weak convergence in `ProbabilityMeasure E`. -/
theorem ProbabilityMeasure.tendsto_of_tendsto_charFun_filter
    {μ : ι → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (h : ∀ t : E, Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (charFun μ₀ t))) :
    Tendsto μ l (𝓝 μ₀) :=
  tendsto_iff_seq_tendsto.mpr fun _ hu ↦
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ (h t).comp hu

/-- Pointwise convergence of characteristic functions along a countably generated filter `l` implies
convergence in distribution on a finite-dimensional real inner product Borel space `E`. -/
theorem TendstoInDistribution.of_tendsto_charFun_filter {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P')
    (h : ∀ t : E, Tendsto (fun i ↦ charFun ((P i).map (X i)) t) l (𝓝 (charFun (P'.map Z) t))) :
    TendstoInDistribution X l Z P P' :=
  ⟨hX, hZ, ProbabilityMeasure.tendsto_of_tendsto_charFun_filter <| by simpa⟩

end Borel

end FilterLevyContinuity

end MeasureTheory

namespace MeasureTheory

section DoubleLimitTransfer

private lemma isBoundedUnder_norm_charFun_sub {ι Ω' E : Type*} {Ω : ι → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l_n : Filter ι} {Y X : (n : ι) → Ω n → E} {Z : Ω' → E}
    (hY : ∀ n, AEMeasurable (Y n) (P n)) (hXZ : TendstoInDistribution X l_n Z P P') (t : E) :
    l_n.IsBoundedUnder (· ≤ ·)
      (fun n ↦ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X n)) t‖) := by
  refine isBoundedUnder_of ⟨2, fun n ↦ ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (hY n)).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (hXZ.forall_aemeasurable n)).mpr inferInstance
  have h1 := norm_charFun_le_one (μ := (P n).map (Y n)) t
  have h2 := norm_charFun_le_one (μ := (P n).map (X n)) t
  exact (norm_sub_le _ _).trans (by linarith)

variable {ι κ Ω' E : Type*} {Ω : ι → Type*} {Ω_Z : κ → Type*}
  [∀ n, MeasurableSpace (Ω n)] [∀ J, MeasurableSpace (Ω_Z J)] [MeasurableSpace Ω']
  {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {P_Z : (J : κ) → Measure (Ω_Z J)} [∀ J, IsProbabilityMeasure (P_Z J)]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {l_n : Filter ι} {l_J : Filter κ} [l_J.NeBot]
  {Y : (n : ι) → Ω n → E} {X : κ → (n : ι) → Ω n → E} {Z : (J : κ) → Ω_Z J → E} {Z₀ : Ω' → E}

/-- **Billingsley double-limit characteristic-function transfer**: if `X J n → Z J` along `l_n`,
`Z J → Z₀` along `l_J`, and
`limsup_n ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖ → 0` along `l_J`,
then `charFun ((P n).map (Y n)) t → charFun (P'.map Z₀) t` along `l_n`. -/
theorem tendsto_charFun_of_doubleLimit [OpensMeasurableSpace E] (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZZ : TendstoInDistribution Z l_J Z₀ P_Z P') (t : E)
    (h_approx : Tendsto (fun J ↦ limsup (fun n ↦
      ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n) l_J (𝓝 0)) :
    Tendsto (fun n ↦ charFun ((P n).map (Y n)) t) l_n (𝓝 (charFun (P'.map Z₀) t)) := by
  rcases l_n.eq_or_neBot with rfl | _
  · exact tendsto_bot
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hJ_z : ∀ᶠ J in l_J, ‖charFun ((P_Z J).map (Z J)) t - charFun (P'.map Z₀) t‖ < ε / 3 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (hZZ.tendsto_charFun_filter t) (ε / 3) (by positivity)
    obtain ⟨J, hJ_ap, hJ_zz⟩ :=
      ((h_approx.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and hJ_z).exists
    have hn_ap := eventually_lt_of_limsup_lt hJ_ap
      (isBoundedUnder_norm_charFun_sub (P' := P_Z J) hY (hXZ J) t)
    have hn_xz : ∀ᶠ n in l_n,
        ‖charFun ((P n).map (X J n)) t - charFun ((P_Z J).map (Z J)) t‖ < ε / 3 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp ((hXZ J).tendsto_charFun_filter t) (ε / 3) (by positivity)
    filter_upwards [hn_ap, hn_xz] with n h1 h2
    rw [dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (charFun ((P n).map (Y n)) t)
      (charFun ((P n).map (X J n)) t) (charFun (P'.map Z₀) t)
    have := norm_sub_le_norm_sub_add_norm_sub (charFun ((P n).map (X J n)) t)
      (charFun ((P_Z J).map (Z J)) t) (charFun (P'.map Z₀) t)
    linarith

section BorelDoubleLimit

variable [FiniteDimensional ℝ E] [BorelSpace E] [l_n.IsCountablyGenerated]

/-- **Billingsley Theorem 3.2 double-limit weak-convergence transfer**: on a finite-dimensional real
inner product Borel space `E`, if `X J n → Z J` along a countably generated filter `l_n`,
`Z J → Z₀` along `l_J`, and the `l_n`-`limsup` of characteristic-function approximation errors
tends to `0` along `l_J` at each `t : E`, then `Y n → Z₀` in distribution along `l_n`. -/
theorem tendstoInDistribution_of_charFun_approx (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZZ : TendstoInDistribution Z l_J Z₀ P_Z P')
    (h_approx : ∀ t : E, Tendsto (fun J ↦ limsup (fun n ↦
      ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n) l_J (𝓝 0)) :
    TendstoInDistribution Y l_n Z₀ P P' :=
  TendstoInDistribution.of_tendsto_charFun_filter hY hZZ.aemeasurable_limit fun t ↦
    tendsto_charFun_of_doubleLimit hY hXZ hZZ t (h_approx t)

/-- **Billingsley $L^2$ double-limit weak-convergence transfer**: if `X J n → Z J` along a
countably generated filter `l_n`, `Z J → Z₀` along `l_J`, eventually `Y n - X J n ∈ L²(P n)` with
`n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)` bounded above along `l_n`, and
`limsup_n ∫ ‖Y n - X J n‖^2 → 0` along `l_J`, then `Y n → Z₀` in distribution along `l_n`. -/
theorem tendstoInDistribution_of_integral_sq_doubleLimit (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXZ : ∀ J, TendstoInDistribution (X J) l_n (Z J) P (P_Z J))
    (hZZ : TendstoInDistribution Z l_J Z₀ P_Z P')
    (hL2 : ∀ᶠ J in l_J, ∀ᶠ n in l_n, MemLp (fun ω ↦ Y n ω - X J n ω) 2 (P n))
    (hbdd : ∀ᶠ J in l_J, l_n.IsBoundedUnder (· ≤ ·) (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)))
    (h_lim : Tendsto (fun J ↦ limsup (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)) l_n) l_J (𝓝 0)) :
    TendstoInDistribution Y l_n Z₀ P P' := by
  rcases l_n.eq_or_neBot with rfl | _
  · exact ⟨hY, hZZ.aemeasurable_limit, tendsto_bot⟩
  · refine tendstoInDistribution_of_charFun_approx hY hXZ hZZ fun t ↦ ?_
    have h_cf_nn (J n) : 0 ≤ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖ :=
      norm_nonneg _
    have h_le_ev : ∀ᶠ J in l_J,
        0 ≤ limsup (fun n ↦ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n ∧
        limsup (fun n ↦ ‖charFun ((P n).map (Y n)) t - charFun ((P n).map (X J n)) t‖) l_n ≤
          ‖t‖ * Real.sqrt (limsup (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)) l_n) := by
      filter_upwards [hL2, hbdd] with J hJ_L2 hJ_bdd
      refine ⟨le_limsup_of_frequently_le (Frequently.of_forall (h_cf_nn J))
        (isBoundedUnder_norm_charFun_sub (P' := P_Z J) hY (hXZ J) t), ?_⟩
      let a : ℝ := limsup (fun n ↦ ∫ ω, ‖Y n ω - X J n ω‖ ^ 2 ∂(P n)) l_n
      have h_add : Tendsto (fun ε : ℝ ↦ a + ε) (𝓝[>] 0) (𝓝 a) := by
        simpa only [id_eq, add_zero] using (tendsto_const_nhds (x := a)).add
          (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
      refine ge_of_tendsto (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto a).comp h_add))
        (eventually_nhdsWithin_of_forall fun ε hε ↦ limsup_le_of_le
          (isCoboundedUnder_le_of_le l_n (h_cf_nn J)) ?_)
      filter_upwards [hJ_L2, eventually_lt_of_limsup_lt (lt_add_of_pos_right a hε) hJ_bdd]
        with n hn_L2 hn_sq
      exact (ProbabilityTheory.norm_charFun_map_sub_le_sqrt_integral_sq
        ((hXZ J).forall_aemeasurable n) (hY n) hn_L2 t).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn_sq.le) (norm_nonneg t))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
        (tendsto_const_nhds (x := ‖t‖)).mul ((Real.continuous_sqrt.tendsto 0).comp h_lim))
      (h_le_ev.mono fun _ h ↦ h.1) (h_le_ev.mono fun _ h ↦ h.2)

end BorelDoubleLimit

end DoubleLimitTransfer

end MeasureTheory
