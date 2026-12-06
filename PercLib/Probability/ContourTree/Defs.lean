/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Ported from google-deepmind/formal-papers (PaperLib), Apache-2.0,
PaperLib/Probability/BrownianExcursion/ContinuumRandomTree.lean
at 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.ProjIcc

/-!
# The metric quotient of a continuous contour

A continuous real function on a compact time interval defines a pseudometric via its infimum
between each pair of parameters. Its metric separation quotient is compact. The pushforward of
Lebesgue measure restricted to the time interval has mass equal to the length of that interval.

## Main declarations

* `ProbabilityTheory.contourTreeDist` and its pseudometric laws.
* `ProbabilityTheory.ContinuumTree` and its continuous and surjective quotient map.
* `ProbabilityTheory.continuumTreeMeasure` and its total mass.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section ContourTree

variable {a : ℝ}

/-- Contour tree pseudometric `d_e(x, y) = e(x) + e(y) - 2 inf_{z ∈ uIcc x y} e(z)` on
`Icc (0 : ℝ) a` associated with a continuous contour `e : C(Icc (0 : ℝ) a, ℝ)`. -/
def contourTreeDist (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) : ℝ :=
  e x + e y - 2 * sInf (e '' uIcc x y)

/-- Definitional unfolding of `contourTreeDist`. -/
theorem contourTreeDist_def (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeDist e x y = e x + e y - 2 * sInf (e '' uIcc x y) := by
  rfl

private theorem isCompact_image_uIcc (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    IsCompact (e '' uIcc x y) :=
  (isClosed_Icc : IsClosed (uIcc x y)).isCompact.image e.continuous

private theorem bddBelow_image_uIcc (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    BddBelow (e '' uIcc x y) :=
  (isCompact_image_uIcc e x y).bddBelow

private theorem sInf_image_uIcc_le_left (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    sInf (e '' uIcc x y) ≤ e x :=
  csInf_le (bddBelow_image_uIcc e x y) ⟨x, left_mem_uIcc, rfl⟩

private theorem sInf_image_uIcc_le_right (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    sInf (e '' uIcc x y) ≤ e y :=
  csInf_le (bddBelow_image_uIcc e x y) ⟨y, right_mem_uIcc, rfl⟩

/-- Reflexivity `d_e(x, x) = 0` of the contour tree pseudometric. -/
@[simp, grind =]
theorem contourTreeDist_self (e : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) :
    contourTreeDist e x x = 0 := by
  rw [contourTreeDist, uIcc_self, image_singleton, csInf_singleton]
  ring

/-- Symmetry `d_e(x, y) = d_e(y, x)` of the contour tree pseudometric. -/
theorem contourTreeDist_comm (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeDist e x y = contourTreeDist e y x := by
  rw [contourTreeDist, contourTreeDist, uIcc_comm, add_comm (e x) (e y)]

/-- The contour distance bounds the absolute difference in heights. -/
theorem abs_sub_le_contourTreeDist (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    |e x - e y| ≤ contourTreeDist e x y := by
  have hx := sInf_image_uIcc_le_left e x y
  have hy := sInf_image_uIcc_le_right e x y
  rw [contourTreeDist, abs_le]
  constructor <;> linarith

/-- Nonnegativity `0 ≤ d_e(x, y)` of the contour tree pseudometric. -/
theorem contourTreeDist_nonneg (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    0 ≤ contourTreeDist e x y :=
  (abs_nonneg _).trans (abs_sub_le_contourTreeDist e x y)

/-- Triangle inequality `d_e(x, z) ≤ d_e(x, y) + d_e(y, z)` of the contour tree pseudometric. -/
theorem contourTreeDist_triangle (e : C(Icc (0 : ℝ) a, ℝ)) (x y z : Icc (0 : ℝ) a) :
    contourTreeDist e x z ≤ contourTreeDist e x y + contourTreeDist e y z := by
  obtain ⟨w, hw, hw_eq⟩ := (isCompact_image_uIcc e x z).sInf_mem (nonempty_uIcc.image e)
  rcases uIcc_subset_uIcc_union_uIcc hw with hwxy | hwyz
  · have h1 : sInf (e '' uIcc x y) ≤ e w :=
      csInf_le (bddBelow_image_uIcc e x y) ⟨w, hwxy, rfl⟩
    have h2 : sInf (e '' uIcc y z) ≤ e y := sInf_image_uIcc_le_left e y z
    rw [contourTreeDist, contourTreeDist, contourTreeDist, ← hw_eq]
    linarith
  · have h1 : sInf (e '' uIcc y z) ≤ e w :=
      csInf_le (bddBelow_image_uIcc e y z) ⟨w, hwyz, rfl⟩
    have h2 : sInf (e '' uIcc x y) ≤ e y := sInf_image_uIcc_le_right e x y
    rw [contourTreeDist, contourTreeDist, contourTreeDist, ← hw_eq]
    linarith

/-- Nonnegative rescaling homogeneity `d_{c • e}(x, y) = c * d_e(x, y)` for `c : ℝ≥0`. -/
@[simp, grind =]
theorem contourTreeDist_smul (c : ℝ≥0) (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeDist (c • e) x y = (c : ℝ) * contourTreeDist e x y := by
  obtain ⟨w, hw, hw_eq⟩ := (isCompact_image_uIcc e x y).sInf_mem (nonempty_uIcc.image e)
  have hsInf : sInf (⇑(c • e) '' uIcc x y) = (c : ℝ) * e w := by
    apply le_antisymm
    · exact csInf_le (bddBelow_image_uIcc (c • e) x y) ⟨w, hw, rfl⟩
    · refine le_csInf (nonempty_uIcc.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact mul_le_mul_of_nonneg_left
        (hw_eq ▸ csInf_le (bddBelow_image_uIcc e x y) ⟨z, hz, rfl⟩) c.2
  rw [contourTreeDist, contourTreeDist, hsInf, ← hw_eq]
  simp only [ContinuousMap.smul_apply, NNReal.smul_def, smul_eq_mul]
  ring

/-- Point carrier on `Icc (0 : ℝ) a` endowed with the `contourTreeDist e` pseudometric. -/
@[ext]
structure ContourPoint (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) where
  /-- Underlying contour parameter in `[0, a]`. -/
  val : Icc (0 : ℝ) a

/-- Pseudometric space structure on `ContourPoint a e` induced by `contourTreeDist e`. -/
instance instPseudoMetricSpaceContourPoint (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :
    PseudoMetricSpace (ContourPoint a e) where
  dist x y := contourTreeDist e x.val y.val
  dist_self x := contourTreeDist_self e x.val
  dist_comm x y := contourTreeDist_comm e x.val y.val
  dist_triangle x y z := contourTreeDist_triangle e x.val y.val z.val
  edist x y := ENNReal.ofReal (contourTreeDist e x.val y.val)
  edist_dist _ _ := rfl

@[simp, grind =]
theorem dist_contourPoint (e : C(Icc (0 : ℝ) a, ℝ)) (x y : ContourPoint a e) :
    dist x y = contourTreeDist e x.val y.val := by
  rfl

/-- Continuity of the canonical map `x ↦ ⟨x⟩` from `[0, a]` into `ContourPoint a e`. -/
theorem continuous_contourPoint (e : C(Icc (0 : ℝ) a, ℝ)) :
    Continuous (ContourPoint.mk : Icc (0 : ℝ) a → ContourPoint a e) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt (ε / 4)
    (by positivity)
  refine ⟨δ, hδ, fun y hyx ↦ ?_⟩
  obtain ⟨w, hw, hw_eq⟩ := (isCompact_image_uIcc e y x).sInf_mem (nonempty_uIcc.image e)
  have hwx : dist w x ≤ dist y x := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases le_total y x with hyx_le | hxy_le
    · have hw1 : (y : ℝ) ≤ (w : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_le hyx_le ▸ hw).1)
      have hw2 : (w : ℝ) ≤ (x : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_le hyx_le ▸ hw).2)
      rw [abs_of_nonpos (sub_nonpos.mpr hw2), abs_of_nonpos (sub_nonpos.mpr
        (Subtype.coe_le_coe.mpr hyx_le))]
      linarith
    · have hw1 : (x : ℝ) ≤ (w : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_ge hxy_le ▸ hw).1)
      have hw2 : (w : ℝ) ≤ (y : ℝ) := Subtype.coe_le_coe.mpr ((uIcc_of_ge hxy_le ▸ hw).2)
      rw [abs_of_nonneg (sub_nonneg.mpr hw1), abs_of_nonneg (sub_nonneg.mpr
        (Subtype.coe_le_coe.mpr hxy_le))]
      linarith
  have hew : |e w - e x| < ε / 4 := by
    simpa [Real.dist_eq] using hcont (hwx.trans_lt hyx)
  have hey : |e y - e x| < ε / 4 := by
    simpa [Real.dist_eq] using hcont hyx
  rw [dist_contourPoint, contourTreeDist, ← hw_eq]
  linarith [abs_lt.mp hew, abs_lt.mp hey]

/-- Compactness of `ContourPoint a e` as a continuous image of `[0, a]`. -/
instance instCompactSpaceContourPoint (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :
    CompactSpace (ContourPoint a e) := by
  rw [← isCompact_univ_iff]
  have huniv :
      (univ : Set (ContourPoint a e)) = ContourPoint.mk '' (univ : Set (Icc (0 : ℝ) a)) := by
    ext ⟨x⟩
    simp
  rw [huniv]
  exact isCompact_univ.image (continuous_contourPoint e)

/-- **Continuum tree metric space** `(𝒯_e, d_e)` encoded by `e : C(Icc (0 : ℝ) a, ℝ)`, defined as
the metric separation quotient of `ContourPoint a e`. -/
abbrev ContinuumTree (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :=
  SeparationQuotient (ContourPoint a e)

/-- Compactness of `ContinuumTree a e`. -/
instance instCompactSpaceContinuumTree (a : ℝ) (e : C(Icc (0 : ℝ) a, ℝ)) :
    CompactSpace (ContinuumTree a e) := by
  rw [← isCompact_univ_iff, ← SeparationQuotient.surjective_mk.range_eq, ← image_univ]
  exact isCompact_univ.image SeparationQuotient.continuous_mk

/-- Canonical contour-to-tree quotient map `ρ_CRT : Icc (0 : ℝ) a → ContinuumTree a e`. -/
def contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) : ContinuumTree a e :=
  SeparationQuotient.mk ⟨x⟩

/-- Definitional unfolding of `contourTreeQuot`. -/
theorem contourTreeQuot_def (e : C(Icc (0 : ℝ) a, ℝ)) (x : Icc (0 : ℝ) a) :
    contourTreeQuot e x = SeparationQuotient.mk ⟨x⟩ := by
  rfl

@[simp, grind =]
theorem dist_contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    dist (contourTreeQuot e x) (contourTreeQuot e y) = contourTreeDist e x y := by
  exact SeparationQuotient.dist_mk (⟨x⟩ : ContourPoint a e) ⟨y⟩

/-- Surjectivity of `contourTreeQuot e` onto `ContinuumTree a e`. -/
theorem surjective_contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) :
    Function.Surjective (contourTreeQuot e) := by
  intro p
  obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk p
  exact ⟨x, rfl⟩

/-- Continuity of `contourTreeQuot e` from `[0, a]` onto `ContinuumTree a e`. -/
theorem continuous_contourTreeQuot (e : C(Icc (0 : ℝ) a, ℝ)) :
    Continuous (contourTreeQuot e) :=
  SeparationQuotient.continuous_mk.comp (continuous_contourPoint e)

/-- Characterization of equality in `ContinuumTree a e` by zero contour pseudometric. -/
theorem contourTreeQuot_eq_iff (e : C(Icc (0 : ℝ) a, ℝ)) (x y : Icc (0 : ℝ) a) :
    contourTreeQuot e x = contourTreeQuot e y ↔ contourTreeDist e x y = 0 := by
  rw [← dist_eq_zero, dist_contourTreeQuot]

/-- Canonical Borel continuum mass measure on `ContinuumTree a e` (`0 ≤ a`), defined as the
pushforward of restricted Lebesgue measure on `[0, a]` along `contourTreeQuot e ∘ projIcc`. -/
def continuumTreeMeasure (ha : 0 ≤ a) (e : C(Icc (0 : ℝ) a, ℝ)) :
    @Measure (ContinuumTree a e) (borel (ContinuumTree a e)) :=
  @Measure.map ℝ (ContinuumTree a e) _ (borel (ContinuumTree a e))
    (contourTreeQuot e ∘ Set.projIcc 0 a ha) (volume.restrict (Icc (0 : ℝ) a))

/-- Definitional unfolding of `continuumTreeMeasure`. -/
theorem continuumTreeMeasure_def (ha : 0 ≤ a) (e : C(Icc (0 : ℝ) a, ℝ)) :
    continuumTreeMeasure ha e =
      @Measure.map ℝ (ContinuumTree a e) _ (borel (ContinuumTree a e))
        (contourTreeQuot e ∘ Set.projIcc 0 a ha) (volume.restrict (Icc (0 : ℝ) a)) := by
  rfl

/-- Total mass of `continuumTreeMeasure ha e` is `ENNReal.ofReal a`. -/
@[simp, grind =]
theorem continuumTreeMeasure_univ (ha : 0 ≤ a) (e : C(Icc (0 : ℝ) a, ℝ)) :
    continuumTreeMeasure ha e univ = ENNReal.ofReal a := by
  let _ : MeasurableSpace (ContinuumTree a e) := borel (ContinuumTree a e)
  have _ : BorelSpace (ContinuumTree a e) := ⟨rfl⟩
  have hmeas : Measurable (contourTreeQuot e ∘ Set.projIcc 0 a ha) :=
    ((continuous_contourTreeQuot e).comp continuous_projIcc).measurable
  rw [continuumTreeMeasure_def, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

/-- A constant contour has zero distance between all its parameters. -/
@[simp]
theorem contourTreeDist_const (c : ℝ) (x y : Icc (0 : ℝ) a) :
    contourTreeDist (ContinuousMap.const (Icc (0 : ℝ) a) c) x y = 0 := by
  change c + c - 2 * sInf ((fun _ => c) '' uIcc x y) = 0
  rw [nonempty_uIcc.image_const, csInf_singleton]
  ring

/-- Every continuous contour on the zero-length interval has a singleton quotient. -/
theorem subsingleton_continuumTree_zero (e : C(Icc (0 : ℝ) 0, ℝ)) :
    Subsingleton (ContinuumTree 0 e) := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨x, rfl⟩ := surjective_contourTreeQuot e p
  obtain ⟨y, rfl⟩ := surjective_contourTreeQuot e q
  have hxy : x = y := Subtype.ext
    ((le_antisymm x.2.2 x.2.1).trans (le_antisymm y.2.2 y.2.1).symm)
  rw [hxy]

/-- The continuum mass of a contour on the zero-length interval vanishes. -/
@[simp]
theorem continuumTreeMeasure_zero (e : C(Icc (0 : ℝ) 0, ℝ)) :
    continuumTreeMeasure le_rfl e = 0 :=
  Measure.measure_univ_eq_zero.mp (by simp)

end ContourTree

end ProbabilityTheory
