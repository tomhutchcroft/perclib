/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Invariance of the positive operator square root

Permutation-invariant matrix entries remain invariant after taking the positive
square root. The proof uses the permutation isometry of real `ℓ²` and the
uniqueness of the positive square root (wiki assertion Z4JP).

## Main results

* `positive_sqrt_entries_perm` gives invariant entries and the exact operator norm.
* `positive_sqrt_entries_smul` specializes the result to a group action.
-/

@[expose] public section

noncomputable section

open scoped ENNReal lp

namespace PercLib.Analysis

variable {V : Type*}

private theorem ell2_operator_smul_comm :
    SMulCommClass ℝ (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) := by
  constructor
  intro a b c
  exact ContinuousLinearMap.ext fun x => (b.map_smul a (c x)).symm

private theorem ell2_operator_smul_assoc :
    IsScalarTower ℝ (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) := by
  constructor
  intro a b c
  exact ContinuousLinearMap.ext fun _ => rfl

attribute [local instance] ell2_operator_smul_comm ell2_operator_smul_assoc

private theorem exists_ell2_perm (e : Equiv.Perm V) :
    ∃ U : ℓ²(V, ℝ) ≃ₗᵢ[ℝ] ℓ²(V, ℝ), ∀ f x, U f x = f (e.symm x) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let reindex (p : Equiv.Perm V) (f : ℓ²(V, ℝ)) : ℓ²(V, ℝ) :=
    ⟨fun x => f (p.symm x), memℓp_gen ((p.symm.summable_iff).2 ((lp.memℓp f).summable hp))⟩
  refine ⟨{
    toFun := reindex e
    invFun := reindex e.symm
    left_inv := fun f => lp.ext (funext fun x => by simp [reindex])
    right_inv := fun f => lp.ext (funext fun x => by simp [reindex])
    map_add' := fun f g => lp.ext (funext fun x => rfl)
    map_smul' := fun c f => lp.ext (funext fun x => rfl)
    norm_map' := fun f => by
      simp only [lp.norm_eq_tsum_rpow hp]
      change (∑' x, ‖f (e.symm x)‖ ^ (2 : ℝ≥0∞).toReal) ^ _ = _
      exact congrArg (fun t : ℝ => t ^ (1 / (2 : ℝ≥0∞).toReal))
        (e.symm.tsum_eq (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal))
    }, fun _ _ => rfl⟩

/-- Invariant matrix entries are preserved by the positive square root of a bounded
real operator on `ℓ²(V)`. Its norm is exactly the square root of the original norm. -/
theorem positive_sqrt_entries_perm [DecidableEq V]
    (T : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (hT : T.IsPositive) :
    ∃ S : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ), S.IsPositive ∧ S * S = T ∧
      (∀ Q : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ), Q.IsPositive → Q * Q = T → Q = S) ∧
      (∀ e : Equiv.Perm V,
        (∀ i j, (T (lp.single 2 (e j) 1)) (e i) = (T (lp.single 2 j 1)) i) →
        ∀ i j, (S (lp.single 2 (e j) 1)) (e i) = (S (lp.single 2 j 1)) i) ∧
      ‖S‖ = Real.sqrt ‖T‖ := by
  have hT' := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT
  refine ⟨CFC.sqrt T, ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T),
    CFC.sqrt_mul_sqrt_self T hT', fun Q hQ hsq => ?_, ?_, CFC.norm_sqrt T hT'⟩
  · exact (CFC.sqrt_unique hsq (ContinuousLinearMap.nonneg_iff_isPositive.mpr hQ)).symm
  intro e hentries
  obtain ⟨U, hU⟩ := exists_ell2_perm e
  have hsingle (j : V) (a : ℝ) : U (lp.single 2 j a) = lp.single 2 (e j) a := by
    apply lp.ext
    funext x
    rw [hU]
    by_cases h : x = e j
    · simp [h]
    · have h' : e.symm x ≠ j := fun hn => h (by simpa using congrArg e hn)
      simp [lp.single_apply, h, h']
  have hinv (j : V) (a : ℝ) : U.symm (lp.single 2 j a) = lp.single 2 (e.symm j) a := by
    apply U.injective
    rw [U.apply_symm_apply, hsingle, e.apply_symm_apply]
  have hconj : U.conjStarAlgEquiv T = T := by
    apply lp.ext_continuousLinearMap (by simp)
    intro j
    apply ContinuousLinearMap.ext
    intro a
    apply lp.ext
    funext i
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hinv, hU]
    have hx (k : V) : lp.single 2 k a = a • (lp.single 2 k (1 : ℝ) : ℓ²(V, ℝ)) := by
      rw [← lp.single_smul]
      simp
    simp only [hx, map_smul, lp.coeFn_smul, Pi.smul_apply]
    congr 1
    simpa using (hentries (e.symm i) (e.symm j)).symm
  have hpos : 0 ≤ U.conjStarAlgEquiv (CFC.sqrt T) := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).conj_adjoint
      (U : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ))
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply, U.adjoint_eq_symm] using h
  have hroot : CFC.sqrt T = U.conjStarAlgEquiv (CFC.sqrt T) := by
    apply CFC.sqrt_unique _ hpos
    rw [← map_mul, CFC.sqrt_mul_sqrt_self T hT', hconj]
  intro i j
  conv_lhs => rw [hroot]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hinv, hU, e.symm_apply_apply]

/-- The positive square root of a group-invariant operator is group-invariant. -/
theorem positive_sqrt_entries_smul {G : Type*} [Group G] [MulAction G V] [DecidableEq V]
    (T : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (hT : T.IsPositive)
    (hentries : ∀ (g : G) i j,
      (T (lp.single 2 (g • j) 1)) (g • i) = (T (lp.single 2 j 1)) i) :
    ∃ S : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ), S.IsPositive ∧ S * S = T ∧
      (∀ (g : G) i j, (S (lp.single 2 (g • j) 1)) (g • i) = (S (lp.single 2 j 1)) i) ∧
      ‖S‖ = Real.sqrt ‖T‖ := by
  obtain ⟨S, hpos, hsq, _, hperm, hnorm⟩ := positive_sqrt_entries_perm T hT
  exact ⟨S, hpos, hsq, fun g => hperm (MulAction.toPerm g) (hentries g), hnorm⟩

end PercLib.Analysis
