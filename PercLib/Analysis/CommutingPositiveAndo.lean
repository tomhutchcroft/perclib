/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.BlockPositivity
public import PercLib.Analysis.HadamardOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Ando comparison for commuting bounded positive operators

For commuting positive operators `S, T` on real `ℓ²`, form the two Gram block matrices
with diagonal blocks `S, T` and `T, S` and common off-diagonal block `√(ST)`.
Their Schur product gives the desired lower bound for `S ∘ T`.

## Main results

* `exists_hadamard_sqrt_mul_compare_ell2` gives the bounded comparison.
* `exists_hadamard_sq_le_self_cube_ell2` is the corresponding power comparison.
-/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped ENNReal InnerProductSpace lp

namespace PercLib.Analysis

variable {V : Type*}

private theorem ando_smul_comm :
    SMulCommClass ℝ (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) := by
  constructor
  intro a D E
  exact ContinuousLinearMap.ext fun f => (D.map_smul a (E f)).symm

private theorem ando_smul_assoc :
    IsScalarTower ℝ (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) := by
  constructor
  intro a D E
  exact ContinuousLinearMap.ext fun _ => rfl

attribute [local instance] ando_smul_comm ando_smul_assoc

private theorem sqrt_mul_of_commute_ell2 (S T : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ))
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h : Commute S T) : CFC.sqrt (S * T) = CFC.sqrt S * CFC.sqrt T := by
  have h₁ : Commute (CFC.sqrt S) T := h.cfcₙ_nnreal _
  have h₂ : Commute (CFC.sqrt S) (CFC.sqrt T) := (h₁.symm.cfcₙ_nnreal _).symm
  apply CFC.sqrt_unique _ (h₂.mul_nonneg (CFC.sqrt_nonneg S) (CFC.sqrt_nonneg T))
  rw [h₂.symm.mul_mul_mul_comm, CFC.sqrt_mul_sqrt_self S hS, CFC.sqrt_mul_sqrt_self T hT]

variable [DecidableEq V]

private theorem posSemidef_gram_blocks_ell2 (A B : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ))
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hAB : Commute A B) :
    (Matrix.fromBlocks
      (Matrix.of fun x y => (A * A) (lp.single 2 y (1 : ℝ)) x)
      (Matrix.of fun x y => (A * B) (lp.single 2 y (1 : ℝ)) x)
      (Matrix.of fun x y => (A * B) (lp.single 2 y (1 : ℝ)) x)
      (Matrix.of fun x y => (B * B) (lp.single 2 y (1 : ℝ)) x)).PosSemidef := by
  let u : V ⊕ V → ℓ²(V, ℝ) :=
    Sum.elim (fun x => A (lp.single 2 x 1)) (fun x => B (lp.single 2 x 1))
  have hentry (D E : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (hD : IsSelfAdjoint D) (x y : V) :
      ⟪D (lp.single 2 x 1), E (lp.single 2 y 1)⟫_ℝ = (D * E) (lp.single 2 y 1) x := by
    have hD' : ContinuousLinearMap.adjoint D = D := hD
    rw [← ContinuousLinearMap.adjoint_inner_right, hD', inner_single_one_left_ell2]
    rfl
  have hmat : Matrix.gram ℝ u = Matrix.fromBlocks
      (Matrix.of fun x y => (A * A) (lp.single 2 y (1 : ℝ)) x)
      (Matrix.of fun x y => (A * B) (lp.single 2 y (1 : ℝ)) x)
      (Matrix.of fun x y => (A * B) (lp.single 2 y (1 : ℝ)) x)
      (Matrix.of fun x y => (B * B) (lp.single 2 y (1 : ℝ)) x) := by
    ext (x | x) (y | y)
    · exact hentry A A hA x y
    · exact hentry A B hA x y
    · exact (hentry B A hB x y).trans
        (congrArg (fun D : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ) => D (lp.single 2 y 1) x) hAB.eq.symm)
    · exact hentry B B hB x y
  rw [← hmat]
  exact Matrix.posSemidef_gram ℝ u

private theorem inner_nonneg_of_posSemidef_entries_ell2 (A : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ))
    (hA : (Matrix.of fun x y => A (lp.single 2 y (1 : ℝ)) x).PosSemidef) (f : ℓ²(V, ℝ)) :
    0 ≤ ⟪f, A f⟫_ℝ := by
  classical
  let approx : Finset V → ℓ²(V, ℝ) := fun s => ∑ i ∈ s, lp.single 2 i (f i)
  have hc : Continuous (fun g : ℓ²(V, ℝ) => ⟪g, A g⟫_ℝ) :=
    continuous_id.inner A.continuous
  have ht : Tendsto approx atTop (nhds f) := (lp.hasSum_single (p := 2) (by simp) f)
  apply ge_of_tendsto' ((hc.tendsto f).comp ht)
  intro s
  have hp := (hA.submatrix (fun i : s => (i : V))).dotProduct_mulVec_nonneg fun i => f i
  have hval : ⟪approx s, A (approx s)⟫_ℝ =
      ∑ x ∈ s, ∑ y ∈ s, f x * (A (lp.single 2 y (1 : ℝ)) x * f y) := by
    have hs (i : V) : lp.single 2 i (f i) = f i • (lp.single 2 i (1 : ℝ) : ℓ²(V, ℝ)) := by
      simpa only [smul_eq_mul, mul_one] using (lp.single_smul (E := fun _ : V => ℝ) 2 i
        (f i) (1 : ℝ))
    simp only [approx, hs, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, inner_single_one_left_ell2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change 0 ≤ ⟪approx s, A (approx s)⟫_ℝ
  rw [hval]
  have heq : (∑ x : s, ∑ y : s, f x * (A (lp.single 2 y (1 : ℝ)) x * f y)) =
      ∑ x ∈ s, ∑ y ∈ s, f x * (A (lp.single 2 y (1 : ℝ)) x * f y) := by
    calc
      _ = ∑ x : s, ∑ y ∈ s, f x * (A (lp.single 2 y (1 : ℝ)) x * f y) :=
        Finset.sum_congr rfl fun x _ => s.sum_coe_sort _
      _ = _ := s.sum_coe_sort (fun x : V => ∑ y ∈ s, f x * (A (lp.single 2 y (1 : ℝ)) x * f y))
  rw [← heq]
  simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.submatrix_apply,
    Matrix.of_apply, Finset.mul_sum] using hp

/-- Commuting bounded positive real operators have positive product. The bounded entrywise
square of its positive square root is at most their bounded entrywise product as a quadratic
form. Matrix entries may have either sign. -/
theorem exists_hadamard_sqrt_mul_compare_ell2 (S T : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ))
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h : Commute S T) :
    0 ≤ S * T ∧
      ∃ R L U : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ), 0 ≤ R ∧ R * R = S * T ∧
        (∀ R' : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ), 0 ≤ R' → R' * R' = S * T → R' = R) ∧
        (∀ x y, L (lp.single 2 y (1 : ℝ)) x = (R (lp.single 2 y (1 : ℝ)) x) ^ 2) ∧
        (∀ x y, U (lp.single 2 y 1) x = S (lp.single 2 y 1) x * T (lp.single 2 y 1) x) ∧
        (∀ f : ℓ²(V, ℝ), ⟪f, L f⟫_ℝ ≤ ⟪f, U f⟫_ℝ) ∧
        ‖L‖ ≤ ‖R‖ ^ 2 ∧ ‖U‖ ≤ ‖S‖ * ‖T‖ := by
  let A := CFC.sqrt S
  let B := CFC.sqrt T
  let R := CFC.sqrt (S * T)
  have ha : A * A = S := CFC.sqrt_mul_sqrt_self S hS
  have hb : B * B = T := CFC.sqrt_mul_sqrt_self T hT
  have hab : A * B = R := (sqrt_mul_of_commute_ell2 S T hS hT h).symm
  have h₁ : Commute A T := h.cfcₙ_nnreal _
  have hc : Commute A B := (h₁.symm.cfcₙ_nnreal _).symm
  have hA : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)
  have hB : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  obtain ⟨L, hL, hnL⟩ := exists_hadamard_ell2_norm_le R R
  obtain ⟨U, hU, hnU⟩ := exists_hadamard_ell2_norm_le S T
  have hm : 0 ≤ S * T := h.mul_nonneg hS hT
  refine ⟨hm, R, L, U, CFC.sqrt_nonneg _, CFC.sqrt_mul_sqrt_self _ hm,
    fun _ hR' hs => (CFC.sqrt_unique hs hR').symm, ?_, hU, ?_, ?_, hnU⟩
  · simpa only [pow_two] using hL
  · have hp := posSemidef_gram_blocks_ell2 A B hA hB hc
    have hq := posSemidef_gram_blocks_ell2 B A hB hA hc.symm
    rw [ha, hb, hab] at hp
    rw [← hc.eq, ha, hb, hab] at hq
    let M (D : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) := Matrix.of fun x y => D (lp.single 2 y (1 : ℝ)) x
    change (Matrix.fromBlocks (M S) (M R) (M R) (M T)).PosSemidef at hp
    change (Matrix.fromBlocks (M T) (M R) (M R) (M S)).PosSemidef at hq
    have heq : Matrix.fromBlocks (M S) (M R) (M R) (M T) ⊙
        Matrix.fromBlocks (M T) (M R) (M R) (M S) =
        Matrix.fromBlocks (M U) (M L) (M L) (M U) := by
      ext (x | x) (y | y) <;> simp [M, hL, hU, mul_comm]
    have hbpos := hp.hadamard hq
    rw [heq] at hbpos
    have hd := ((posSemidef_fromBlocks_iff _ _).mp hbpos).2
    have hd' : (Matrix.of fun x y => (U - L) (lp.single 2 y (1 : ℝ)) x).PosSemidef := hd
    intro f
    have hz := inner_nonneg_of_posSemidef_entries_ell2 (U - L) hd' f
    rwa [sub_apply, inner_sub_right, sub_nonneg] at hz
  · simpa only [pow_two] using hnL

/-- The bounded Hadamard square of `T²` is at most the bounded Hadamard product of `T`
and `T³` as a quadratic form. -/
theorem exists_hadamard_sq_le_self_cube_ell2 (T : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ)) (hT : 0 ≤ T) :
    ∃ L U : ℓ²(V, ℝ) →L[ℝ] ℓ²(V, ℝ),
      (∀ x y, L (lp.single 2 y (1 : ℝ)) x = ((T ^ 2) (lp.single 2 y (1 : ℝ)) x) ^ 2) ∧
      (∀ x y, U (lp.single 2 y 1) x = T (lp.single 2 y 1) x * (T ^ 3) (lp.single 2 y 1) x) ∧
      (∀ f : ℓ²(V, ℝ), ⟪f, L f⟫_ℝ ≤ ⟪f, U f⟫_ℝ) := by
  have h₂ : 0 ≤ T ^ 2 := by simpa only [pow_two] using (Commute.refl T).mul_nonneg hT hT
  have h₃ : 0 ≤ T ^ 3 := by
    simpa only [pow_succ] using ((Commute.refl T).pow_left 2).mul_nonneg h₂ hT
  obtain ⟨_, R, L, U, _, _, huniq, hL, hU, hcmp, _, _⟩ :=
    exists_hadamard_sqrt_mul_compare_ell2 T (T ^ 3) hT h₃ ((Commute.refl T).pow_right 3)
  have hroot : R = T ^ 2 := by
    symm
    refine huniq _ h₂ ?_
    rw [← pow_add, ← pow_succ']
  exact ⟨L, U, fun x y => by simpa only [hroot] using hL x y, hU, hcmp⟩

end PercLib.Analysis
