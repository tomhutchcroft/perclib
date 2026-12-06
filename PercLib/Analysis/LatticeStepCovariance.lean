/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Positive definiteness of the lattice step matrix

A positively weighted sum of step outer products is positive definite if the
steps generate the integer lattice.

## Main results

* `lattice_step_matrix_isSymm` and `lattice_step_matrix_quadratic_form` describe the matrix
  and its quadratic form.
* `lattice_step_matrix_posDef` proves strict positivity from additive generation.
-/

@[expose] public section

open Finset Matrix

namespace PercLib.Analysis

variable {d : ℕ}

/-- A real weighted sum of lattice step outer products is symmetric. -/
theorem lattice_step_matrix_isSymm (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ) :
    (Matrix.of fun i j : Fin d ↦ ∑ z ∈ S, p z * (z i : ℝ) * (z j : ℝ)).IsSymm := by
  refine Matrix.IsSymm.ext_iff.mpr fun i j ↦ ?_
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- The quadratic form of the weighted step matrix is the weighted sum of squared dot products. -/
theorem lattice_step_matrix_quadratic_form (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ)
    (v : Fin d → ℝ) :
    let M := Matrix.of fun i j : Fin d ↦ ∑ z ∈ S, p z * (z i : ℝ) * (z j : ℝ)
    v ⬝ᵥ (M *ᵥ v) = ∑ z ∈ S, p z * (v ⬝ᵥ (fun i ↦ (z i : ℝ))) ^ 2 := by
  let w (z : Fin d → ℤ) (i : Fin d) : ℝ := z i
  let M := Matrix.of fun i j : Fin d ↦ ∑ z ∈ S, p z * w z i * w z j
  change v ⬝ᵥ (M *ᵥ v) = ∑ z ∈ S, p z * (v ⬝ᵥ w z) ^ 2
  have hM : M = ∑ z ∈ S, p z • Matrix.vecMulVec (w z) (w z) := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_assoc]
  rw [hM, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    dotProduct_comm (w z) v, pow_two]

/-- Positive weights on a generating finite set give a positive-definite step matrix. -/
theorem lattice_step_matrix_posDef (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ)
    (hp : ∀ z ∈ S, 0 < p z)
    (hgen : AddSubgroup.closure (S : Set (Fin d → ℤ)) = ⊤) :
    (Matrix.of fun i j : Fin d ↦ ∑ z ∈ S, p z * (z i : ℝ) * (z j : ℝ)).PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · exact Matrix.isHermitian_iff_isSymm.mpr (lattice_step_matrix_isSymm S p)
  rw [show star v = v by ext i; simp, lattice_step_matrix_quadratic_form]
  let ψ : (Fin d → ℤ) →+ ℝ :=
    { toFun := fun z ↦ v ⬝ᵥ (fun i ↦ (z i : ℝ))
      map_zero' := by simp [dotProduct]
      map_add' := by
        intro x y
        simp only [dotProduct, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib] }
  change 0 < ∑ z ∈ S, p z * ψ z ^ 2
  by_contra! hle
  have hzero (z : Fin d → ℤ) (hz : z ∈ S) : ψ z = 0 := by
    by_contra hn
    have hpos : 0 < p z * ψ z ^ 2 := mul_pos (hp z hz) (sq_pos_of_ne_zero hn)
    have hterm : p z * ψ z ^ 2 ≤ ∑ y ∈ S, p y * ψ y ^ 2 :=
      single_le_sum (fun y hy ↦ mul_nonneg (hp y hy).le (sq_nonneg _)) hz
    exact (not_lt_of_ge hle) (hpos.trans_le hterm)
  have hker : AddSubgroup.closure (S : Set (Fin d → ℤ)) ≤ ψ.ker := by
    rw [AddSubgroup.closure_le]
    exact fun z hz ↦ AddMonoidHom.mem_ker.mpr (hzero z hz)
  rw [hgen] at hker
  apply hv
  ext i
  have hi : Pi.single i (1 : ℤ) ∈ ψ.ker := hker (by simp)
  simpa [ψ, dotProduct, Pi.single_apply, mul_ite] using AddMonoidHom.mem_ker.mp hi

end PercLib.Analysis
