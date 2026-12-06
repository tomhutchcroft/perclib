/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import PercLib.Probability.HigherCorrelation
public import PercLib.Combinatorics.Finpartition.Defs

/-!
# Square-free coefficients and higher correlations

The coefficient of a square-free monomial in a truncated exponential records
the weighted sum over finite partitions of its variables.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial

namespace PercLib

variable {ι : Type*} [DecidableEq ι]

/-- The coefficient of a product of square-free block monomials is determined by
the sum of the block incidence functions. -/
theorem coeff_prod_block_monomials {τ : Type*} [Fintype τ]
    (B : τ → Finset ι) (c : τ → ℝ) (d : ι →₀ ℕ) :
    (∏ t, (C (c t) * ∏ i ∈ B t, (X i : MvPolynomial ι ℝ))).coeff d =
      if (∑ t, Finsupp.indicator (B t) (fun _ _ => 1)) = d then ∏ t, c t else 0 := by
  classical
  have hprod :
      (∏ t, (C (c t) * ∏ i ∈ B t, (X i : MvPolynomial ι ℝ))) =
        monomial (∑ t, Finsupp.indicator (B t) (fun _ _ => 1)) (∏ t, c t) := by
    calc
      _ = ∏ t, monomial (Finsupp.indicator (B t) (fun _ _ => 1)) (c t) := by
        apply Finset.prod_congr rfl
        intro t ht
        have hX : (∏ i ∈ B t, (X i : MvPolynomial ι ℝ)) =
            ∏ i ∈ B t, (X i : MvPolynomial ι ℝ) ^ (1 : ℕ) := by simp
        rw [hX, prod_X_pow (fun _ => 1) (B t)]
        simp only [C_mul_monomial, mul_one]
      _ = _ := (monomial_sum_prod (univ : Finset τ)
        (fun t => Finsupp.indicator (B t) (fun _ _ => 1)) c).symm
  rw [hprod, coeff_monomial]

/-- Expand a power of a finite square-free block sum at an arbitrary exponent. -/
theorem coeff_pow_block_sum {τ : Type*} [Fintype τ]
    (B : τ → Finset ι) (c : τ → ℝ) (k : ℕ) (d : ι →₀ ℕ) :
    ((∑ t, C (c t) * ∏ i ∈ B t, (X i : MvPolynomial ι ℝ)) ^ k).coeff d =
      ∑ f : Fin k → τ,
        if (∑ j, Finsupp.indicator (B (f j)) (fun _ _ => 1)) = d then
          ∏ j, c (f j) else 0 := by
  classical
  rw [Fintype.sum_pow, coeff_sum]
  refine Finset.sum_congr rfl ?_
  intro f hf
  rw [coeff_prod_block_monomials]

/-- A tuple of block indicators sums to the indicator of the finite set exactly when every
point of it occurs in one block and points outside it occur in none. -/
theorem block_incidence_eq_indicator_iff {κ : Type*} [Fintype κ]
    (B : κ → Finset ι) (s : Finset ι) :
    (∑ j, Finsupp.indicator (B j) (fun _ _ => 1)) =
        Finsupp.indicator s (fun _ _ => 1) ↔
      ∀ x, (Finset.univ.filter fun j => x ∈ B j).card = if x ∈ s then 1 else 0 := by
  classical
  constructor
  · intro h x
    have hx := congrArg (fun d : ι →₀ ℕ => d x) h
    simpa [Finsupp.indicator, Finset.sum_boole] using hx
  · intro h
    ext x
    simpa [Finsupp.indicator, Finset.sum_boole] using h x

/-- A tuple satisfying the square-free incidence condition induces a finpartition
whose parts are its selected blocks. -/
theorem finpartition_of_block_incidence {κ : Type*} [Fintype κ]
    (B : κ → Finset ι) (s : Finset ι)
    (hB : ∀ j, B j ⊆ s) (hne : ∀ j, (B j).Nonempty)
    (hinc : (∑ j, Finsupp.indicator (B j) (fun _ _ => 1)) =
      Finsupp.indicator s (fun _ _ => 1)) :
    ∃ P : Finpartition s, P.parts = Finset.univ.image B := by
  classical
  refine ⟨Finpartition.ofExistsUnique (Finset.univ.image B) ?_ ?_ ?_, rfl⟩
  · intro t ht x hx
    rcases Finset.mem_image.mp ht with ⟨j, -, rfl⟩
    exact hB j hx
  · intro x hx
    have hcard := (block_incidence_eq_indicator_iff B s).mp hinc x
    simp only [hx, ite_true] at hcard
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hjmem : j ∈ Finset.univ.filter fun j => x ∈ B j := by
      rw [hj]
      simp
    have hxj : x ∈ B j := (Finset.mem_filter.mp hjmem).2
    refine ⟨B j, ?_, ?_⟩
    · exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxj⟩
    · intro t ht
      rcases ht with ⟨htmem, hxt⟩
      rcases Finset.mem_image.mp htmem with ⟨j', -, rfl⟩
      have hj'mem : j' ∈ Finset.univ.filter fun j => x ∈ B j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩
      have : j' = j := by
        rw [hj] at hj'mem
        simpa using hj'mem
      simp [this]
  · intro hempty
    rcases Finset.mem_image.mp hempty with ⟨j, -, h⟩
    exact (hne j).ne_empty h

/-- Under the square-free incidence condition, distinct tuple indices select
distinct blocks. -/
theorem block_injective_of_incidence {κ : Type*} [Fintype κ]
    (B : κ → Finset ι) (s : Finset ι)
    (hB : ∀ j, B j ⊆ s) (hne : ∀ j, (B j).Nonempty)
    (hinc : (∑ j, Finsupp.indicator (B j) (fun _ _ => 1)) =
      Finsupp.indicator s (fun _ _ => 1)) :
    Function.Injective B := by
  classical
  intro j j' hEq
  by_contra hne'
  obtain ⟨x, hx⟩ := hne j
  have hxs : x ∈ s := hB j hx
  have hcard := (block_incidence_eq_indicator_iff B s).mp hinc x
  simp only [hxs, ite_true] at hcard
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  have hjmem : j ∈ Finset.univ.filter fun i => x ∈ B i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hj'mem : j' ∈ Finset.univ.filter fun i => x ∈ B i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hx⟩
  rw [hj₀] at hjmem hj'mem
  have hj : j = j₀ := Finset.mem_singleton.mp hjmem
  have hj' : j' = j₀ := Finset.mem_singleton.mp hj'mem
  exact hne' (hj.trans hj'.symm)

/-- Consequently, the image of an incident tuple has one part per tuple index. -/
theorem card_image_of_block_incidence {κ : Type*} [Fintype κ]
    (B : κ → Finset ι) (s : Finset ι)
    (hB : ∀ j, B j ⊆ s) (hne : ∀ j, (B j).Nonempty)
    (hinc : (∑ j, Finsupp.indicator (B j) (fun _ _ => 1)) =
      Finsupp.indicator s (fun _ _ => 1)) :
    (Finset.univ.image B).card = Fintype.card κ := by
  classical
  change (Finset.univ.image B).card = (Finset.univ : Finset κ).card
  rw [Finset.card_image_iff]
  intro j _ j' _ h
  exact block_injective_of_incidence B s hB hne hinc h

end PercLib

end
