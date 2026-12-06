/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Perm
public import PercLib.Probability.HigherCorrelation

/-!
# Square-free coefficients for higher correlations

The exponent of a square-free monomial is the finitely supported indicator of its variables.
In a power of the polynomial of nonempty block moments, a term contributes to
the square-free coefficient only when its blocks partition the target set.
Ordering the blocks accounts for the factorial in the exponential coefficient.

## Main results

* `sum_ordered_blocks_of_squarefree_exponent` groups ordered block families by partition.
* `coeff_pow_sum_block_monomial` computes the square-free coefficient in each power.
* `coeff_one_sub_truncated_exp_eq_higherCorrelation` identifies the exponential coefficient
  with the higher correlation.
-/

@[expose] public section

open Finset MeasureTheory MvPolynomial

namespace PercLib

variable {ι : Type*} [DecidableEq ι]

private theorem squarefree_exponent_apply (s : Finset ι) (x : ι) :
    (Finsupp.indicator s (fun _ _ => (1 : ℕ))) x = if x ∈ s then 1 else 0 := by
  simp [Finsupp.indicator_apply]

private theorem sum_squarefree_exponent_eq_iff {α : Type*} [Fintype α]
    (t : α → Finset ι) (s : Finset ι) :
    (∑ j, Finsupp.indicator (t j) (fun _ _ => (1 : ℕ))) =
      Finsupp.indicator s (fun _ _ => (1 : ℕ)) ↔
      ∀ x, #(univ.filter fun j => x ∈ t j) = if x ∈ s then 1 else 0 := by
  rw [Finsupp.ext_iff]
  have he (x : ι) : (∑ j, Finsupp.indicator (t j) (fun _ _ => (1 : ℕ))) x =
      #(univ.filter fun j => x ∈ t j) := by
    rw [Finsupp.finsetSum_apply]
    simp only [squarefree_exponent_apply, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  simp only [he, squarefree_exponent_apply]

private theorem exists_finpartition_of_sum_squarefree_exponent {α : Type*} [Fintype α]
    (s : Finset ι) (t : α → Finset ι) (ht : ∀ j, (t j).Nonempty)
    (hexp : (∑ j, Finsupp.indicator (t j) (fun _ _ => (1 : ℕ))) =
      Finsupp.indicator s (fun _ _ => (1 : ℕ))) :
    ∃ P : Finpartition s, univ.image t = P.parts ∧ Function.Injective t := by
  classical
  have hcount := (sum_squarefree_exponent_eq_iff t s).mp hexp
  have hsub (j : α) : t j ⊆ s := by
    intro x hx
    by_contra hxs
    have hj : j ∈ univ.filter (fun l => x ∈ t l) := mem_filter.mpr ⟨mem_univ _, hx⟩
    have hpos := card_pos.mpr ⟨j, hj⟩
    exact (Nat.ne_of_gt hpos) (by simpa [hxs] using hcount x)
  have hunique (x : ι) (hx : x ∈ s) : ∃! j, x ∈ t j := by
    have hcard : #(univ.filter (fun j => x ∈ t j)) = 1 := by
      simpa [hx] using hcount x
    obtain ⟨j, hj⟩ := card_eq_one.mp hcard
    have heq (i : α) : x ∈ t i ↔ i = j := by
      rw [← mem_singleton, ← hj, mem_filter]
      simp
    exact ⟨j, (heq j).mpr rfl, fun i hi => (heq i).mp hi⟩
  refine ⟨Finpartition.ofExistsUnique (univ.image t) ?_ ?_ ?_, rfl, ?_⟩
  · intro B hB
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact hsub j
  · intro x hx
    obtain ⟨j, hj, hu⟩ := hunique x hx
    refine ⟨t j, ⟨mem_image_of_mem t (mem_univ j), hj⟩, ?_⟩
    intro B hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB.1
    exact congrArg t (hu i hB.2)
  · intro hempty
    obtain ⟨j, _, hj⟩ := mem_image.mp hempty
    exact (ht j).ne_empty hj
  · intro i j h
    obtain ⟨x, hx⟩ := ht i
    exact (hunique x (hsub i hx)).unique hx (h ▸ hx)

private theorem sum_squarefree_exponents_of_equiv_parts {α : Type*} [Fintype α]
    {s : Finset ι} (P : Finpartition s) (e : α ≃ P.parts) :
    (∑ j, Finsupp.indicator (e j).val (fun _ _ => (1 : ℕ))) =
      Finsupp.indicator s (fun _ _ => (1 : ℕ)) := by
  classical
  rw [sum_squarefree_exponent_eq_iff]
  intro x
  split_ifs with hx
  · obtain ⟨B, hB, hunique⟩ := P.existsUnique_mem hx
    let j := e.symm ⟨B, hB.1⟩
    apply card_eq_one.mpr
    refine ⟨j, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi
      have he : (e i).val = B := hunique _ ⟨(e i).property, hi⟩
      apply e.injective
      simpa [j] using (Subtype.ext he : e i = ⟨B, hB.1⟩)
    · rintro rfl
      simpa [j] using hB.2
  · apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr fun j hj => hx ?_
    exact P.le (e j).property (mem_filter.mp hj).2

/-- Nonempty blocks with the target square-free exponent are counted once per
ordering of the parts of their underlying partition. -/
theorem sum_ordered_blocks_of_squarefree_exponent (s : Finset ι) (k : ℕ)
    (w : Finset ι → ℝ) :
    ∑ t ∈ (Fintype.piFinset (fun _ : Fin k => s.powerset.erase ∅)).filter
        (fun t => (∑ j, Finsupp.indicator (t j) (fun _ _ => (1 : ℕ))) =
          Finsupp.indicator s (fun _ _ => (1 : ℕ))), ∏ j, w (t j) =
      ∑ P : Finpartition s, if #P.parts = k then (k.factorial : ℝ) *
        ∏ B ∈ P.parts, w B else 0 := by
  classical
  let T := (Fintype.piFinset (fun _ : Fin k => s.powerset.erase ∅)).filter
    (fun t => (∑ j, Finsupp.indicator (t j) (fun _ _ => (1 : ℕ))) =
      Finsupp.indicator s (fun _ _ => (1 : ℕ)))
  let S := Σ P : Finpartition s, Fin k ≃ P.parts
  let blocks (x : S) (j : Fin k) := (x.2 j).val
  have order_mem (x : S) : blocks x ∈ T := by
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr ?_, sum_squarefree_exponents_of_equiv_parts x.1 x.2⟩
    intro j
    exact mem_erase.mpr ⟨(x.1.nonempty_of_mem_parts (x.2 j).property).ne_empty,
      mem_powerset.mpr (x.1.le (x.2 j).property)⟩
  let order (x : S) : T := ⟨blocks x, order_mem x⟩
  have image_blocks (x : S) : univ.image (blocks x) = x.1.parts := by
    ext B
    constructor
    · intro hB
      obtain ⟨j, _, rfl⟩ := mem_image.mp hB
      exact (x.2 j).property
    · intro hB
      exact mem_image.mpr ⟨x.2.symm ⟨B, hB⟩, mem_univ _, by simp [blocks]⟩
  have order_inj : Function.Injective order := by
    intro x y h
    have hb : blocks x = blocks y := congrArg Subtype.val h
    have hP : x.1 = y.1 := Finpartition.ext ((image_blocks x).symm.trans
      ((congrArg (univ.image ·) hb).trans (image_blocks y)))
    rcases x with ⟨P, e⟩
    rcases y with ⟨Q, f⟩
    change P = Q at hP
    subst Q
    suffices e = f by rw [this]
    exact Equiv.ext fun j => Subtype.ext (congrFun hb j)
  have order_surj : Function.Surjective order := by
    intro t
    obtain ⟨ht, hexp⟩ := mem_filter.mp t.property
    have hnonempty (j : Fin k) : (t.val j).Nonempty :=
      nonempty_iff_ne_empty.mpr (mem_erase.mp (Fintype.mem_piFinset.mp ht j)).1
    obtain ⟨P, hP, hinj⟩ :=
      exists_finpartition_of_sum_squarefree_exponent s t.val hnonempty hexp
    let f (j : Fin k) : P.parts :=
      ⟨t.val j, hP ▸ mem_image_of_mem t.val (mem_univ j)⟩
    have hf : Function.Bijective f := by
      refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
      intro B
      have hB : B.val ∈ univ.image t.val := hP.symm ▸ B.property
      obtain ⟨j, _, hj⟩ := mem_image.mp hB
      exact ⟨j, Subtype.ext hj⟩
    exact ⟨⟨P, Equiv.ofBijective f hf⟩, Subtype.ext rfl⟩
  change (∑ t ∈ T, ∏ j, w (t j)) = _
  rw [← sum_coe_sort]
  let e := Equiv.ofBijective order ⟨order_inj, order_surj⟩
  calc
    (∑ t : T, ∏ j, w (t.val j)) = ∑ x : S, ∏ j, w (blocks x j) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = ∑ P : Finpartition s, ∑ _ : Fin k ≃ P.parts, ∏ B ∈ P.parts, w B := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun P _ => sum_congr rfl fun f _ => ?_
      rw [← prod_coe_sort (s := P.parts) (f := w)]
      exact Fintype.prod_equiv f (fun j => w (f j).val) (fun B => w B.val) (fun _ => rfl)
    _ = _ := by
      refine sum_congr rfl fun P _ => ?_
      split_ifs with h
      · let f : Fin k ≃ P.parts := Fintype.equivOfCardEq (by simpa using h.symm)
        rw [sum_const, card_univ, Fintype.card_equiv f, Fintype.card_fin, nsmul_eq_mul]
      · have : IsEmpty (Fin k ≃ P.parts) :=
          ⟨fun f => h (by simpa using (Fintype.card_congr f).symm)⟩
        simp

/-- The coefficient of the target square-free monomial in the power of a
weighted sum of nonempty block monomials. -/
theorem coeff_pow_sum_block_monomial (s : Finset ι) (k : ℕ) (w : Finset ι → ℝ) :
    AddMonoidAlgebra.coeff
        ((∑ B ∈ s.powerset.erase ∅, monomial (Finsupp.indicator B (fun _ _ => (1 : ℕ)))
          (w B)) ^ k) (Finsupp.indicator s (fun _ _ => (1 : ℕ))) =
      ∑ P : Finpartition s, if #P.parts = k then (k.factorial : ℝ) *
        ∏ B ∈ P.parts, w B else 0 := by
  classical
  rw [Finset.sum_pow', coeff_sum]
  simp_rw [← monomial_sum_prod, coeff_monomial]
  rw [← sum_filter]
  exact sum_ordered_blocks_of_squarefree_exponent s k w

/-- The coefficient of the square-free monomial on a nonempty set in one
minus the truncated exponential of the negative block-moment polynomial. -/
theorem coeff_one_sub_truncated_exp_block_moments (s : Finset ι) (hs : s.Nonempty)
    (m : Finset ι → ℝ) :
    let H := -(∑ B ∈ s.powerset.erase ∅,
      monomial (Finsupp.indicator B (fun _ _ => (1 : ℕ))) (((#B - 1).factorial : ℝ) * m B))
    AddMonoidAlgebra.coeff
        (1 - ∑ k ∈ range (#s + 1), ((k.factorial : ℝ)⁻¹) • H ^ k)
        (Finsupp.indicator s (fun _ _ => (1 : ℕ))) =
      ∑ P : Finpartition s, (-1 : ℝ) ^ (#P.parts - 1) *
        ∏ B ∈ P.parts, (((#B - 1).factorial : ℝ) * m B) := by
  classical
  intro H
  let w (B : Finset ι) := ((#B - 1).factorial : ℝ) * m B
  have hH : H = ∑ B ∈ s.powerset.erase ∅,
      monomial (Finsupp.indicator B (fun _ _ => (1 : ℕ))) (-w B) := by
    change -(∑ B ∈ s.powerset.erase ∅,
      monomial (Finsupp.indicator B (fun _ _ => (1 : ℕ))) (w B)) = _
    simp only [map_neg, sum_neg_distrib]
  have hzero : (0 : ι →₀ ℕ) ≠ (Finsupp.indicator s (fun _ _ => (1 : ℕ))) := by
    obtain ⟨x, hx⟩ := hs
    intro h
    have hx' := congrArg (fun d : ι →₀ ℕ => d x) h
    simp [hx] at hx'
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_one, ite_eq_right hzero, zero_sub,
    coeff_sum]
  simp_rw [hH, coeff_smul, coeff_pow_sum_block_monomial, smul_eq_mul, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun P _ => ?_
  simp_rw [mul_ite, mul_zero]
  have hPmem : #P.parts ∈ range (#s + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [sum_eq_single_of_mem #P.parts hPmem (fun k _ hk => ite_eq_right (Ne.symm hk)),
    ite_eq_left rfl]
  have hfac : ((#P.parts).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have hPpos : 0 < #P.parts := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨B, hB, _⟩ := P.exists_mem hx
    exact card_pos.mpr ⟨B, hB⟩
  have hsign : -((-1 : ℝ) ^ #P.parts) = (-1 : ℝ) ^ (#P.parts - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hPpos]
    rw [pow_succ]
    ring
  have hprod : (∏ B ∈ P.parts, -w B) = (-1 : ℝ) ^ #P.parts * ∏ B ∈ P.parts, w B := by
    calc
      _ = ∏ B ∈ P.parts, (-1 : ℝ) * w B :=
        prod_congr rfl fun B _ => (neg_one_mul (w B)).symm
      _ = _ := by rw [prod_mul_distrib, prod_const]
  rw [hprod, ← neg_mul, hsign]

/-- With the block moments given by the Bochner integrals of the products,
the finite square-free coefficient is the higher correlation. -/
theorem coeff_one_sub_truncated_exp_eq_higherCorrelation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ) :
    let H := -(∑ B ∈ s.powerset.erase ∅,
      monomial (Finsupp.indicator B (fun _ _ => (1 : ℕ)))
        (((#B - 1).factorial : ℝ) * ∫ ω, ∏ i ∈ B, f i ω ∂μ))
    AddMonoidAlgebra.coeff
        (1 - ∑ k ∈ range (#s + 1), ((k.factorial : ℝ)⁻¹) • H ^ k)
        (Finsupp.indicator s (fun _ _ => (1 : ℕ))) =
      higherCorrelation μ s f :=
  coeff_one_sub_truncated_exp_block_moments s hs (fun B => ∫ ω, ∏ i ∈ B, f i ω ∂μ)

end PercLib
