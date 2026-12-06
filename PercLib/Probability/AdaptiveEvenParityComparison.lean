/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Prod
public import PercLib.Probability.SectionComparison

/-! # Adaptive even-parity sampling

Each pair of coordinates of a bit triple has the same uniform law under the even-parity
and independent laws. An increasing three-event section has at least as much mass under
the independent law. The sampling-tree section comparison transports these two facts
to the law of the whole configuration.
-/

@[expose] public section

open Finset Function MeasureTheory Set
open scoped ENNReal

namespace PercLib.Probability

/-- The normalized even-parity, independent triple, and fair bit laws exist. -/
theorem exists_evenParityTriple_and_uniform_laws :
    ∃ (η π : PMF (Bool × Bool × Bool)) (fair : PMF Bool),
      (∀ w, η w = if w.2.2 = xor w.1 w.2.1 then ENNReal.ofReal (1 / 4) else 0) ∧
      (∀ w, π w = ENNReal.ofReal (1 / 8)) ∧ (∀ w, fair w = ENNReal.ofReal (1 / 2)) := by
  let ηr : Bool × Bool × Bool → ℝ := fun w => if w.2.2 = xor w.1 w.2.1 then 1 / 4 else 0
  have hη : (∑ w, ENNReal.ofReal (ηr w)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => by dsimp [ηr]; split <;> positivity)]
    norm_num [ηr, Fintype.sum_prod_type, Fintype.sum_bool]
  have hπ : (∑ _w : Bool × Bool × Bool, ENNReal.ofReal (1 / 8)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool]
  have hf : (∑ _w : Bool, ENNReal.ofReal (1 / 2)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    norm_num [Fintype.sum_bool]
  refine ⟨PMF.ofFintype _ hη, PMF.ofFintype _ hπ, PMF.ofFintype _ hf,
    ?_, fun _ => rfl, fun _ => rfl⟩
  intro w
  simp only [PMF.ofFintype_apply, ηr]
  split <;> simp

variable (η π : PMF (Bool × Bool × Bool)) (fair : PMF Bool)
  (hη : ∀ w, η w = if w.2.2 = xor w.1 w.2.1 then ENNReal.ofReal (1 / 4) else 0)
  (hπ : ∀ w, π w = ENNReal.ofReal (1 / 8)) (hf : ∀ w, fair w = ENNReal.ofReal (1 / 2))

include hη hπ in
private theorem parity_pair_sum (i j : Fin 3) (hij : i ≠ j) (f : Bool → Bool → ℝ≥0∞) :
    let bit := fun (i : Fin 3) (w : Bool × Bool × Bool) => ![w.1, w.2.1, w.2.2] i
    ∑ w, η w * f (bit i w) (bit j w) = ∑ w, π w * f (bit i w) (bit j w) := by
  intro bit
  have hweight : (4 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ + (8 : ℝ≥0∞)⁻¹ := by
    have h : ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
    simpa using h
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    simp [Fintype.sum_prod_type, hη, hπ, bit]
    simp only [hweight, add_mul]
    ring

private theorem upperSet_bool_cases {A : Set Bool} (hA : IsUpperSet A) :
    A = ∅ ∨ A = {true} ∨ A = univ := by
  by_cases h0 : false ∈ A
  · have h1 := hA (by decide : false ≤ true) h0
    exact Or.inr (Or.inr (by ext b; cases b <;> simp [h0, h1]))
  · by_cases h1 : true ∈ A
    · exact Or.inr (Or.inl (by ext b; cases b <;> simp [h0, h1]))
    · exact Or.inl (by ext b; cases b <;> simp [h0, h1])

include hη hπ in
open Classical in
private theorem parity_triple_sum_le {A B C : Set Bool} (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hC : IsUpperSet C) :
    ∑ w, η w * (if w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C then 1 else 0)
      ≤ ∑ w, π w * (if w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C then 1 else 0) := by
  let ηr : Bool × Bool × Bool → ℝ := fun w =>
    if w.2.2 = xor w.1 w.2.1 then 1 / 4 else 0
  let g : Bool × Bool × Bool → ℝ := fun w =>
    if w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C then 1 else 0
  have hg (w) : 0 ≤ g w := by dsimp [g]; split <;> positivity
  have hηr (w) : 0 ≤ ηr w := by dsimp [ηr]; split <;> positivity
  have heven : (∑ w, η w * (if w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C then 1 else 0)) =
      ENNReal.ofReal (∑ w, ηr w * g w) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (hηr w) (hg w))]
    refine sum_congr rfl fun w _ => ?_
    rw [ENNReal.ofReal_mul (hηr w), hη]
    dsimp [ηr, g]
    split <;> split <;> simp_all
  have hind : (∑ w, π w * (if w.1 ∈ A ∧ w.2.1 ∈ B ∧ w.2.2 ∈ C then 1 else 0)) =
      ENNReal.ofReal (∑ w, (1 / 8) * g w) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (by positivity) (hg w))]
    refine sum_congr rfl fun w _ => ?_
    rw [ENNReal.ofReal_mul (by positivity), hπ]
    dsimp [g]
    split <;> simp_all
  rw [heven, hind]
  apply ENNReal.ofReal_le_ofReal
  rcases upperSet_bool_cases hA with rfl | rfl | rfl <;>
    rcases upperSet_bool_cases hB with rfl | rfl | rfl <;>
    rcases upperSet_bool_cases hC with rfl | rfl | rfl <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, ηr, g]

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
private theorem bitConfiguration_update (i : Fin 3) (z : E → Bool × Bool × Bool)
    (e : E) (w : Bool × Bool × Bool) :
    let read := fun (j : Fin 3) (x : E → Bool × Bool × Bool) (a : E) =>
      ![(x a).1, (x a).2.1, (x a).2.2] j
    read i (update z e w) = update (read i z) e (![w.1, w.2.1, w.2.2] i) := by
  intro read
  funext f
  by_cases h : f = e
  · subst f
    simp [read]
  · simp [read, update_of_ne h]

omit [Fintype E] in
private theorem isUpperSet_update_bit (z : E → Bool) (e : E) {U : Set (E → Bool)}
    (hU : IsUpperSet U) : IsUpperSet {b : Bool | update z e b ∈ U} := by
  intro a b hab ha
  apply hU _ ha
  intro f
  by_cases h : f = e
  · subst f
    simpa only [update_self] using hab
  · simp only [update_of_ne h, le_refl]

include hπ hf in
omit [DecidableEq E] in
private theorem uniformTriple_product_rect (U V W : Set (E → Bool)) :
    let bitConfiguration := fun (i : Fin 3) (z : E → Bool × Bool × Bool) (e : E) =>
      ![(z e).1, (z e).2.1, (z e).2.2] i
    Measure.pi (fun _ : E => π.toMeasure)
        {z | bitConfiguration 0 z ∈ U ∧ bitConfiguration 1 z ∈ V ∧ bitConfiguration 2 z ∈ W}
      = Measure.pi (fun _ : E => fair.toMeasure) U *
        Measure.pi (fun _ : E => fair.toMeasure) V *
        Measure.pi (fun _ : E => fair.toMeasure) W := by
  intro bitConfiguration
  classical
  let μ := Measure.pi (fun _ : E => fair.toMeasure)
  let ν := Measure.pi (fun _ : E => π.toMeasure)
  let transpose : (E → Bool × Bool × Bool) → (E → Bool) × (E → Bool) × (E → Bool) :=
    fun z => (bitConfiguration 0 z, bitConfiguration 1 z, bitConfiguration 2 z)
  have htranspose : ν.map transpose = μ.prod (μ.prod μ) := by
    apply Measure.ext_of_singleton
    intro a
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have hpre : transpose ⁻¹' {a} = {fun e => (a.1 e, a.2.1 e, a.2.2 e)} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, transpose]
      constructor
      · intro h
        funext e
        exact Prod.ext (congrFun (congrArg Prod.fst h) e)
          (Prod.ext (congrFun (congrArg (fun p => p.2.1) h) e)
            (congrFun (congrArg (fun p => p.2.2) h) e))
      · rintro rfl
        rfl
    rw [hpre, show ({a} : Set ((E → Bool) × (E → Bool) × (E → Bool))) =
      {a.1} ×ˢ ({a.2.1} ×ˢ {a.2.2}) by ext b; simp [Prod.ext_iff]]
    simp only [μ, ν, Measure.prod_prod, Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      hπ, hf, ← Finset.prod_mul_distrib]
    congr 1
    funext
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have h := congrArg (fun m : Measure ((E → Bool) × (E → Bool) × (E → Bool)) =>
    m (U ×ˢ (V ×ˢ W))) htranspose
  rw [Measure.map_apply (measurable_of_finite _)
    (U.toFinite.measurableSet.prod (V.toFinite.measurableSet.prod W.toFinite.measurableSet)),
    Measure.prod_prod, Measure.prod_prod] at h
  exact h.trans (mul_assoc _ _ _).symm

include hπ hf in
omit [DecidableEq E] in
private theorem uniformTriple_map_pair (i j : Fin 3) (hij : i ≠ j) :
    let bitConfiguration := fun (i : Fin 3) (z : E → Bool × Bool × Bool) (e : E) =>
      ![(z e).1, (z e).2.1, (z e).2.2] i
    (Measure.pi (fun _ : E => π.toMeasure)).map
        (fun z => (bitConfiguration i z, bitConfiguration j z)) =
      (Measure.pi (fun _ : E => fair.toMeasure)).prod
        (Measure.pi (fun _ : E => fair.toMeasure)) := by
  intro bitConfiguration
  let μ := Measure.pi (fun _ : E => fair.toMeasure)
  let ν := Measure.pi (fun _ : E => π.toMeasure)
  let p := fun z : E → Bool × Bool × Bool => (bitConfiguration i z, bitConfiguration j z)
  have hp := measurable_of_finite p
  symm
  apply Measure.prod_eq
  intro U V hU hV
  rw [Measure.map_apply hp (hU.prod hV)]
  change ν {z | bitConfiguration i z ∈ U ∧ bitConfiguration j z ∈ V} = μ U * μ V
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · simpa [bitConfiguration, μ, ν] using
      uniformTriple_product_rect π fair hπ hf U V univ
  · simpa [bitConfiguration, μ, ν] using
      uniformTriple_product_rect π fair hπ hf U univ V
  · simpa [bitConfiguration, μ, ν, and_comm, mul_comm] using
      uniformTriple_product_rect π fair hπ hf V U univ
  · simpa [bitConfiguration, μ, ν] using
      uniformTriple_product_rect π fair hπ hf univ U V
  · simpa [bitConfiguration, μ, ν, and_comm, mul_comm] using
      uniformTriple_product_rect π fair hπ hf V univ U
  · simpa [bitConfiguration, μ, ν, and_comm, mul_comm] using
      uniformTriple_product_rect π fair hπ hf univ V U

section Sampling

include hη hπ hf

variable {ι : Type*} (σ : PMF ι)
    (t : ι → SamplingTree (fun _ : E => Bool × Bool × Bool) Finset.univ)
    (x : E → Bool × Bool × Bool)

/-- Each pair of distinct bit configurations has the product of two fair Boolean laws,
even though the coordinate order and the choice of coordinate law can be predictable. -/
theorem SamplingTree.map_pair_evenParityTriple (i j : Fin 3) (hij : i ≠ j) :
    let bitConfiguration := fun (i : Fin 3) (z : E → Bool × Bool × Bool) (e : E) =>
      ![(z e).1, (z e).2.1, (z e).2.2] i
    (PMF.toMeasure (σ.bind fun a => (t a).law (fun _ => η) (fun _ => π) x)).map
      (fun z => (bitConfiguration i z, bitConfiguration j z)) =
    (Measure.pi (fun _ : E => fair.toMeasure)).prod
      (Measure.pi (fun _ : E => fair.toMeasure)) := by
  intro bitConfiguration
  classical
  let μ := Measure.pi (fun _ : E => fair.toMeasure)
  let ν := Measure.pi (fun _ : E => π.toMeasure)
  let κ := (σ.bind fun a =>
    (t a).law (fun _ => η) (fun _ => π) x).toMeasure
  let p := fun z : E → Bool × Bool × Bool => (bitConfiguration i z, bitConfiguration j z)
  have hp := measurable_of_finite p
  have hup (i : Fin 3) (z : E → Bool × Bool × Bool) (e : E) (w : Bool × Bool × Bool) :
      bitConfiguration i (update z e w) =
        update (bitConfiguration i z) e (![w.1, w.2.1, w.2.2] i) :=
    bitConfiguration_update i z e w
  have hle (D : Set ((E → Bool) × (E → Bool))) (hD : MeasurableSet D) :
      (κ.map p) D ≤ (ν.map p) D := by
    rw [Measure.map_apply hp hD, Measure.map_apply hp hD]
    let A := p ⁻¹' D
    have hsec (e : E) (z : E → Bool × Bool × Bool) :
        ∑ w, η w * A.indicator 1 (update z e w) =
          ∑ w, π w * A.indicator 1 (update z e w) := by
      let f : Bool → Bool → ℝ≥0∞ := fun a b =>
        if (update (bitConfiguration i z) e a, update (bitConfiguration j z) e b) ∈ D
          then 1 else 0
      simpa only [A, p, Set.indicator_apply, Pi.one_apply, Set.mem_preimage,
        hup, f]
        using parity_pair_sum η π hη hπ i j hij f
    exact toMeasure_bind_law_le_measure_pi
      (fun _ : E => η) (fun _ : E => π) σ t x A fun e z => (hsec e z).le
  have hpκ : κ.map p = ν.map p := by
    have : IsProbabilityMeasure (κ.map p) := ⟨by
      rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
      exact measure_univ⟩
    have : IsProbabilityMeasure (ν.map p) := ⟨by
      rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
      exact measure_univ⟩
    ext D hD
    refine le_antisymm (hle D hD) ?_
    have hrev : 1 - (ν.map p) Dᶜ ≤ 1 - (κ.map p) Dᶜ := tsub_le_tsub_left (hle Dᶜ hD.compl) 1
    rw [← prob_compl_eq_one_sub hD.compl, ← prob_compl_eq_one_sub hD.compl,
      compl_compl] at hrev
    exact hrev
  change κ.map p = μ.prod μ
  rw [hpκ]
  exact uniformTriple_map_pair π fair hπ hf i j hij

/-- The adaptive probability of three increasing events lies between the even-parity
product probability and the product of the three fair Boolean probabilities. -/
theorem SamplingTree.evenParityTriple_bounds {U V W : Set (E → Bool)}
    (hU : IsUpperSet U) (hV : IsUpperSet V) (hW : IsUpperSet W) :
    let bitConfiguration := fun (i : Fin 3) (z : E → Bool × Bool × Bool) (e : E) =>
      ![(z e).1, (z e).2.1, (z e).2.2] i
    let A := {z | bitConfiguration 0 z ∈ U ∧ bitConfiguration 1 z ∈ V ∧ bitConfiguration 2 z ∈ W}
    let p := (σ.bind fun a =>
      (t a).law (fun _ => η) (fun _ => π) x).toMeasure A
    Measure.pi (fun _ : E => η.toMeasure) A ≤ p ∧
      p ≤ Measure.pi (fun _ : E => fair.toMeasure) U *
        Measure.pi (fun _ : E => fair.toMeasure) V *
        Measure.pi (fun _ : E => fair.toMeasure) W := by
  classical
  intro bitConfiguration A p
  have hup (i : Fin 3) (z : E → Bool × Bool × Bool) (e : E) (w : Bool × Bool × Bool) :
      bitConfiguration i (update z e w) =
        update (bitConfiguration i z) e (![w.1, w.2.1, w.2.2] i) :=
    bitConfiguration_update i z e w
  have hsec (e : E) (z : E → Bool × Bool × Bool) :
      ∑ w, η w * A.indicator 1 (update z e w) ≤
        ∑ w, π w * A.indicator 1 (update z e w) := by
    simpa [A, Set.indicator_apply, hup] using
      parity_triple_sum_le η π hη hπ (isUpperSet_update_bit (bitConfiguration 0 z) e hU)
        (isUpperSet_update_bit (bitConfiguration 1 z) e hV)
        (isUpperSet_update_bit (bitConfiguration 2 z) e hW)
  refine ⟨measure_pi_le_toMeasure_bind_law _ _ σ t x A hsec, ?_⟩
  exact (toMeasure_bind_law_le_measure_pi _ _ σ t x A hsec).trans
    (uniformTriple_product_rect π fair hπ hf U V W).le

end Sampling

end PercLib.Probability
