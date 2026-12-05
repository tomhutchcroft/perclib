/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.Cylinder
public import PercLib.Probability.DiscreteEntropy
public import PercLib.Probability.Exploration.Transcript
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Entropy of finite exploration transcripts

At a reachable prefix the next answer has the Bernoulli law of the fresh coordinate,
or is the deterministic cemetery answer if there is no next query.

## Main results

* `map_cond_next_answer_of_transcript_prefix`: the conditional next-answer law.
* `klDiv_cond_next_answer_of_transcript_prefix`: its relative entropy under two profiles.
* `klDiv_transcript_eq_sum_revealment`: the finite-depth chain rule in terms of revealment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace PercLib.Probability

noncomputable section

variable {I : Type*} {m : ℕ}

private theorem measurableSingletonClass_optionBool : MeasurableSingletonClass (Option Bool) := by
  constructor
  rintro (_ | b)
  · exact Option.measurableSet_none
  · simpa only [Set.image_singleton] using
      Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton b)

attribute [local instance] measurableSingletonClass_optionBool

open Classical in
private theorem prefix_eq_iff_of_deterministic
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    {n : ℕ} (hn : n ≤ m) (ω η : Set I) :
    (fun j : Fin n => X ω (Fin.castLE hn j)) = (fun j => X η (Fin.castLE hn j)) ↔
      ∀ (j : Fin n) (i : I), query η (Fin.castLE hn j) = some i → (i ∈ ω ↔ i ∈ η) := by
  constructor
  · intro h j i hi
    have hq := hdet ω η (Fin.castLE hn j) (fun k hk => by
      have hk' : k.val < j.val := hk
      exact congrFun h ⟨k.val, hk'.trans j.isLt⟩)
    have ha := congrFun h j
    rw [hanswer ω _, hanswer η _, hq, hi] at ha
    simpa only [Option.map_some, Option.some.injEq, decide_eq_decide] using ha
  · intro h
    funext j
    have hall : ∀ l < n, ∀ k : Fin n, k.val = l →
        X ω (Fin.castLE hn k) = X η (Fin.castLE hn k) := by
      intro l
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        intro hl k hkl
        have hq := hdet ω η (Fin.castLE hn k) (fun t ht => by
          have ht' : t.val < k.val := ht
          exact ih t.val (hkl ▸ ht') (ht'.trans k.isLt) ⟨t.val, ht'.trans k.isLt⟩ rfl)
        rw [hanswer ω _, hanswer η _, hq]
        cases he : query η (Fin.castLE hn k) with
        | none => rfl
        | some i => simp only [Option.map_some, h k i he]
    exact hall j.val j.isLt j rfl

open Classical in
private theorem prefix_cylinder
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    {n : ℕ} (hn : n ≤ m) (η : Set I) :
    let e := fun j : {j : Fin n // (query η (Fin.castLE hn j)).isSome} =>
      (query η (Fin.castLE hn j.1)).get j.2
    {ω | (fun j : Fin n => X ω (Fin.castLE hn j)) = (fun j => X η (Fin.castLE hn j))} =
      {ω | ∀ j, e j ∈ ω ↔ decide (e j ∈ η) = true} := by
  intro e
  ext ω
  simp only [mem_ofPred_eq, decide_eq_true_eq]
  rw [prefix_eq_iff_of_deterministic X query hdet hanswer hn ω η]
  constructor
  · intro h j
    apply h j.1 (e j)
    exact (Option.some_get _).symm
  · intro h j i hi
    have hj : (query η (Fin.castLE hn j)).isSome := by simp [hi]
    simpa [e, hi] using h ⟨j, hj⟩

private theorem prefix_query_injective
    (query : Set I → Fin m → Option I)
    (hfresh : ∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k)
    {n : ℕ} (hn : n ≤ m) (η : Set I) :
    Function.Injective (fun j : {j : Fin n // (query η (Fin.castLE hn j)).isSome} =>
      (query η (Fin.castLE hn j.1)).get j.2) := by
  intro a b hab
  apply Subtype.ext
  apply Fin.castLE_injective hn
  have ha := (Option.some_get a.2).symm
  have hb := (Option.some_get b.2).symm
  exact hfresh η _ _ _ ha (hb.trans (congrArg some hab.symm))

open Classical in
private theorem measurableSet_transcript_prefix
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    {n : ℕ} (hn : n ≤ m) (a : Fin n → Option Bool) :
    MeasurableSet {ω | (fun j : Fin n => X ω (Fin.castLE hn j)) = a} := by
  by_cases h : ∃ η, (fun j : Fin n => X η (Fin.castLE hn j)) = a
  · obtain ⟨η, rfl⟩ := h
    rw [prefix_cylinder X query hdet hanswer hn η, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    simp only [decide_eq_true_eq]
    by_cases hj : (query η (Fin.castLE hn j.1)).get j.2 ∈ η
    · simp only [hj, iff_true]
      exact measurableSet_mem _
    · simp only [hj, iff_false]
      exact (measurableSet_mem _).compl
  · have he : {ω | (fun j : Fin n => X ω (Fin.castLE hn j)) = a} = ∅ := by
      ext ω
      exact iff_false_intro (fun hω => h ⟨ω, hω⟩)
    rw [he]
    exact MeasurableSet.empty

open Classical in
private theorem measurable_transcript_prefix
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    {n : ℕ} (hn : n ≤ m) :
    Measurable (fun ω (j : Fin n) => X ω (Fin.castLE hn j)) := by
  classical
  intro s _
  have heq : (fun ω (j : Fin n) => X ω (Fin.castLE hn j)) ⁻¹' s =
      ⋃ a : s, {ω | (fun j : Fin n => X ω (Fin.castLE hn j)) = a.1} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, he⟩ => he.symm ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun a : s =>
    measurableSet_transcript_prefix X query hdet hanswer hn a.1

open Classical in
private theorem prodBernoulli_joint_transcript_next
    (p : I → unitInterval)
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    (hfresh : ∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k)
    {n : ℕ} (hn : n < m) (η : Set I) (b : Option Bool) :
    let C := {ω | (fun j : Fin n => X ω (Fin.castLE hn.le j)) =
      (fun j : Fin n => X η (Fin.castLE hn.le j))}
    let κ : Measure (Option Bool) := match query η ⟨n, hn⟩ with
      | none => Measure.dirac none
      | some i => bernoulliMeasure (some true) (some false) (p i)
    prodBernoulli p (C ∩ {ω | X ω ⟨n, hn⟩ = b}) = prodBernoulli p C * κ {b} := by
  classical
  intro C κ
  have hnext (ω : Set I) (hω : ω ∈ C) :
      X ω ⟨n, hn⟩ = (query η ⟨n, hn⟩).map (fun i => decide (i ∈ ω)) := by
    rw [hanswer]
    congr 1
    exact hdet ω η ⟨n, hn⟩ fun k hk => congrFun hω ⟨k.val, hk⟩
  cases hq : query η ⟨n, hn⟩ with
  | none =>
      have he : C ∩ {ω | X ω ⟨n, hn⟩ = b} = if b = none then C else ∅ := by
        ext ω
        by_cases hw : ω ∈ C
        · have hh := hnext ω hw
          rw [hq, Option.map_none] at hh
          simp [hw, hh, eq_comm]
        · simp [hw]
      rw [he]
      by_cases hb : b = none <;> simp [κ, hq, hb, MeasurableSet.singleton, eq_comm]
  | some i =>
      let e := fun k : {k : Fin n // (query η (Fin.castLE hn.le k)).isSome} =>
        (query η (Fin.castLE hn.le k.1)).get k.2
      have he : Function.Injective e := prefix_query_injective query hfresh hn.le η
      have hi : i ∉ Set.range e := by
        rintro ⟨k, hk⟩
        have hqe : query η (Fin.castLE hn.le k.1) = some (e k) :=
          (Option.some_get k.2).symm
        have hkl := hfresh η _ _ i (hk ▸ hqe) hq
        exact (Nat.ne_of_lt k.1.isLt) (congrArg Fin.val hkl)
      have hc : C = {ω | ∀ j, e j ∈ ω ↔ decide (e j ∈ η) = true} :=
        prefix_cylinder X query hdet hanswer hn.le η
      cases b with
      | none =>
          have h0 : C ∩ {ω | X ω ⟨n, hn⟩ = none} = ∅ := by
            ext ω
            simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false]
            refine iff_false_intro fun ⟨hw, hnone⟩ => ?_
            simpa [hq, hnone] using hnext ω hw
          rw [h0]
          simp [κ, hq, bernoulliMeasure_def]
      | some b =>
          let z : ((Set.range e)ᶜ : Set I) := ⟨i, hi⟩
          let B : Set (Set ((Set.range e)ᶜ : Set I)) := {ω | z ∈ ω ↔ b = true}
          have hB : MeasurableSet B := by
            cases b
            · simp only [B, Bool.false_eq_true, iff_false]
              exact (measurableSet_mem z).compl
            · simp [B, measurableSet_mem z]
          have hj : C ∩ {ω | X ω ⟨n, hn⟩ = some b} =
              {ω | (∀ j, e j ∈ ω ↔ decide (e j ∈ η) = true) ∧
                (Subtype.val ⁻¹' ω : Set ((Set.range e)ᶜ : Set I)) ∈ B} := by
            ext ω
            simp only [mem_inter_iff, mem_ofPred_eq]
            rw [show (∀ j, e j ∈ ω ↔ decide (e j ∈ η) = true) ↔ ω ∈ C from by
              rw [hc]
              rfl]
            apply and_congr_right
            intro hw
            rw [hnext ω hw, hq, Option.map_some, Option.some.injEq]
            change decide (i ∈ ω) = b ↔ (i ∈ ω ↔ b = true)
            cases b <;> simp
          have hbit : prodBernoulli p {ω | (Subtype.val ⁻¹' ω :
                Set ((Set.range e)ᶜ : Set I)) ∈ B} = κ {some b} := by
            change prodBernoulli p {ω | i ∈ ω ↔ b = true} = κ {some b}
            have h := prodBernoulli_transcript p (fun _ : Unit => i)
              (fun _ _ _ => Subsingleton.elim _ _) (fun _ => b)
            cases b <;> simpa [κ, hq, bernoulliMeasure_def] using h
          rw [hj, prodBernoulli_transcript_inter p e he _ B hB, hbit, hc,
            prodBernoulli_transcript p e he]

open Classical in
/-- At a positive-mass prefix the next answer is the original law of the fresh bit,
or the point mass at the cemetery symbol when no query is made. -/
theorem map_cond_next_answer_of_transcript_prefix
    (p : I → unitInterval)
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    (hfresh : ∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k)
    {n : ℕ} (hn : n < m) (η : Set I) :
    let C := {ω | (fun j : Fin n => X ω (Fin.castLE hn.le j)) =
      (fun j : Fin n => X η (Fin.castLE hn.le j))}
    prodBernoulli p C ≠ 0 →
    ((prodBernoulli p)[|C]).map (fun ω => X ω ⟨n, hn⟩) =
      (match query η ⟨n, hn⟩ with
        | none => Measure.dirac none
        | some i => bernoulliMeasure (some true) (some false) (p i)) := by
  classical
  intro C hC
  have hm : Measurable X := by
    convert measurable_transcript_prefix X query hdet hanswer (le_refl m) using 1
    funext ω j
    rw [Fin.castLE_refl]
  have hmeas : Measurable (fun ω => X ω ⟨n, hn⟩) := (measurable_pi_apply _).comp hm
  have hCm : MeasurableSet C :=
    measurableSet_transcript_prefix X query hdet hanswer hn.le _
  apply Measure.ext_iff_singleton.mpr
  intro b
  rw [Measure.map_apply hmeas (measurableSet_singleton b), cond_apply hCm]
  have hpre : (fun ω => X ω ⟨n, hn⟩) ⁻¹' {b} = {ω | X ω ⟨n, hn⟩ = b} := rfl
  rw [hpre, prodBernoulli_joint_transcript_next p X query hdet hanswer hfresh hn η b,
    ← mul_assoc, ENNReal.inv_mul_cancel hC (measure_ne_top _ _), one_mul]
  rfl

private theorem klDiv_some_bernoulli (p q : unitInterval) :
    klDiv (bernoulliMeasure (some true) (some false) p)
      (bernoulliMeasure (some true) (some false) q) =
    klDiv (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by
  apply le_antisymm
  · simpa only [map_bernoulliMeasure] using
      klDiv_map_le_of_countable (bernoulliMeasure true false p)
        (bernoulliMeasure true false q) some
  · simpa only [map_bernoulliMeasure, Option.getD_some] using
      klDiv_map_le_of_countable (bernoulliMeasure (some true) (some false) p)
        (bernoulliMeasure (some true) (some false) q) (fun b => b.getD false)

open Classical in
/-- The conditional entropy cost of the next answer is the cost of its queried coordinate,
and is zero at a halt. A coordinate with equal parameters also contributes zero. -/
theorem klDiv_cond_next_answer_of_transcript_prefix
    (q r : I → unitInterval)
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    (hfresh : ∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k)
    {n : ℕ} (hn : n < m) (η : Set I) :
    let C := {ω | (fun j : Fin n => X ω (Fin.castLE hn.le j)) =
      (fun j : Fin n => X η (Fin.castLE hn.le j))}
    prodBernoulli q C ≠ 0 → prodBernoulli r C ≠ 0 →
    klDiv (((prodBernoulli q)[|C]).map (fun ω => X ω ⟨n, hn⟩))
      (((prodBernoulli r)[|C]).map (fun ω => X ω ⟨n, hn⟩)) =
      (match query η ⟨n, hn⟩ with
      | none => 0
      | some i => klDiv (bernoulliMeasure true false (q i))
          (bernoulliMeasure true false (r i))) := by
  intro C hq hr
  rw [map_cond_next_answer_of_transcript_prefix q X query hdet hanswer hfresh hn η hq,
    map_cond_next_answer_of_transcript_prefix r X query hdet hanswer hfresh hn η hr]
  cases query η ⟨n, hn⟩
  · exact klDiv_self _
  · exact klDiv_some_bernoulli _ _

open Classical in
private theorem transcript_prefix_null
    (q r : I → unitInterval)
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    (hfresh : ∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k)
    (hparam : ∀ ω j i, query ω j = some i →
      (r i = 0 → q i = 0) ∧ (r i = 1 → q i = 1))
    {n : ℕ} (hn : n ≤ m) (a : Fin n → Option Bool)
    (h : prodBernoulli r {ω | (fun j : Fin n => X ω (Fin.castLE hn j)) = a} = 0) :
    prodBernoulli q {ω | (fun j : Fin n => X ω (Fin.castLE hn j)) = a} = 0 := by
  classical
  by_cases ha : ∃ η, (fun j : Fin n => X η (Fin.castLE hn j)) = a
  · obtain ⟨η, rfl⟩ := ha
    let e := fun j : {j : Fin n // (query η (Fin.castLE hn j)).isSome} =>
      (query η (Fin.castLE hn j.1)).get j.2
    have he : Function.Injective e := prefix_query_injective query hfresh hn η
    rw [prefix_cylinder X query hdet hanswer hn η, prodBernoulli_transcript _ e he] at h ⊢
    obtain ⟨j, hj, hz⟩ := Finset.prod_eq_zero_iff.mp h
    apply Finset.prod_eq_zero_iff.mpr
    refine ⟨j, hj, ?_⟩
    have hp := hparam η (Fin.castLE hn j.1) (e j) (Option.some_get j.2).symm
    have hzero (a : unitInterval) :
        ((unitInterval.toNNReal a : ℝ≥0∞) = 0) ↔ a = 0 := by
      rw [ENNReal.coe_eq_zero]
      constructor
      · intro h0
        exact Subtype.ext (congrArg (fun x : ℝ≥0 => (x : ℝ)) h0)
      · rintro rfl
        exact unitInterval.toNNReal_zero
    change (if decide (e j ∈ η) then _ else _) = 0 at hz ⊢
    by_cases hη : e j ∈ η
    · simp only [decide_eq_true_eq, hη, ite_true, hzero] at hz ⊢
      exact hp.1 hz
    · simp only [decide_eq_true_eq, hη, ite_false, hzero,
        unitInterval.symm_eq_zero] at hz ⊢
      exact hp.2 hz
  · have he : {ω | (fun j : Fin n => X ω (Fin.castLE hn j)) = a} = ∅ := by
      ext ω
      exact iff_false_intro (fun hω => ha ⟨ω, hω⟩)
    rw [he, measure_empty]

open Classical in
private theorem transcript_prefix_absolutelyContinuous
    (q r : I → unitInterval)
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    (hfresh : ∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k)
    (hparam : ∀ ω j i, query ω j = some i →
      (r i = 0 → q i = 0) ∧ (r i = 1 → q i = 1))
    {n : ℕ} (hn : n ≤ m) :
    let P := fun ω (j : Fin n) => X ω (Fin.castLE hn j)
    (prodBernoulli q).map P ≪ (prodBernoulli r).map P := by
  intro P s hs
  rw [measure_null_iff_singleton (Set.to_countable s)] at hs ⊢
  intro a ha
  have hm : Measurable P := measurable_transcript_prefix X query hdet hanswer hn
  have hz := hs a ha
  rw [Measure.map_apply hm (measurableSet_singleton a)] at hz ⊢
  exact transcript_prefix_null q r X query hdet hanswer hfresh hparam hn a hz

private theorem map_cond_snd_map_pair {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] [Countable B]
    (μ : Measure Ω) {f : Ω → A} {g : Ω → B} (hf : Measurable f) (hg : Measurable g)
    (a : A) :
    let ν := μ.map (fun ω => (f ω, g ω))
    (ν[|Prod.fst ⁻¹' {a}]).map Prod.snd = (μ[|f ⁻¹' {a}]).map g := by
  intro ν
  refine Measure.ext_iff_singleton.mpr fun b => ?_
  have ha := measurableSet_singleton a
  have hb := measurableSet_singleton b
  rw [Measure.map_apply measurable_snd hb, Measure.map_apply hg hb,
    cond_apply (measurable_fst ha), cond_apply (hf ha)]
  dsimp only [ν]
  rw [Measure.map_apply (hf.prodMk hg) (measurable_fst ha),
    Measure.map_apply (hf.prodMk hg) ((measurable_fst ha).inter (measurable_snd hb))]
  rfl

private theorem klDiv_map_snoc_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {n : ℕ}
    (F : Ω → Fin (n + 1) → Option Bool) (hF : Measurable F) :
    let G := fun ω => (Fin.init (F ω), F ω (Fin.last n))
    klDiv (μ.map F) (ν.map F) = klDiv (μ.map G) (ν.map G) := by
  intro G
  let f := fun a : Fin (n + 1) → Option Bool => (Fin.init a, a (Fin.last n))
  let g := fun a : (Fin n → Option Bool) × Option Bool =>
    Fin.snoc (α := fun _ => Option Bool) a.1 a.2
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_of_countable g
  have hG : Measurable G := hf.comp hF
  apply le_antisymm
  · have he : g ∘ G = F := funext fun ω => Fin.snoc_init_self (F ω)
    simpa only [Measure.map_map hg hG, he] using
      klDiv_map_le_of_countable (μ.map G) (ν.map G) g
  · simpa only [Measure.map_map hf hF, show f ∘ F = G from rfl] using
      klDiv_map_le_of_countable (μ.map F) (ν.map F) f

open Classical in
private theorem klDiv_transcript_succ
    (q r : I → unitInterval)
    (X : Set I → Fin m → Option Bool) (query : Set I → Fin m → Option I)
    (hdet : ∀ ω η j, (∀ k : Fin m, k < j → X ω k = X η k) → query ω j = query η j)
    (hanswer : ∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω)))
    (hfresh : ∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k)
    (hparam : ∀ ω j i, query ω j = some i →
      (r i = 0 → q i = 0) ∧ (r i = 1 → q i = 1))
    {n : ℕ} (hn : n < m) (cost : (Fin n → Option Bool) → ℝ≥0∞) :
    let P := fun ω (j : Fin n) => X ω (Fin.castLE hn.le j)
    let F := fun ω (j : Fin (n + 1)) => X ω (Fin.castLE hn j)
    (∀ ω, cost (P ω) = (match query ω ⟨n, hn⟩ with
      | none => 0
      | some i => klDiv (bernoulliMeasure true false (q i))
          (bernoulliMeasure true false (r i)))) →
    klDiv ((prodBernoulli q).map F) ((prodBernoulli r).map F) =
      klDiv ((prodBernoulli q).map P) ((prodBernoulli r).map P) +
        ∫⁻ ω, cost (P ω) ∂prodBernoulli q := by
  classical
  intro P F hcost
  let Y := fun ω => X ω ⟨n, hn⟩
  let G := fun ω => (P ω, Y ω)
  have hP : Measurable P := measurable_transcript_prefix X query hdet hanswer hn.le
  have hF : Measurable F := measurable_transcript_prefix X query hdet hanswer hn
  have hsplit : (fun ω => (Fin.init (F ω), F ω (Fin.last n))) = G := by
    funext ω
    apply Prod.ext
    · funext j
      rfl
    · rfl
  have hY : Measurable Y := (measurable_pi_apply (Fin.last n)).comp hF
  have hG : Measurable G := hP.prodMk hY
  have hkl := klDiv_map_snoc_eq (prodBernoulli q) (prodBernoulli r) F hF
  dsimp only at hkl
  rw [hsplit] at hkl
  let μ := (prodBernoulli q).map G
  let ν := (prodBernoulli r).map G
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hfst (p : I → unitInterval) :
      ((prodBernoulli p).map G).fst = (prodBernoulli p).map P :=
    Measure.map_map measurable_fst hG
  have hμfst : μ.fst = (prodBernoulli q).map P := hfst q
  have hνfst : ν.fst = (prodBernoulli r).map P := hfst r
  have hac : μ.fst ≪ ν.fst := by
    rw [hμfst, hνfst]
    exact transcript_prefix_absolutelyContinuous q r X query hdet hanswer hfresh hparam hn.le
  change klDiv ((prodBernoulli q).map F) ((prodBernoulli r).map F) = _
  rw [hkl, klDiv_eq_klDiv_fst_add_tsum_cond μ ν hac, ← hμfst, ← hνfst]
  congr 1
  rw [← lintegral_map (measurable_of_countable cost) hP, ← hμfst, lintegral_countable']
  have hsupp : Function.support (fun a => cost a * μ.fst {a}) ⊆ {a | 0 < μ.fst {a}} := by
    intro a ha
    change 0 < μ.fst {a}
    exact pos_iff_ne_zero.mpr fun h0 => ha (mul_eq_zero_of_right _ h0)
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun a => ?_
  have hqa : μ.fst {a.1} ≠ 0 := a.2.ne'
  have hra : ν.fst {a.1} ≠ 0 := fun h0 => hqa (hac h0)
  have hatom (p : I → unitInterval) :
      ((prodBernoulli p).map G).fst {a.1} = prodBernoulli p (P ⁻¹' {a.1}) := by
    calc ((prodBernoulli p).map G).fst {a.1} = ((prodBernoulli p).map P) {a.1} :=
          congrArg (fun M : Measure (Fin n → Option Bool) => M {a.1}) (hfst p)
      _ = _ := Measure.map_apply hP (measurableSet_singleton a.1)
  have hqC : prodBernoulli q (P ⁻¹' {a.1}) ≠ 0 := (hatom q) ▸ hqa
  have hrC : prodBernoulli r (P ⁻¹' {a.1}) ≠ 0 := (hatom r) ▸ hra
  obtain ⟨η, hη⟩ : ∃ η, P η = a.1 := by
    by_contra h
    apply hqC
    suffices he : P ⁻¹' {a.1} = ∅ by rw [he, measure_empty]
    ext ω
    exact iff_false_intro fun hw => h ⟨ω, hw⟩
  have hC : P ⁻¹' {a.1} = {ω | P ω = P η} := by
    rw [hη]
    rfl
  change μ.fst {a.1} * klDiv ((μ[|Prod.fst ⁻¹' {a.1}]).map Prod.snd)
    ((ν[|Prod.fst ⁻¹' {a.1}]).map Prod.snd) = cost a.1 * μ.fst {a.1}
  rw [map_cond_snd_map_pair (prodBernoulli q) hP hY,
    map_cond_snd_map_pair (prodBernoulli r) hP hY, hC]
  rw [hC] at hqC hrC
  rw [klDiv_cond_next_answer_of_transcript_prefix q r X query hdet hanswer hfresh hn η hqC hrC]
  have hv := hcost η
  rw [hη] at hv
  exact (congrArg (fun v => μ.fst {a.1} * v) hv.symm).trans (mul_comm _ _)

open Classical in
/-- For a finite deterministic exploration, transcript relative entropy equals the sum of
coordinate relative entropies weighted by their revealment probabilities.

The rule `next` uses only the previous answers. It returns `none` at a halt, and a padded
halting rule continues to return `none` thereafter. The theorem allows arbitrary coordinate
types, immediate halting, zero depth, and shared deterministic endpoints. -/
theorem klDiv_transcript_eq_sum_revealment
    (q r : I → unitInterval) (X : Set I → Fin m → Option Bool)
    (next : (j : Fin m) → (Fin j.val → Option Bool) → Option I) (S : Finset I) :
    let query := fun ω (j : Fin m) => next j (fun k => X ω (Fin.castLE j.isLt.le k))
    (∀ ω j, X ω j = (query ω j).map (fun i => decide (i ∈ ω))) →
    (∀ ω (j k : Fin m) i, query ω j = some i → query ω k = some i → j = k) →
    (∀ ω j i, query ω j = some i → i ∈ S) →
    (∀ ω j i, query ω j = some i →
      (0 < q i ∧ q i < 1 ∧ 0 < r i ∧ r i < 1) ∨
        (q i = r i ∧ (r i = 0 ∨ r i = 1))) →
    klDiv ((prodBernoulli q).map X) ((prodBernoulli r).map X) =
      ∑ i ∈ S, prodBernoulli q {ω | ∃ j, query ω j = some i} *
        klDiv (bernoulliMeasure true false (q i)) (bernoulliMeasure true false (r i)) := by
  classical
  intro query hanswer hfresh hcover hsupport
  have hdet (ω η : Set I) (j : Fin m) (h : ∀ k : Fin m, k < j → X ω k = X η k) :
      query ω j = query η j := by
    apply congrArg (next j)
    funext k
    exact h (Fin.castLE j.isLt.le k) k.isLt
  have hparam (ω : Set I) (j : Fin m) (i : I) (h : query ω j = some i) :
      (r i = 0 → q i = 0) ∧ (r i = 1 → q i = 1) := by
    rcases hsupport ω j i h with ⟨_, _, hr0, hr1⟩ | ⟨he, _⟩
    · exact ⟨fun h0 => (hr0.ne' h0).elim, fun h1 => (hr1.ne h1).elim⟩
    · rw [he]
      exact ⟨id, id⟩
  let c := fun i => klDiv (bernoulliMeasure true false (q i))
    (bernoulliMeasure true false (r i))
  let step := fun j ω => match query ω j with
    | none => 0
    | some i => c i
  let A := fun (j : Fin m) (i : I) => {ω | query ω j = some i}
  have hA (j : Fin m) (i : I) : MeasurableSet (A j i) := by
    have hp := measurable_transcript_prefix X query hdet hanswer j.isLt.le
    exact hp (MeasurableSet.of_discrete (s := {a | next j a = some i}))
  have hstep (j : Fin m) :
      ∫⁻ ω, step j ω ∂prodBernoulli q = ∑ i ∈ S, prodBernoulli q (A j i) * c i := by
    let f := fun i => (A j i).indicator (fun _ => c i)
    have hf (ω : Set I) : step j ω = ∑ i ∈ S, f i ω := by
      cases hj : query ω j with
      | none =>
        simp only [step, hj]
        symm
        apply Finset.sum_eq_zero
        intro i _
        have hni : ω ∉ A j i := by simp [A, hj]
        exact indicator_of_notMem hni _
      | some i =>
        rw [Finset.sum_eq_single_of_mem i (hcover ω j i hj)]
        · have hi : ω ∈ A j i := hj
          simp [step, hj, f, hi]
        · intro k _ hki
          have hnk : ω ∉ A j k := fun hk => hki (Option.some.inj (hk.symm.trans hj))
          exact indicator_of_notMem hnk _
    simp_rw [hf]
    rw [lintegral_finsetSum S (fun i _ => measurable_const.indicator (hA j i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator_const (hA j i), mul_comm]
  let P := fun (n : ℕ) (hn : n ≤ m) ω (j : Fin n) => X ω (Fin.castLE hn j)
  have hind (n : ℕ) (hn : n ≤ m) :
      klDiv ((prodBernoulli q).map (P n hn)) ((prodBernoulli r).map (P n hn)) =
        ∑ j : Fin n, ∫⁻ ω, step (Fin.castLE hn j) ω ∂prodBernoulli q := by
    induction n with
    | zero =>
      have hm (p : I → unitInterval) :
          (prodBernoulli p).map (P 0 hn) = Measure.dirac (fun j => Fin.elim0 j) := by
        have he : P 0 hn = fun _ _ => none := by
          funext ω j
          exact Fin.elim0 j
        have he' : (fun _ : Fin 0 => none : Fin 0 → Option Bool) = Fin.elim0 := by
          funext j
          exact Fin.elim0 j
        rw [he, Measure.map_const, measure_univ, one_smul, he']
      simp only [hm q, hm r, klDiv_self, Fin.sum_univ_zero]
    | succ n ih =>
      have hlt : n < m := hn
      let cost := fun a => match next ⟨n, hlt⟩ a with
        | none => 0
        | some i => c i
      have hs := klDiv_transcript_succ q r X query hdet hanswer hfresh hparam hlt cost
        (fun _ => rfl)
      change klDiv ((prodBernoulli q).map (P (n + 1) hn))
        ((prodBernoulli r).map (P (n + 1) hn)) =
        klDiv ((prodBernoulli q).map (P n hlt.le))
          ((prodBernoulli r).map (P n hlt.le)) +
          ∫⁻ ω, step ⟨n, hn⟩ ω ∂prodBernoulli q at hs
      rw [hs, ih hlt.le, Fin.sum_univ_castSucc]
      rfl
  have hPm : P m (le_refl m) = X := by
    funext ω j
    simp only [P, Fin.castLE_refl]
  simpa only [hPm, Fin.castLE_refl] using
    (hind m (le_refl m)).trans (by
      simp only [Fin.castLE_refl, hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hd : Pairwise (fun j k => Disjoint (A j i) (A k i)) := by
        intro j k hjk
        refine Set.disjoint_left.mpr fun ω hj hk => ?_
        exact hjk (hfresh ω j k i hj hk)
      have hu : (⋃ j, A j i) = {ω | ∃ j, query ω j = some i} := by
        ext ω
        exact mem_iUnion
      rw [← hu, measure_iUnion hd (fun j => hA j i), tsum_fintype])

end
end PercLib.Probability
