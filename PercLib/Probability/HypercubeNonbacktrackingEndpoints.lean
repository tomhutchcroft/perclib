/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.HypercubeNonbacktrackingEndpoints.Defs
public import Mathlib.InformationTheory.Hamming

/-!
# Fixed endpoint counts for non-backtracking walks on the hypercube

Coordinate words are sampled uniformly from the words with consecutive coordinates distinct.
Their endpoint is the parity vector of coordinate occurrences.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PercLib.Probability

/-- Coordinate relabeling preserves the non-backtracking condition. -/
theorem hypercubeWordValid_relabel_iff {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (w : Fin n → Fin m) :
    hypercubeWordValid (fun k => σ (w k)) ↔ hypercubeWordValid w := by
  change List.IsChain (fun a b : Fin m => b ≠ a)
      (List.ofFn fun k => σ (w k)) ↔
    List.IsChain (fun a b : Fin m => b ≠ a) (List.ofFn w)
  rw [List.ofFn_comp', List.isChain_map]
  constructor
  · intro h
    exact h.imp (fun _ _ hab => (σ.injective.ne_iff).mp hab)
  · intro h
    exact h.imp (fun _ _ hab => (σ.injective.ne_iff).mpr hab)


/-- Relabeling the word relabels each endpoint coordinate by the inverse permutation. -/
theorem hypercubeWordEndpoint_relabel {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (w : Fin n → Fin m) :
    hypercubeWordEndpoint (fun k => σ (w k)) =
      fun i => hypercubeWordEndpoint w (σ.symm i) := by
  funext i
  simp only [hypercubeWordEndpoint, Fintype.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [hypercubeCoordinateStep]
  have h : i = σ (w k) ↔ σ.symm i = w k := by
    constructor
    · intro hi
      simpa using congrArg σ.symm hi
    · intro hi
      simpa using congrArg σ hi
  simp [h]

/-- Coordinate permutation transports the count at an endpoint to its relabeled endpoint. -/
theorem hypercubeNonbacktrackingEndpointCount_relabel {m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ZMod 2) :
    hypercubeNonbacktrackingEndpointCount m n (fun i => x (σ.symm i)) =
      hypercubeNonbacktrackingEndpointCount m n x := by
  classical
  let wordEquiv : (Fin n → Fin m) ≃ (Fin n → Fin m) :=
    Equiv.piCongrRight (fun _ : Fin n => σ)
  have hpred (w : Fin n → Fin m) :
      (hypercubeWordValid w ∧ hypercubeWordEndpoint w = x) ↔
        (hypercubeWordValid (wordEquiv w) ∧
          hypercubeWordEndpoint (wordEquiv w) = fun i => x (σ.symm i)) := by
    change (hypercubeWordValid w ∧ hypercubeWordEndpoint w = x) ↔
      (hypercubeWordValid (fun k => σ (w k)) ∧
        hypercubeWordEndpoint (fun k => σ (w k)) = fun i => x (σ.symm i))
    rw [hypercubeWordValid_relabel_iff, hypercubeWordEndpoint_relabel]
    constructor
    · rintro ⟨hw, hx⟩
      exact ⟨hw, by simp [hx]⟩
    · rintro ⟨hw, hx⟩
      refine ⟨hw, ?_⟩
      funext j
      have hj := congrFun hx (σ j)
      simpa using hj
  let e : {w : Fin n → Fin m //
      hypercubeWordValid w ∧ hypercubeWordEndpoint w = x} ≃
      {w : Fin n → Fin m // hypercubeWordValid w ∧
        hypercubeWordEndpoint w = fun i => x (σ.symm i)} :=
    Equiv.subtypeEquiv wordEquiv hpred
  rw [hypercubeNonbacktrackingEndpointCount, hypercubeNonbacktrackingEndpointCount]
  exact Fintype.card_congr e.symm

/-- For a fixed previous coordinate, the possible downward flips form a subset of the
coordinates currently nonzero, so there are at most `h` of them at Hamming weight `h`. -/
theorem hypercube_downward_coordinates_card_le_hammingNorm {m : ℕ}
    (x : Fin m → ZMod 2) (last : Fin m) :
    (Finset.univ.filter fun i : Fin m => x i = 1 ∧ i ≠ last).card ≤
      hammingNorm x := by
  unfold hammingNorm
  apply Finset.card_le_card
  intro i hi
  have hx : x i = 1 := (Finset.mem_filter.mp hi).2.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact fun hzero => by rw [hx] at hzero; exact one_ne_zero hzero

/-- Uniformly over every fixed nonempty coordinate prefix, the legal downward choices for its
next step are bounded by the Hamming weight of the current endpoint. -/
theorem hypercube_prefix_downward_choices_card_le {m n : ℕ}
    (w : Fin (n + 1) → Fin m) :
    (Finset.univ.filter fun i : Fin m =>
      hypercubeWordEndpoint w i = 1 ∧ i ≠ w (Fin.last n)).card ≤
      hammingNorm (hypercubeWordEndpoint w) := by
  exact hypercube_downward_coordinates_card_le_hammingNorm
    (hypercubeWordEndpoint w) (w (Fin.last n))

/-- Appending one coordinate updates the endpoint by that coordinate's parity vector. -/
theorem hypercubeWordEndpoint_snoc {m n : ℕ} (w : Fin n → Fin m) (a : Fin m) :
    hypercubeWordEndpoint (Fin.snoc w a) =
      hypercubeWordEndpoint w + hypercubeCoordinateStep a := by
  simp only [hypercubeWordEndpoint, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]

/-- Appending a coordinate currently equal to one removes it from the Hamming support. -/
theorem hypercube_hammingNorm_endpoint_snoc_of_downward {m n : ℕ}
    (w : Fin (n + 1) → Fin m) (a : Fin m)
    (ha : hypercubeWordEndpoint w a = 1) :
    hammingNorm (hypercubeWordEndpoint (Fin.snoc w a)) + 1 =
      hammingNorm (hypercubeWordEndpoint w) := by
  classical
  let x := hypercubeWordEndpoint w
  let y := hypercubeWordEndpoint (Fin.snoc w a)
  have hy : y = x + hypercubeCoordinateStep a := by
    simp only [x, y, hypercubeWordEndpoint_snoc]
  let sx : Finset (Fin m) := Finset.univ.filter fun i => x i ≠ 0
  let sy : Finset (Fin m) := Finset.univ.filter fun i => y i ≠ 0
  have hmem : a ∈ sx := by
    simp [sx, x, ha, one_ne_zero]
  have hsupport : sy = sx.erase a := by
    ext i
    by_cases hi : i = a
    · subst i
      have hya : y a = 0 := by
        rw [hy]
        change x a + (hypercubeCoordinateStep a) a = 0
        simp only [hypercubeCoordinateStep]
        rw [show x a = 1 by exact ha]
        decide
      simp [sx, sy, hya, hmem]
    · have hyi : y i = x i := by
        rw [hy]
        simp [hypercubeCoordinateStep, hi]
      simp [sx, sy, hyi, hi]
  have hcard : sy.card + 1 = sx.card := by
    rw [hsupport]
    exact Finset.card_erase_add_one hmem
  have hxcard : hammingNorm x = sx.card := by
    simp [hammingNorm, sx]
  have hycard : hammingNorm y = sy.card := by
    simp [hammingNorm, sy]
  rw [hycard, hxcard]
  exact hcard

private def hypercubeWordTwo {m : ℕ} (a b : Fin m) : Fin 2 → Fin m :=
  fun k => if k = 0 then a else b

private def hypercubeWordThree {m : ℕ} (a b c : Fin m) : Fin 3 → Fin m :=
  fun k => if k = 0 then a else if k = 1 then b else c

private theorem hypercubeWordEndpoint_two {m : ℕ} (a b : Fin m) :
    hypercubeWordEndpoint (hypercubeWordTwo a b) =
      hypercubeCoordinateStep a + hypercubeCoordinateStep b := by
  simp only [hypercubeWordEndpoint, Fin.sum_univ_two]
  simp [hypercubeWordTwo]

private theorem hypercubeWordEndpoint_three {m : ℕ} (a b c : Fin m) :
    hypercubeWordEndpoint (hypercubeWordThree a b c) =
      hypercubeCoordinateStep a + hypercubeCoordinateStep b + hypercubeCoordinateStep c := by
  classical
  simp [hypercubeWordEndpoint, hypercubeWordThree, Fin.sum_univ_succ, add_assoc]

private theorem hypercubeWordEndpoint_pair_eq {m : ℕ} {a b i j : Fin m}
    (hab : a ≠ b) (hij : i ≠ j)
    (h : hypercubeCoordinateStep a + hypercubeCoordinateStep b =
      hypercubeCoordinateStep i + hypercubeCoordinateStep j) :
    (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  have hi := congrFun h i
  have hj := congrFun h j
  by_cases hai : a = i
  · have hbj : b = j := by
      have hbi : b ≠ i := by
        intro hbi
        exact hab (hai.trans hbi.symm)
      simpa [hypercubeCoordinateStep, hai, hij, hbi, eq_comm] using hj
    exact Or.inl ⟨hai, hbj⟩
  · have hbi : b = i := by
      simpa [hypercubeCoordinateStep, hai, hij, eq_comm] using hi
    have haj : a = j := by
      simpa [hypercubeCoordinateStep, hbi, hij, eq_comm] using hj
    exact Or.inr ⟨haj, hbi⟩

/-- The two admissible coordinate words ending at a fixed weight-two vertex. -/
theorem hypercubeNonbacktrackingEndpointCount_two {m : ℕ}
    (i j : Fin m) (hij : i ≠ j) :
    hypercubeNonbacktrackingEndpointCount m 2 (hypercubeWeightTwoEndpoint i j) = 2 := by
  classical
  have hchar (w : Fin 2 → Fin m) :
      (hypercubeWordValid w ∧ hypercubeWordEndpoint w = hypercubeWeightTwoEndpoint i j) ↔
        w = hypercubeWordTwo i j ∨ w = hypercubeWordTwo j i := by
    have hvalid : hypercubeWordValid w ↔ w 0 ≠ w 1 := by
      simp [hypercubeWordValid, List.isChain_cons_cons, ne_comm]
    rw [hvalid]
    constructor
    · rintro ⟨hw, hendpoint⟩
      have hpair := hypercubeWordEndpoint_pair_eq hw hij (by
        simpa only [hypercubeWordEndpoint, Fin.sum_univ_two,
          hypercubeWeightTwoEndpoint] using hendpoint)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by ext k; fin_cases k <;> simp [hypercubeWordTwo])
      · exact Or.inr (by ext k; fin_cases k <;> simp [hypercubeWordTwo])
    · rintro (h | h) <;> subst w
      · constructor
        · simpa [hypercubeWordTwo] using hij
        · simp [hypercubeWordEndpoint, hypercubeWordTwo, Fin.sum_univ_two,
            hypercubeWeightTwoEndpoint]
      · constructor
        · simpa [hypercubeWordTwo] using hij.symm
        · simp [hypercubeWordEndpoint, hypercubeWordTwo, Fin.sum_univ_two,
            hypercubeWeightTwoEndpoint, add_comm]
  rw [hypercubeNonbacktrackingEndpointCount]
  let e := Equiv.subtypeEquivRight hchar
  rw [Fintype.card_congr e]
  have hne : hypercubeWordTwo i j ≠ hypercubeWordTwo j i := by
    intro h
    have h0 := congrFun h 0
    have hij' : i = j := by simpa [hypercubeWordTwo] using h0
    exact hij hij'
  have hwords := Fintype.card_subtype_eq_or_eq_of_ne hne
  exact hwords

/-- The three-step words ending at a fixed weight-one vertex are `a, i, a`. -/
theorem hypercubeNonbacktrackingEndpointCount_three {m : ℕ}
    (i : Fin m) :
    hypercubeNonbacktrackingEndpointCount m 3 (hypercubeWeightOneEndpoint i) = m - 1 := by
  classical
  have hvalid (a : Fin m) (ha : a ≠ i) :
      hypercubeWordValid (hypercubeWordThree a i a) := by
    simp [hypercubeWordValid, hypercubeWordThree, List.isChain_cons_cons,
      ne_comm, ha, ha.symm]
  have hendpoint (a : Fin m) :
      hypercubeWordEndpoint (hypercubeWordThree a i a) = hypercubeWeightOneEndpoint i := by
    rw [hypercubeWordEndpoint_three]
    ext k
    by_cases hka : k = a
    · subst k
      by_cases hai : a = i
      · subst i
        simp [hypercubeCoordinateStep, hypercubeWeightOneEndpoint,
          ZModModule.add_self]
      · simp [hypercubeCoordinateStep, hypercubeWeightOneEndpoint,
          hai, ZModModule.add_self]
    · simp [hypercubeCoordinateStep, hypercubeWeightOneEndpoint, hka]
  have hchar (w : Fin 3 → Fin m) :
      (hypercubeWordValid w ∧ hypercubeWordEndpoint w = hypercubeWeightOneEndpoint i) ↔
        ∃ a, a ≠ i ∧ w = hypercubeWordThree a i a := by
    constructor
    · rintro ⟨hw, he⟩
      let a := w 0
      let b := w 1
      let c := w 2
      have hchain : b ≠ a ∧ c ≠ b := by
        simpa [a, b, c, hypercubeWordValid, List.isChain_cons_cons] using hw
      have hab : a ≠ b := Ne.symm hchain.1
      have hbc : b ≠ c := Ne.symm hchain.2
      have hword : w = hypercubeWordThree a b c := by
        ext k
        fin_cases k <;> simp [a, b, c, hypercubeWordThree]
      rw [hword, hypercubeWordEndpoint_three] at he
      have hexp : hypercubeCoordinateStep a + hypercubeCoordinateStep b +
          hypercubeCoordinateStep c = hypercubeCoordinateStep i := by
        simpa only [hypercubeWeightOneEndpoint] using he
      by_cases hac : a = c
      · have hbi : b = i := by
          have h := congrFun hexp b
          by_cases hbi : b = i
          · exact hbi
          · simp [hypercubeCoordinateStep, hbc, hac, hbi] at h
        have hai : a ≠ i := by
          intro hai
          apply hab
          rw [hai, hbi]
        refine ⟨a, hai, ?_⟩
        ext k
        fin_cases k <;> simp [a, b, c, hypercubeWordThree, hbi, hac]
      · have hai : a = i := by
          have h := congrFun hexp a
          by_cases hai : a = i
          · exact hai
          · simp [hypercubeCoordinateStep, hab, hac, hai] at h
        have hci : c = i := by
          have h := congrFun hexp c
          by_cases hci : c = i
          · exact hci
          · simp [hypercubeCoordinateStep, Ne.symm hbc, Ne.symm hac, hci] at h
        exact (hac (hai.trans hci.symm)).elim
    · rintro ⟨a, hai, rfl⟩
      exact ⟨hvalid a hai, hendpoint a⟩
  let e : {w : Fin 3 → Fin m //
      hypercubeWordValid w ∧
        hypercubeWordEndpoint w = hypercubeWeightOneEndpoint i} ≃
      {a : Fin m // a ≠ i} :=
      { toFun := fun w => ⟨w.val 0, by
          rcases (hchar w).mp w.property with ⟨a, hai, hwa⟩
          have h0 : w.val 0 = a := by simpa [hypercubeWordThree] using congrFun hwa 0
          exact h0 ▸ hai⟩
        invFun := fun a => ⟨hypercubeWordThree a.val i a.val,
          (hchar (hypercubeWordThree a.val i a.val)).mpr
            ⟨a.val, a.property, rfl⟩⟩
        left_inv := by
          intro w
          apply Subtype.ext
          rcases (hchar w).mp w.property with ⟨a, hai, hwa⟩
          have h0 : w.val 0 = a := by simpa [hypercubeWordThree] using congrFun hwa 0
          change hypercubeWordThree (w.val 0) i (w.val 0) = w.val
          rw [h0]
          exact hwa.symm
        right_inv := by
          intro a
          apply Subtype.ext
          rfl }
  rw [hypercubeNonbacktrackingEndpointCount, Fintype.card_congr e]
  rw [Fintype.card_subtype_compl (fun a : Fin m => a = i)]
  simp

/-- A fixed weight-two endpoint has probability `2 / (m (m - 1))` after two steps. -/
theorem hypercubeNonbacktrackingEndpointLaw_two {m : ℕ} (_hm : 2 ≤ m)
    (i j : Fin m) (hij : i ≠ j) :
    hypercubeNonbacktrackingEndpointLaw m 2 (hypercubeWeightTwoEndpoint i j) =
      2 / ((m : ℝ) * ((m : ℝ) - 1)) := by
  simp [hypercubeNonbacktrackingEndpointLaw, hypercubeNonbacktrackingWordNormalizer,
    hypercubeNonbacktrackingEndpointCount_two, hij]

/-- A fixed weight-one endpoint has probability `1 / (m (m - 1))` after three steps. -/
theorem hypercubeNonbacktrackingEndpointLaw_three {m : ℕ} (hm : 2 ≤ m)
    (i : Fin m) :
    hypercubeNonbacktrackingEndpointLaw m 3 (hypercubeWeightOneEndpoint i) =
      1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
  rw [hypercubeNonbacktrackingEndpointLaw, hypercubeNonbacktrackingEndpointCount_three]
  have hm1 : 1 ≤ m := by omega
  have hcastSub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1]
    simp
  have hmne : m ≠ 1 := by omega
  have hne : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmne)
  have hmcast : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden₁ : (m : ℝ) * ((m : ℝ) - 1) ^ 2 ≠ 0 :=
    mul_ne_zero hmcast (pow_ne_zero 2 hne)
  have hden₂ : (m : ℝ) * ((m : ℝ) - 1) ≠ 0 := mul_ne_zero hmcast hne
  have hnorm : hypercubeNonbacktrackingWordNormalizer m 3 =
      (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
    simp [hypercubeNonbacktrackingWordNormalizer]
  rw [hcastSub, hnorm]
  rw [div_eq_div_iff hden₁ hden₂]
  calc
    ((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1)) =
        (((m : ℝ) - 1) * (m : ℝ)) * ((m : ℝ) - 1) := by rw [mul_assoc]
    _ = ((m : ℝ) * ((m : ℝ) - 1)) * ((m : ℝ) - 1) := by
      rw [mul_comm ((m : ℝ) - 1) (m : ℝ)]
    _ = (m : ℝ) * (((m : ℝ) - 1) * ((m : ℝ) - 1)) := by rw [← mul_assoc]
    _ = (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by rw [pow_two]
    _ = 1 * ((m : ℝ) * ((m : ℝ) - 1) ^ 2) := (one_mul _).symm

end PercLib.Probability

end
