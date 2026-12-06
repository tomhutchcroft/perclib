/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Fixed endpoint counts for non-backtracking walks on the hypercube

Coordinate words are sampled uniformly from the words with consecutive coordinates distinct.
Their endpoint is the parity vector of coordinate occurrences.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PercLib.Probability

/-- The parity-vector increment from flipping coordinate `a`. -/
def hypercubeCoordinateStep {m : ℕ} (a : Fin m) : Fin m → ZMod 2 :=
  fun i => if i = a then 1 else 0

/-- A coordinate word is non-backtracking when consecutive coordinates differ. -/
def hypercubeWordValid {m n : ℕ} (w : Fin n → Fin m) : Prop :=
  (List.ofFn w).IsChain (fun a b => b ≠ a)

/-- The endpoint of a coordinate word, recorded as coordinate parities. -/
def hypercubeWordEndpoint {m n : ℕ} (w : Fin n → Fin m) : Fin m → ZMod 2 :=
  ∑ k : Fin n, hypercubeCoordinateStep (w k)

/-- The number of length-`n` admissible words ending at a prescribed parity vector. -/
noncomputable def hypercubeNonbacktrackingEndpointCount (m n : ℕ) (x : Fin m → ZMod 2) : ℕ := by
  classical
  exact Fintype.card {w : Fin n → Fin m // hypercubeWordValid w ∧ hypercubeWordEndpoint w = x}

/-- The number of all admissible words, with the empty word assigned total mass one. -/
def hypercubeNonbacktrackingWordNormalizer (m n : ℕ) : ℝ :=
  if n = 0 then 1 else (m : ℝ) * ((m : ℝ) - 1) ^ (n - 1)

/-- The endpoint law obtained by normalizing the finite count of admissible coordinate words. -/
def hypercubeNonbacktrackingEndpointLaw (m n : ℕ) (x : Fin m → ZMod 2) : ℝ :=
  (hypercubeNonbacktrackingEndpointCount m n x : ℝ) /
    hypercubeNonbacktrackingWordNormalizer m n

/-- The weight-one endpoint at coordinate `i`. -/
def hypercubeWeightOneEndpoint {m : ℕ} (i : Fin m) : Fin m → ZMod 2 :=
  hypercubeCoordinateStep i

/-- The weight-two endpoint supported on distinct coordinates `i` and `j`. -/
def hypercubeWeightTwoEndpoint {m : ℕ} (i j : Fin m) : Fin m → ZMod 2 :=
  hypercubeCoordinateStep i + hypercubeCoordinateStep j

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

end PercLib.Probability

end
