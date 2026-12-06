/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
-/
/-
Definitions for the finite non-backtracking word model on the hypercube. The model uses uniformly
sampled coordinate words and records each endpoint as the parity vector of its coordinate counts.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi

/-! # Finite hypercube non-backtracking word model

A walk is represented by a coordinate word with no equal adjacent letters. Its endpoint is the
parity vector of coordinate occurrences, and its law is the normalized count of words.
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

end PercLib.Probability
