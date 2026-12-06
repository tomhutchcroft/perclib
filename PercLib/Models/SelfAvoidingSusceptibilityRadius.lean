/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Models.PathCount
public import PercLib.Percolation.Bond.PathCountSusceptibility

/-!
# The self-avoiding walk susceptibility radius

## Main results

* `pow_le_pathCount`: positive-coordinate words give the dimension lower bound on counts.
* `exists_tendsto_pathCount_susceptibility_radius`: the root limit is the reciprocal of the
  susceptibility radius, and the series diverges at the radius itself.
-/

@[expose] public section

open Filter SimpleGraph Topology
open scoped ENNReal NNReal

namespace PercLib.Models.Site

private theorem exists_injective_positive_paths (d n : ℕ) (x : Fin d → ℤ) :
    ∃ f : (Fin n → Fin d) → {p : Σ y, (zdGraph d).Path x y // p.2.1.length = n},
      Function.Injective f ∧ ∀ a y, y ∈ (f a).1.2.1.support →
        (∑ j, x j) ≤ ∑ j, y j := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ => ⟨⟨x, ⟨Walk.nil, by simp⟩⟩, rfl⟩,
      fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro _ y hy
    have he : y = x := by simpa using hy
    subst y
    exact le_rfl
  | succ n ih =>
    let next := fun i : Fin d => x + (Pi.single i (1 : ℤ))
    have hstep (i : Fin d) : (zdGraph d).Adj x (next i) := by
      apply (zdGraph_adj_iff_exists _ _).2
      refine ⟨i, Or.inl ?_, fun j hj => ?_⟩
      · simp [next]
      · simp [next, Pi.single_eq_of_ne hj]
    have hheight (i : Fin d) : (∑ j, next i j) = (∑ j, x j) + 1 := by
      simp [next, Finset.sum_add_distrib]
    have hnext : Function.Injective next := by
      intro i j h
      by_contra hn
      have he := congrFun h i
      simp [next, Pi.single_eq_of_ne hn] at he
    choose g hginj hheight_g using fun i : Fin d => ih (next i)
    have hne (i : Fin d) (a : Fin n → Fin d) : x ∉ (g i a).1.2.1.support := by
      intro hx
      have h := hheight_g i a x hx
      rw [hheight] at h
      omega
    let f := fun a : Fin (n + 1) → Fin d =>
      let p := g (a 0) (Fin.tail a)
      (⟨⟨p.1.1, ⟨p.1.2.1.cons (hstep (a 0)),
        (Walk.cons_isPath_iff _ _).2 ⟨p.1.2.2, hne _ _⟩⟩⟩,
        by rw [Walk.length_cons, p.2]⟩ :
        {p : Σ y, (zdGraph d).Path x y // p.2.1.length = n + 1})
    refine ⟨f, ?_, ?_⟩
    · intro a b hab
      obtain ⟨i, a, rfl⟩ := Fin.exists_cons a
      obtain ⟨j, b, rfl⟩ := Fin.exists_cons b
      have hs := congrArg (fun p : {p : Σ y, (zdGraph d).Path x y //
        p.2.1.length = n + 1} => p.1.2.1.support) hab
      simp only [f, Walk.support_cons, List.cons.injEq, true_and] at hs
      change (g i a).1.2.1.support = (g j b).1.2.1.support at hs
      have hhead {u v : Fin d → ℤ} (p : (zdGraph d).Walk u v) :
          p.support.head? = some u := by cases p <;> rfl
      have hij : i = j := hnext (Option.some.inj (by
        simpa only [hhead] using congrArg List.head? hs))
      subst j
      have hg : g i a = g i b := Subtype.ext
        (PercLib.Percolation.Bond.path_tail_injective_in_graph _ _
          (congrArg List.tail hs))
      rw [hginj i hg]
    · intro a y hy
      simp only [f, Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact le_rfl
      · have h := hheight_g (a 0) (Fin.tail a) y hy
        rw [hheight] at h
        omega

/-- Positive-coordinate words give at least `d^n` self-avoiding paths of length `n`. -/
theorem pow_le_pathCount (d n : ℕ) (x : Fin d → ℤ) : d ^ n ≤ pathCount d x n := by
  obtain ⟨f, hf, -⟩ := exists_injective_positive_paths d n x
  have := finite_paths_length d n x
  simpa [pathCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fun] using
    Nat.card_le_card_of_injective f hf

private theorem le_of_tendsto_pathCount_rpow {d : ℕ} {μ : ℝ}
    (hlim : Tendsto (fun n : ℕ => (pathCount d 0 n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 μ)) :
    (d : ℝ) ≤ μ := by
  apply ge_of_tendsto hlim
  refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (d : ℝ) ^ n ≤ (pathCount d 0 n : ℝ) := by
    exact_mod_cast pow_le_pathCount d n 0
  have h := Real.rpow_le_rpow (by positivity) hc (inv_nonneg.mpr (by positivity : 0 ≤ (n : ℝ)))
  rwa [← Real.rpow_natCast (d : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg d),
    mul_inv_cancel₀ hn0, Real.rpow_one] at h

/-- The rooted path-count series converges below the reciprocal connective constant and
diverges at and above it. -/
theorem exists_tendsto_pathCount_susceptibility_radius {d : ℕ} (hd : 1 ≤ d) :
    ∃ μ : ℝ, Tendsto (fun n : ℕ => (pathCount d 0 n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 μ) ∧
      μ = ⨅ n : {n : ℕ // 1 ≤ n}, (pathCount d 0 n.1 : ℝ) ^ ((n.1 : ℝ)⁻¹) ∧
      (d : ℝ) ≤ μ ∧ μ ≤ 2 * d - 1 ∧
      (∀ z : ℝ≥0, (z : ℝ) < μ⁻¹ →
        ∑' n, (pathCount d 0 n : ℝ≥0∞) * (z : ℝ≥0∞) ^ n < ∞) ∧
      (∀ z : ℝ≥0, μ⁻¹ ≤ (z : ℝ) →
        ∑' n, (pathCount d 0 n : ℝ≥0∞) * (z : ℝ≥0∞) ^ n = ∞) := by
  obtain ⟨μ, hlim, hInf, h₁, h₂⟩ := exists_tendsto_card_paths_rpow_eq_iInf hd
  simp only [← pathCount_eq_natCard] at hlim hInf
  have hpos : 0 < μ := zero_lt_one.trans_le h₁
  refine ⟨μ, hlim, hInf, le_of_tendsto_pathCount_rpow hlim, h₂, ?_, ?_⟩
  · intro z hz
    have hmul : (z : ℝ) * μ < 1 := by
      calc (z : ℝ) * μ < μ⁻¹ * μ := mul_lt_mul_of_pos_right hz hpos
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    simpa only [NNReal.coe_natCast, ENNReal.coe_natCast] using
      ENNReal.tsum_coe_mul_pow_lt_top_of_tendsto_rpow_inv
        (u := fun n => (pathCount d 0 n : ℝ≥0)) (by simpa only [NNReal.coe_natCast] using hlim) hmul
  · intro z hz
    have hmul : 1 ≤ (z : ℝ) * μ := by
      calc 1 = μ⁻¹ * μ := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ (z : ℝ) * μ := mul_le_mul_of_nonneg_right hz hpos.le
    have hbdd : BddBelow (Set.range fun n : {n : ℕ // 1 ≤ n} =>
        (pathCount d 0 n.1 : ℝ) ^ ((n.1 : ℝ)⁻¹)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
    have hterm (n : ℕ) :
        1 ≤ (pathCount d 0 (n + 1) : ℝ≥0∞) * (z : ℝ≥0∞) ^ (n + 1) := by
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hroot : μ ≤ (pathCount d 0 (n + 1) : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
        hInf ▸ ciInf_le hbdd ⟨n + 1, Nat.succ_pos n⟩
      have hpow := pow_le_pow_left₀ hpos.le hroot (n + 1)
      rw [← Real.rpow_natCast ((pathCount d 0 (n + 1) : ℝ) ^ _),
        ← Real.rpow_mul (Nat.cast_nonneg (pathCount d 0 (n + 1))), inv_mul_cancel₀ hn,
        Real.rpow_one] at hpow
      have hreal : 1 ≤ (pathCount d 0 (n + 1) : ℝ) * (z : ℝ) ^ (n + 1) := by
        calc
          1 ≤ ((z : ℝ) * μ) ^ (n + 1) := one_le_pow₀ hmul
          _ = μ ^ (n + 1) * (z : ℝ) ^ (n + 1) := by rw [mul_pow, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
      exact_mod_cast hreal
    apply top_unique
    calc
      ∞ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ ≤ ∑' n, (pathCount d 0 (n + 1) : ℝ≥0∞) * (z : ℝ≥0∞) ^ (n + 1) :=
        tsum_le_tsum hterm
      _ ≤ _ := tsum_comp_le_tsum_of_injective Nat.succ_injective
        (fun n => (pathCount d 0 n : ℝ≥0∞) * (z : ℝ≥0∞) ^ n)

end PercLib.Models.Site
