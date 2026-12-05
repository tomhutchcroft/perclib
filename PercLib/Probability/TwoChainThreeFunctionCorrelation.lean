/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
Mathematical reference: Lieb and Sahi, On the extension of the FKG inequality, section 2.
-/
module

public import PercLib.Probability.HigherCorrelation
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Three-function correlation on two chains

For decreasing indicator sets, each column has a height equal to the mass of its
vertical section. Intersections take the minimum of heights. The resulting optimization
uses the three-function case of Lieb and Sahi's perturbation argument.

## Main results

* `two_chain_indicator_height_bound` proves the finite height inequality by minimization.
* `higherCorrelation_nonneg_two_chains` proves the inequality for arbitrary product marginals.
* `higherCorrelation_nonneg_unit_square` and `higherCorrelation_nonneg_finite_two_chains`
  give the Lebesgue and discrete specializations.
-/

@[expose] public section
noncomputable section

open Finset Set Filter MeasureTheory
open scoped Topology

namespace PercLib.Probability

private theorem antitone_update_succ {n : ℕ} {f : Fin (n + 1) → ℝ} (hf : Antitone f)
    (i : Fin n) : Antitone (Function.update f i.succ (f i.castSucc)) := by
  intro x y hxy
  by_cases hy : y = i.succ
  · subst y
    rw [Function.update_self]
    by_cases hx : x = i.succ
    · rw [hx, Function.update_self]
    · rw [Function.update_of_ne hx]
      have hval : x.val ≠ i.val + 1 := fun he => hx (Fin.ext he)
      exact hf (show x.val ≤ i.val by
        change x.val ≤ i.val + 1 at hxy
        omega)
  · rw [Function.update_of_ne hy]
    by_cases hx : x = i.succ
    · rw [hx, Function.update_self]
      exact hf (show i.val ≤ y.val by
        subst x
        change i.val + 1 ≤ y.val at hxy
        omega)
    · rw [Function.update_of_ne hx]
      exact hf hxy

private theorem antitone_update_castSucc {n : ℕ} {f : Fin (n + 1) → ℝ} (hf : Antitone f)
    (i : Fin n) : Antitone (Function.update f i.castSucc (f i.succ)) := by
  intro x y hxy
  by_cases hx : x = i.castSucc
  · subst x
    rw [Function.update_self]
    by_cases hy : y = i.castSucc
    · rw [hy, Function.update_self]
    · rw [Function.update_of_ne hy]
      have hval : y.val ≠ i.val := fun he => hy (Fin.ext he)
      exact hf (show i.val + 1 ≤ y.val by
        change i.val ≤ y.val at hxy
        omega)
  · rw [Function.update_of_ne hx]
    by_cases hy : y = i.castSucc
    · rw [hy, Function.update_self]
      exact hf (show x.val ≤ i.val + 1 by
        subst y
        change x.val ≤ i.val at hxy
        omega)
    · rw [Function.update_of_ne hy]
      exact hf hxy

private theorem weighted_mul_mean_le_mean_mul {I : Type*} [Fintype I] [LinearOrder I]
    (w b c : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hb : Antitone b) (hc : Antitone c) :
    (∑ i, w i * b i) * (∑ i, w i * c i) ≤ ∑ i, w i * (b i * c i) := by
  have hpos : 0 ≤ ∑ i, ∑ j, (w i * w j) * ((b i - b j) * (c i - c j)) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply mul_nonneg (mul_nonneg (hw i) (hw j))
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hb hij)) (sub_nonneg.mpr (hc hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hb hji)) (sub_nonpos.mpr (hc hji))
  have hid : (∑ i, ∑ j, (w i * w j) * ((b i - b j) * (c i - c j))) =
      2 * ((∑ i, w i * (b i * c i)) - (∑ i, w i * b i) * (∑ i, w i * c i)) := by
    have e (i j : I) : (w i * w j) * ((b i - b j) * (c i - c j)) =
        (w i * (b i * c i)) * w j - (w i * b i) * (w j * c j) -
          (w i * c i) * (w j * b j) + w i * (w j * (b j * c j)) := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw₁, mul_one,
      one_mul]
    ring
  rw [hid] at hpos
  linarith

private theorem height_raise_le {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i)
    (x y z : Fin (n + 1) → ℝ) (i : Fin n) (hx : x i.succ < x i.castSucc)
    (hcase : y i.succ ≤ x i.succ ∨ (y i.succ = y i.castSucc ∧ z i.succ = z i.castSucc)) :
    let M := fun f : Fin (n + 1) → ℝ => ∑ i, w i * f i
    let H := fun u => 2 * M (fun i => min (min (u i) (y i)) (z i)) -
      M (fun i => min (u i) (y i)) * M z - M (fun i => min (u i) (z i)) * M y -
      M (fun i => min (y i) (z i)) * M u + M u * M y * M z
    0 ≤ M y → 0 ≤ M (fun i => min (y i) (z i)) - M y * M z →
      H x ≤ H (Function.update x i.castSucc (x i.succ)) →
      H (Function.update x i.succ (x i.castSucc)) ≤ H x := by
  classical
  intro M H hMy hbc hdn
  let J (j : Fin (n + 1)) (a : ℝ) := 2 * min (min a (y j)) (z j) -
    min a (y j) * M z - min a (z j) * M y -
    M (fun j => min (y j) (z j)) * a + a * M y * M z
  have heval (u : Fin (n + 1) → ℝ) : H u = ∑ j, w j * J j (u j) := by
    rw [show (∑ j, w j * J j (u j)) =
        ∑ j, (2 * (w j * min (min (u j) (y j)) (z j)) -
          (w j * min (u j) (y j)) * M z - (w j * min (u j) (z j)) * M y -
          M (fun j => min (y j) (z j)) * (w j * u j) + (w j * u j) * (M y * M z)) by
        apply sum_congr rfl
        intro j _
        dsimp only [J]
        ring]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, H, M]
    ring
  have hupd (j : Fin (n + 1)) (r : ℝ) :
      H (Function.update x j r) - H x = w j * (J j r - J j (x j)) := by
    rw [heval, heval, ← sum_sub_distrib, sum_eq_single j]
    · simp [mul_sub]
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  apply sub_nonpos.mp
  rw [hupd]
  apply mul_nonpos_of_nonneg_of_nonpos (hw _).le
  rcases hcase with hlow | ⟨hy, hz⟩
  · apply sub_nonpos.mpr
    dsimp only [J]
    rw [min_eq_right (hlow.trans hx.le), min_eq_right hlow]
    have hm : min (x i.succ) (z i.succ) ≤ min (x i.castSucc) (z i.succ) :=
      min_le_min hx.le le_rfl
    nlinarith only [mul_nonneg hbc (sub_nonneg.mpr hx.le), mul_nonneg hMy (sub_nonneg.mpr hm)]
  · have hflat (a : ℝ) : J i.castSucc a = J i.succ a := by
      dsimp only [J]
      rw [hy, hz]
    rw [← hflat, ← hflat]
    have h := sub_nonneg.mpr hdn
    rw [hupd] at h
    exact sub_nonpos.mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right h (hw _)))

private theorem monotone_of_height_optimal {n : ℕ}
    (Good : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Prop)
    (gswap : ∀ x y z, Good x y z → Good y x z) (grot : ∀ x y z, Good x y z → Good y z x)
    (hanti : ∀ x y z, Good x y z → Antitone y ∧ Antitone z)
    (hstep : ∀ x y z, Good x y z → ∀ i : Fin n, x i.succ < x i.castSucc →
      (y i.succ ≤ x i.succ ∨ (y i.succ = y i.castSucc ∧ z i.succ = z i.castSucc)) → False)
    (x y z : Fin (n + 1) → ℝ) (h : Good x y z) : Monotone x := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  by_contra! hx
  have hraise (a b c : Fin (n + 1) → ℝ) (h : Good a b c)
      (ha : a i.succ < a i.castSucc)
      (hh : b i.succ ≤ a i.succ ∨
        (b i.succ = b i.castSucc ∧ c i.succ = c i.castSucc)) : False :=
    hstep a b c h i ha hh
  by_cases hy : y i.succ < y i.castSucc
  · rcases le_total (y i.succ) (x i.succ) with hle | hle
    · exact hraise x y z h hx (Or.inl hle)
    · exact hraise y x z (gswap x y z h) hy (Or.inl hle)
  · by_cases hz : z i.succ < z i.castSucc
    · have h' : Good z x y := grot y z x (grot x y z h)
      have hxz : Good x z y := gswap z x y h'
      rcases le_total (z i.succ) (x i.succ) with hle | hle
      · exact hraise x z y hxz hx (Or.inl hle)
      · exact hraise z x y h' hz (Or.inl hle)
    · have hy' := ((hanti _ _ _ h).1 (Fin.castSucc_le_succ i)).antisymm (le_of_not_gt hy)
      have hz' := ((hanti _ _ _ h).2 (Fin.castSucc_le_succ i)).antisymm (le_of_not_gt hz)
      exact hraise x y z h hx (Or.inr ⟨hy', hz'⟩)

private theorem height_constant_nonneg (H : ℝ → ℝ → ℝ → ℝ)
    (cs : ∀ u v w, H u v w = H v u w) (cr : ∀ u v w, H u v w = H v w u)
    (hsorted : ∀ u v w, 0 ≤ u → v ≤ 1 → w ≤ 1 → u ≤ v → v ≤ w → 0 ≤ H u v w)
    (x y z : ℝ) (ux : x ∈ Icc (0 : ℝ) 1) (uy : y ∈ Icc (0 : ℝ) 1)
    (uz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ H x y z := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact hsorted _ _ _ ux.1 uy.2 uz.2 hxy hyz
    · rcases le_total x z with hxz | hzx
      · rw [cr, cr, cs]
        exact hsorted _ _ _ ux.1 uz.2 uy.2 hxz hzy
      · rw [cr, cr]
        exact hsorted _ _ _ uz.1 ux.2 uy.2 hzx hxy
  · rcases le_total x z with hxz | hzx
    · rw [cs]
      exact hsorted _ _ _ uy.1 ux.2 uz.2 hyx hxz
    · rcases le_total y z with hyz | hzy
      · rw [cr]
        exact hsorted _ _ _ uy.1 uz.2 ux.2 hyz hzx
      · rw [cs, cr, cr]
        exact hsorted _ _ _ uz.1 uy.2 ux.2 hzy hyx

private theorem isCompact_antitone_unit_heights (n : ℕ) :
    IsCompact {f : Fin (n + 1) → ℝ | Antitone f ∧ ∀ i, f i ∈ Icc (0 : ℝ) 1} := by
  let P := Fin (n + 1) → ℝ
  have hclosed : IsClosed {f : P | Antitone f} := by
    have e : {f : P | Antitone f} = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {f : P | f j ≤ f i} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter]
      rfl
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i)
  have e : {f : P | Antitone f ∧ ∀ i, f i ∈ Icc (0 : ℝ) 1} =
      Icc (0 : P) 1 ∩ {f : P | Antitone f} := by
    ext f
    constructor
    · exact fun ⟨hf, hf₀⟩ => ⟨⟨fun i => (hf₀ i).1, fun i => (hf₀ i).2⟩, hf⟩
    · exact fun ⟨⟨hf₀, hf₁⟩, hf⟩ => ⟨hf, fun i => ⟨hf₀ i, hf₁ i⟩⟩
  rw [e]
  exact isCompact_Icc.inter_right hclosed

private theorem height_nonneg_of_minimum {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1)
    (H : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (r : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    let P := Fin (n + 1) → ℝ
    let M := fun f : P => ∑ i, w i * f i
    let ok := fun f : P => Antitone f ∧ ∀ i, f i ∈ Icc (0 : ℝ) 1
    let K : Set (P × P × P) := {f | ok f} ×ˢ ({f | ok f} ×ˢ {f | ok f})
    let H₀ := fun t : P × P × P => H t.1 t.2.1 t.2.2
    let V := fun t : P × P × P => (∑ i, t.1 i) + (∑ i, t.2.1 i) + (∑ i, t.2.2 i)
    let L := K ∩ {t | H₀ t = H₀ r}
    (∀ a b c, H a b c = 2 * M (fun i => min (min (a i) (b i)) (c i)) -
      M (fun i => min (a i) (b i)) * M c - M (fun i => min (a i) (c i)) * M b -
      M (fun i => min (b i) (c i)) * M a + M a * M b * M c) →
    ∀ s ∈ L, (∀ u ∈ K, H₀ s ≤ H₀ u) → (∀ u ∈ L, V u ≤ V s) → 0 ≤ H₀ s := by
  classical
  intro P M ok K H₀ V L hH s hs hsmin hmax
  have hswap (x y z : P) : H x y z = H y x z := by
    rw [hH, hH]
    simp only [min_comm (x _) (y _)]
    ring
  have hrotate (x y z : P) : H x y z = H y z x := by
    rw [hH, hH]
    have e : (fun i => min (min (x i) (y i)) (z i)) =
        fun i => min (min (y i) (z i)) (x i) := by
      funext i
      exact (min_assoc _ _ _).trans (min_comm _ _)
    rw [e]
    simp only [min_comm (z _) (x _), min_comm (y _) (x _)]
    ring
  have hbc (b c : P) (hb : ok b) (hc : ok c) : 0 ≤ M (fun i => min (b i) (c i)) - M b * M c := by
    apply sub_nonneg.mpr
    refine (weighted_mul_mean_le_mean_mul w b c (fun i => (hw i).le) hw₁ hb.1 hc.1).trans ?_
    apply sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (hw i).le
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (hc.2 i).2 (hb.2 i).1
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb.2 i).2 (hc.2 i).1
  have hstep : ∀ (x y z : P), (x, y, z) ∈ L →
      (∀ t' ∈ K, H x y z ≤ H₀ t') → (∀ t' ∈ L, V t' ≤ V (x, y, z)) →
      ∀ i : Fin n, x i.succ < x i.castSucc →
        (y i.succ ≤ x i.succ ∨
          (y i.succ = y i.castSucc ∧ z i.succ = z i.castSucc)) → False := by
    intro x y z ht' hmin' hmax' i hx hcase
    let up := Function.update x i.succ (x i.castSucc)
    let dn := Function.update x i.castSucc (x i.succ)
    have hx' : ok x := ht'.1.1
    have hy' : ok y := ht'.1.2.1
    have hz' : ok z := ht'.1.2.2
    have hop : ok up := ⟨antitone_update_succ hx'.1 i, fun j => by
      by_cases h : j = i.succ
      · simpa [up, h] using hx'.2 i.castSucc
      · simpa [up, h] using hx'.2 j⟩
    have hdn : ok dn := ⟨antitone_update_castSucc hx'.1 i, fun j => by
      by_cases h : j = i.castSucc
      · simpa [dn, h] using hx'.2 i.succ
      · simpa [dn, h] using hx'.2 j⟩
    have hminup : H x y z ≤ H up y z := hmin' (up, y, z) ⟨hop, hy', hz'⟩
    have hmindn : H x y z ≤ H dn y z := hmin' (dn, y, z) ⟨hdn, hy', hz'⟩
    have hMy : 0 ≤ M y := sum_nonneg fun j _ => mul_nonneg (hw j).le (hy'.2 j).1
    have hv : H up y z ≤ H x y z := by
      rw [hH, hH] at hmindn ⊢
      exact height_raise_le w hw x y z i hx hcase hMy (hbc y z hy' hz') hmindn
    have hLup : (up, y, z) ∈ L := ⟨⟨hop, hy', hz'⟩, (hv.antisymm hminup).trans ht'.2⟩
    have hgt : (∑ i, x i) < ∑ i, up i := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i.succ, mem_univ _, ?_⟩
      · by_cases h : j = i.succ
        · simpa only [up, h, Function.update_self] using hx.le
        · simp [up, h]
      · simpa only [up, Function.update_self] using hx
    have hm := hmax' _ hLup
    dsimp only [V] at hm
    linarith
  let Good (x y z : P) :=
    (x, y, z) ∈ L ∧ (∀ t' ∈ K, H x y z ≤ H₀ t') ∧
      (∀ t' ∈ L, V t' ≤ V (x, y, z))
  have gswap (x y z : P) (h : Good x y z) : Good y x z := by
    refine ⟨⟨⟨h.1.1.2.1, h.1.1.1, h.1.1.2.2⟩, ?_⟩, ?_, ?_⟩
    · exact (hswap x y z).symm.trans h.1.2
    · intro t' ht'
      exact (hswap x y z).symm.trans_le (h.2.1 t' ht')
    · intro t' ht'
      have e : V (x, y, z) = V (y, x, z) := by dsimp [V]; ring
      exact (h.2.2 t' ht').trans_eq e
  have grot (x y z : P) (h : Good x y z) : Good y z x := by
    refine ⟨⟨⟨h.1.1.2.1, h.1.1.2.2, h.1.1.1⟩, ?_⟩, ?_, ?_⟩
    · exact (hrotate x y z).symm.trans h.1.2
    · intro t' ht'
      exact (hrotate x y z).symm.trans_le (h.2.1 t' ht')
    · intro t' ht'
      have e : V (x, y, z) = V (y, z, x) := by dsimp [V]; ring
      exact (h.2.2 t' ht').trans_eq e
  have hmono : ∀ x y z, Good x y z → Monotone x :=
    monotone_of_height_optimal Good gswap grot
      (fun _ _ _ h => ⟨h.1.1.2.1.1, h.1.1.2.2.1⟩)
      (fun x y z h => hstep x y z h.1 h.2.1 h.2.2)
  obtain ⟨x, y, z⟩ := s
  have hg : Good x y z := ⟨hs, hsmin, hmax⟩
  have constant (f : P) (hf : Antitone f) (hm : Monotone f) : f = fun _ => f 0 := by
    funext i
    exact (hf (Fin.zero_le i)).antisymm (hm (Fin.zero_le i))
  have hx := constant x hg.1.1.1.1 (hmono x y z hg)
  have hy := constant y hg.1.1.2.1.1 (hmono y z x (grot x y z hg))
  have hz := constant z hg.1.1.2.2.1 (hmono z x y (grot y z x (grot x y z hg)))
  have hconst (v : ℝ) : M (fun _ => v) = v := by
    dsimp only [M]
    rw [← sum_mul, hw₁, one_mul]
  let C (a : ℝ) : P := fun _ => a
  have hsorted (u v w : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (hw : w ≤ 1)
      (huv : u ≤ v) (hvw : v ≤ w) : 0 ≤ H (C u) (C v) (C w) := by
    rw [hH]
    dsimp only [C]
    simp only [min_eq_left huv, min_eq_left hvw, min_eq_left (huv.trans hvw), hconst]
    have e : 2 * u - u * w - u * v - v * u + u * v * w = u * (1 - v) * (2 - w) := by ring
    rw [e]
    exact mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hv)) (sub_nonneg.mpr (by linarith))
  have cs (u v w : ℝ) : H (C u) (C v) (C w) = H (C v) (C u) (C w) := hswap _ _ _
  have cr (u v w : ℝ) : H (C u) (C v) (C w) = H (C v) (C w) (C u) := hrotate _ _ _
  have hopt : 0 ≤ H (C (x 0)) (C (y 0)) (C (z 0)) :=
    height_constant_nonneg (fun u v w => H (C u) (C v) (C w)) cs cr hsorted
      (x 0) (y 0) (z 0) (hg.1.1.1.2 0) (hg.1.1.2.1.2 0) (hg.1.1.2.2.2 0)
  have hs0 : 0 ≤ H x y z := by
    have ex : x = C (x 0) := hx
    have ey : y = C (y 0) := hy
    have ez : z = C (z 0) := hz
    calc
      _ ≤ H (C (x 0)) (C (y 0)) (C (z 0)) := hopt
      _ = H x y z := by
        calc
          _ = H x (C (y 0)) (C (z 0)) := congrArg (fun u => H u (C (y 0)) (C (z 0))) ex.symm
          _ = H x y (C (z 0)) := congrArg (fun u => H x u (C (z 0))) ey.symm
          _ = H x y z := congrArg (H x y) ez.symm
  exact hs0

private theorem continuous_height_correlation {n : ℕ} (w : Fin (n + 1) → ℝ) :
    let P := Fin (n + 1) → ℝ
    let M := fun f : P => ∑ i, w i * f i
    let H₀ := fun t : P × P × P => 2 * M (fun i => min (min (t.1 i) (t.2.1 i)) (t.2.2 i)) -
      M (fun i => min (t.1 i) (t.2.1 i)) * M t.2.2 -
      M (fun i => min (t.1 i) (t.2.2 i)) * M t.2.1 -
      M (fun i => min (t.2.1 i) (t.2.2 i)) * M t.1 + M t.1 * M t.2.1 * M t.2.2
    Continuous H₀ := by
  intro P M H₀
  have hM : Continuous M := by
    dsimp only [M]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hH₀ : Continuous H₀ := by
    have hx : Continuous (fun t : P × P × P => t.1) := continuous_fst
    have hy : Continuous (fun t : P × P × P => t.2.1) := continuous_fst.comp continuous_snd
    have hz : Continuous (fun t : P × P × P => t.2.2) := continuous_snd.comp continuous_snd
    have e (i : Fin (n + 1)) : Continuous (fun t : P × P × P => t.1 i) :=
      (continuous_apply i).comp hx
    have f (i : Fin (n + 1)) : Continuous (fun t : P × P × P => t.2.1 i) :=
      (continuous_apply i).comp hy
    have g (i : Fin (n + 1)) : Continuous (fun t : P × P × P => t.2.2 i) :=
      (continuous_apply i).comp hz
    have hxy := hM.comp (continuous_pi fun i => (e i).min (f i))
    have hxz := hM.comp (continuous_pi fun i => (e i).min (g i))
    have hyz := hM.comp (continuous_pi fun i => (f i).min (g i))
    have hxyz := hM.comp (continuous_pi fun i => ((e i).min (f i)).min (g i))
    exact ((((hxyz.const_mul 2).sub (hxy.mul (hM.comp hz))).sub (hxz.mul (hM.comp hy))).sub
      (hyz.mul (hM.comp hx))).add (((hM.comp hx).mul (hM.comp hy)).mul (hM.comp hz))
  exact hH₀

private theorem exists_minimum_maximizing {P : Type*} [TopologicalSpace P]
    {K : Set P} (hc : IsCompact K) (hne : K.Nonempty)
    {H V : P → ℝ} (hH : Continuous H) (hV : Continuous V) :
    ∃ s ∈ K, (∀ u ∈ K, H s ≤ H u) ∧
      (∀ u ∈ K, H u = H s → V u ≤ V s) := by
  obtain ⟨t, ht, hmin⟩ := hc.exists_isMinOn hne hH.continuousOn
  let L := K ∩ {u | H u = H t}
  have hL : IsCompact L := hc.inter_right (isClosed_eq hH continuous_const)
  obtain ⟨s, hs, hmax⟩ := hL.exists_isMaxOn ⟨t, ht, rfl⟩ hV.continuousOn
  exact ⟨s, hs.1, fun u hu => hs.2.trans_le (hmin hu),
    fun u hu he => hmax ⟨hu, he.trans hs.2⟩⟩

/-- The height form of the three-function correlation inequality. The columns can carry
unequal positive masses and the heights can be arbitrary real numbers in the unit interval. -/
theorem two_chain_indicator_height_bound {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 < w i) (hw₁ : ∑ i, w i = 1) (a b c : Fin (n + 1) → ℝ)
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha₀ : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb₀ : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (hc₀ : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    let M := fun f : Fin (n + 1) → ℝ => ∑ i, w i * f i
    0 ≤ 2 * M (fun i => min (min (a i) (b i)) (c i)) -
      M (fun i => min (a i) (b i)) * M c - M (fun i => min (a i) (c i)) * M b -
      M (fun i => min (b i) (c i)) * M a + M a * M b * M c := by
  classical
  intro M
  let P := Fin (n + 1) → ℝ
  let ok (f : P) := Antitone f ∧ ∀ i, f i ∈ Icc (0 : ℝ) 1
  let H (a b c : P) := 2 * M (fun i => min (min (a i) (b i)) (c i)) -
    M (fun i => min (a i) (b i)) * M c - M (fun i => min (a i) (c i)) * M b -
    M (fun i => min (b i) (c i)) * M a + M a * M b * M c
  change 0 ≤ H a b c
  let S : Set P := {a | ok a}
  let K : Set (P × P × P) := S ×ˢ (S ×ˢ S)
  let H₀ (t : P × P × P) := H t.1 t.2.1 t.2.2
  let V (t : P × P × P) := (∑ i, t.1 i) + (∑ i, t.2.1 i) + (∑ i, t.2.2 i)
  have hS : IsCompact S := isCompact_antitone_unit_heights n
  have hK : IsCompact K := hS.prod (hS.prod hS)
  have hmem : (a, b, c) ∈ K := ⟨⟨ha, ha₀⟩, ⟨hb, hb₀⟩, ⟨hc, hc₀⟩⟩
  have hH₀ : Continuous H₀ := continuous_height_correlation w
  have hV : Continuous V := by
    have hsum : Continuous (fun f : P => ∑ i, f i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    exact ((hsum.comp continuous_fst).add (hsum.comp (continuous_fst.comp continuous_snd))).add
      (hsum.comp (continuous_snd.comp continuous_snd))
  obtain ⟨s, hs, hsmin, hsmax⟩ := exists_minimum_maximizing hK ⟨_, hmem⟩ hH₀ hV
  have hnon : 0 ≤ H₀ s :=
    height_nonneg_of_minimum w hw hw₁ H s (fun _ _ _ => rfl) s ⟨hs, rfl⟩ hsmin
      (fun _ hu => hsmax _ hu.1 hu.2)
  exact hnon.trans (hsmin (a, b, c) hmem)

private theorem height_bound_of_nonneg_weights {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (a b c : Fin (n + 1) → ℝ)
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ha₀ : ∀ i, a i ∈ Icc (0 : ℝ) 1) (hb₀ : ∀ i, b i ∈ Icc (0 : ℝ) 1)
    (hc₀ : ∀ i, c i ∈ Icc (0 : ℝ) 1) :
    let M := fun f : Fin (n + 1) → ℝ => ∑ i, w i * f i
    0 ≤ 2 * M (fun i => min (min (a i) (b i)) (c i)) -
      M (fun i => min (a i) (b i)) * M c - M (fun i => min (a i) (c i)) * M b -
      M (fun i => min (b i) (c i)) * M a + M a * M b * M c := by
  intro M
  let W (t : ℝ) (i : Fin (n + 1)) := (1 - t) * w i + t / ((n : ℝ) + 1)
  let N (t : ℝ) (f : Fin (n + 1) → ℝ) := ∑ i, W t i * f i
  let H t := 2 * N t (fun i => min (min (a i) (b i)) (c i)) -
    N t (fun i => min (a i) (b i)) * N t c - N t (fun i => min (a i) (c i)) * N t b -
    N t (fun i => min (b i) (c i)) * N t a + N t a * N t b * N t c
  have hcont : Continuous H := by unfold H N W; fun_prop
  have h0 : N 0 = M := by funext f; simp [N, M, W]
  have hlimit : 0 ≤ H 0 := by
    have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ H t := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have hw' (i : Fin (n + 1)) : 0 < W t i := by
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hw i))
          (div_pos ht.1 (by positivity))
      have hsum : ∑ i, W t i = 1 := by
        simp only [W, sum_add_distrib, ← mul_sum, hw₁, mul_one, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      exact two_chain_indicator_height_bound (W t) hw' hsum a b c ha hb hc ha₀ hb₀ hc₀
    exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hv
  simpa only [H, h0] using hlimit

private theorem tendsto_nat_floor_mul_div (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌊((n : ℝ) + 1) * x⌋₊ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 x) := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) by
      simpa using tendsto_const_nhds.sub hlim)
    tendsto_const_nhds ?_ ?_
  · intro n
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hf := Nat.lt_floor_add_one (((n : ℝ) + 1) * x)
    apply (le_div_iff₀ hd).2
    calc
      _ = ((n : ℝ) + 1) * x - 1 := by field_simp
      _ ≤ _ := by linarith
  · intro n
    have hd : 0 < (n : ℝ) + 1 := by positivity
    exact (div_le_iff₀ hd).2 (by
      rw [mul_comm x]
      exact Nat.floor_le (mul_nonneg hd.le hx))

/-- Factor rounded decreasing heights through one finite ordered coordinate. Its index is
the reverse of the sum of the three rounded heights. Equal indices force equality of all
three heights, since the profiles are each monotone in the same direction. -/
private theorem exists_antitone_factor_of_quantized_heights {X : Type*} [LinearOrder X]
    (N : ℕ) (a b c : X → ℕ) (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (haN : ∀ x, a x ≤ N) (hbN : ∀ x, b x ≤ N) (hcN : ∀ x, c x ≤ N) :
    let i := fun x => (⟨3 * N - (a x + b x + c x), by
      have : 3 * N - (a x + b x + c x) ≤ 3 * N := Nat.sub_le ..
      omega⟩ : Fin (3 * N + 1))
    ∃ A B C : Fin (3 * N + 1) → ℕ, Antitone A ∧ Antitone B ∧ Antitone C ∧
      (∀ j, A j ≤ N) ∧ (∀ j, B j ≤ N) ∧ (∀ j, C j ≤ N) ∧
      (∀ x, A (i x) = a x) ∧ (∀ x, B (i x) = b x) ∧ ∀ x, C (i x) = c x := by
  intro i
  have hidx (x y : X) (h : i x ≤ i y) :
      a y ≤ a x ∧ b y ≤ b x ∧ c y ≤ c x := by
    rcases le_total x y with hxy | hyx
    · exact ⟨ha hxy, hb hxy, hc hxy⟩
    · have h₁ := ha hyx
      have h₂ := hb hyx
      have h₃ := hc hyx
      have hx := haN x
      have hy := hbN x
      have hz := hcN x
      have hx' := haN y
      have hy' := hbN y
      have hz' := hcN y
      change 3 * N - (a x + b x + c x) ≤ 3 * N - (a y + b y + c y) at h
      omega
  have hfact (d : X → ℕ) (hdN : ∀ x, d x ≤ N) (hd : ∀ x y, i x ≤ i y → d y ≤ d x) :
      ∃ D : Fin (3 * N + 1) → ℕ, Antitone D ∧ (∀ j, D j ≤ N) ∧ ∀ x, D (i x) = d x := by
    let S (j : Fin (3 * N + 1)) : Set ℕ := insert 0 (d '' {x | j ≤ i x})
    have hne (j) : (S j).Nonempty := ⟨0, by simp [S]⟩
    have hle (j) : ∀ v ∈ S j, v ≤ N := by
      rintro _ (rfl | ⟨x, _, rfl⟩)
      · exact Nat.zero_le _
      · exact hdN _
    have hbd (j) : BddAbove (S j) := ⟨N, hle j⟩
    refine ⟨fun j => sSup (S j), ?_, ?_, ?_⟩
    · intro j k hjk
      refine csSup_le_csSup (hbd j) (hne k) ?_
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · simp [S]
      · exact Or.inr ⟨x, hjk.trans hx, rfl⟩
    · exact fun j => csSup_le (hne j) (hle j)
    · intro x
      apply le_antisymm
      · apply csSup_le (hne _)
        rintro _ (rfl | ⟨y, hy, rfl⟩)
        · exact Nat.zero_le _
        · exact hd x y hy
      · exact le_csSup (hbd _) (Or.inr ⟨x, (show i x ≤ i x from le_rfl), rfl⟩)
  obtain ⟨A, hA, hAN, hAi⟩ := hfact a haN (fun x y h => (hidx x y h).1)
  obtain ⟨B, hB, hBN, hBi⟩ := hfact b hbN (fun x y h => (hidx x y h).2.1)
  obtain ⟨C, hC, hCN, hCi⟩ := hfact c hcN (fun x y h => (hidx x y h).2.2)
  exact ⟨A, B, C, hA, hB, hC, hAN, hBN, hCN, hAi, hBi, hCi⟩

private theorem integral_height_bound {X : Type*} [LinearOrder X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (a b c : X → ℝ)
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (haM : Measurable a) (hbM : Measurable b) (hcM : Measurable c)
    (ha₀ : ∀ x, a x ∈ Icc (0 : ℝ) 1) (hb₀ : ∀ x, b x ∈ Icc (0 : ℝ) 1)
    (hc₀ : ∀ x, c x ∈ Icc (0 : ℝ) 1) :
    let M := fun f : X → ℝ => ∫ x, f x ∂μ
    0 ≤ 2 * M (fun i => min (min (a i) (b i)) (c i)) -
      M (fun i => min (a i) (b i)) * M c - M (fun i => min (a i) (c i)) * M b -
      M (fun i => min (b i) (c i)) * M a + M a * M b * M c := by
  intro M
  let N (n : ℕ) : ℝ := (n : ℝ) + 1
  have hN (n : ℕ) : 0 < N n := by dsimp [N]; positivity
  let Q (n : ℕ) (f : X → ℝ) (x : X) := ⌊N n * f x⌋₊
  let R (n : ℕ) (f : X → ℝ) (x : X) := (Q n f x : ℝ) / N n
  let H (a b c : X → ℝ) := 2 * M (fun i => min (min (a i) (b i)) (c i)) -
    M (fun i => min (a i) (b i)) * M c - M (fun i => min (a i) (c i)) * M b -
    M (fun i => min (b i) (c i)) * M a + M a * M b * M c
  have hqM (n) (f : X → ℝ) (hf : Measurable f) : Measurable (Q n f) :=
    Nat.measurable_floor.comp (measurable_const.mul hf)
  have hrM (n) (f : X → ℝ) (hf : Measurable f) : Measurable (R n f) :=
    ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (hqM n f hf)).div_const _
  have hqBound (n) (f : X → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x) : Q n f x ≤ n + 1 := by
    dsimp only [Q]
    have h := Nat.floor_mono (show N n * f x ≤ (n + 1 : ℕ) from
      by simpa [N] using mul_le_mul_of_nonneg_left (hf x).2 (hN n).le)
    rwa [Nat.floor_natCast] at h
  have hrBound (n) (f : X → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x) :
      R n f x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hN n).le, (div_le_iff₀ (hN n)).2 ?_⟩
    rw [one_mul]
    dsimp only [N]
    exact_mod_cast hqBound n f hf x
  have hmono (n) (f : X → ℝ) (hf : Antitone f) : Antitone (Q n f) :=
    fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hf h) (hN n).le)
  have hd (n : ℕ) : 0 ≤ H (R n a) (R n b) (R n c) := by
    let m := n + 1
    let i (x : X) : Fin (3 * m + 1) := ⟨3 * m - (Q n a x + Q n b x + Q n c x), by omega⟩
    have hi : Measurable i := by
      let s (x : X) := 3 * m - (Q n a x + Q n b x + Q n c x)
      have hs : Measurable s :=
        measurable_const.sub (((hqM n a haM).add (hqM n b hbM)).add (hqM n c hcM))
      let j (k : ℕ) : Fin (3 * m + 1) := if h : k < 3 * m + 1 then ⟨k,h⟩ else 0
      have e : i = j ∘ s := by
        funext x
        have h : s x < 3 * m + 1 := by dsimp [s]; omega
        simp only [Function.comp_apply, j, dite_eq_left h]
        rfl
      rw [e]
      exact (measurable_of_countable j).comp hs
    let ν := μ.map i
    have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).2
      (inferInstance : IsProbabilityMeasure μ)
    let w (j : Fin (3 * m + 1)) := ν.real {j}
    have hw (j) : 0 ≤ w j := ENNReal.toReal_nonneg
    have heval (f : Fin (3 * m + 1) → ℝ) : M (fun x => f (i x)) = ∑ j, w j * f j := by
      dsimp only [M]
      rw [← integral_map hi.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      exact integral_fintype Integrable.of_finite
    have hw₁ : ∑ j, w j = 1 := by simpa [M, mul_one] using (heval (fun _ => 1)).symm
    obtain ⟨A, B, C, hA, hB, hC, hAN, hBN, hCN, hAi, hBi, hCi⟩ :=
      exists_antitone_factor_of_quantized_heights m (Q n a) (Q n b) (Q n c)
        (hmono n a ha) (hmono n b hb) (hmono n c hc)
        (hqBound n a ha₀) (hqBound n b hb₀) (hqBound n c hc₀)
    let D (f : Fin (3 * m + 1) → ℕ) (j : Fin (3 * m + 1)) := (f j : ℝ) / N n
    have hD (f : Fin (3 * m + 1) → ℕ) (hf : Antitone f) : Antitone (D f) :=
      fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast hf h) (hN n).le
    have hD₀ (f : Fin (3 * m + 1) → ℕ) (hf : ∀ j, f j ≤ m) (j) :
        D f j ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) (hN n).le, (div_le_iff₀ (hN n)).2 ?_⟩
      rw [one_mul]
      dsimp only [N]
      exact_mod_cast hf j
    have ea : R n a = fun x => D A (i x) := by
      funext x
      change (Q n a x : ℝ) / N n = (A (i x) : ℝ) / N n
      rw [show A (i x) = Q n a x from hAi x]
    have eb : R n b = fun x => D B (i x) := by
      funext x
      change (Q n b x : ℝ) / N n = (B (i x) : ℝ) / N n
      rw [show B (i x) = Q n b x from hBi x]
    have ec : R n c = fun x => D C (i x) := by
      funext x
      change (Q n c x : ℝ) / N n = (C (i x) : ℝ) / N n
      rw [show C (i x) = Q n c x from hCi x]
    rw [ea, eb, ec]
    dsimp only [H]
    rw [heval (fun j => min (min (D A j) (D B j)) (D C j)),
      heval (fun j => min (D A j) (D B j)), heval (fun j => min (D A j) (D C j)),
      heval (fun j => min (D B j) (D C j)), heval (D A), heval (D B), heval (D C)]
    exact height_bound_of_nonneg_weights w hw hw₁ (D A) (D B) (D C)
      (hD A hA) (hD B hB) (hD C hC) (hD₀ A hAN) (hD₀ B hBN) (hD₀ C hCN)
  have ht (f : X → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : X) :
      Tendsto (fun n => R n f x) atTop (𝓝 (f x)) := tendsto_nat_floor_mul_div _ (hf x).1
  have hconv (F : ℕ → X → ℝ) (f : X → ℝ) (hm : ∀ n, Measurable (F n))
      (hb : ∀ n x, F n x ∈ Icc (0 : ℝ) 1)
      (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
      Tendsto (fun n => M (F n)) atTop (𝓝 (M f)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hb n x).1]
        exact (hb n x).2)
      (Eventually.of_forall ht)
  have hmin₀ {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
      min u v ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩
  have hmin2 (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
      (hf₀ : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg₀ : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => M (fun x => min (R n f x) (R n g x))) atTop
        (𝓝 (M (fun x => min (f x) (g x)))) :=
    hconv _ _ (fun n => (hrM n f hf).min (hrM n g hg))
      (fun n x => hmin₀ (hrBound n f hf₀ x) (hrBound n g hg₀ x))
      (fun x => (ht f hf₀ x).min (ht g hg₀ x))
  have hmin3 : Tendsto (fun n => M (fun x => min (min (R n a x) (R n b x)) (R n c x))) atTop
      (𝓝 (M (fun x => min (min (a x) (b x)) (c x)))) :=
    hconv _ _ (fun n => ((hrM n a haM).min (hrM n b hbM)).min (hrM n c hcM))
      (fun n x => hmin₀ (hmin₀ (hrBound n a ha₀ x) (hrBound n b hb₀ x)) (hrBound n c hc₀ x))
      (fun x => ((ht a ha₀ x).min (ht b hb₀ x)).min (ht c hc₀ x))
  have hA := hconv (fun n => R n a) a (fun n => hrM n a haM) (fun n => hrBound n a ha₀) (ht a ha₀)
  have hB := hconv (fun n => R n b) b (fun n => hrM n b hbM) (fun n => hrBound n b hb₀) (ht b hb₀)
  have hC := hconv (fun n => R n c) c (fun n => hrM n c hcM) (fun n => hrBound n c hc₀) (ht c hc₀)
  have hab := hmin2 a b haM hbM ha₀ hb₀
  have hac := hmin2 a c haM hcM ha₀ hc₀
  have hbc := hmin2 b c hbM hcM hb₀ hc₀
  exact ge_of_tendsto ((((hmin3.const_mul 2).sub (hab.mul hC)).sub (hac.mul hB)).sub
    (hbc.mul hA) |>.add ((hA.mul hB).mul hC)) (Eventually.of_forall hd)

private theorem integrable_of_measurable_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (h : Measurable f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable f μ :=
  (integrable_const B).mono' h.aestronglyMeasurable (Eventually.of_forall hB)

private theorem indicator_height_reduction {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S T U : Set (X × Y)) (hS : MeasurableSet S) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (lS : IsLowerSet S) (lT : IsLowerSet T) (lU : IsLowerSet U) :
    let M := fun f : X × Y → ℝ => ∫ x, f x ∂μ.prod ν
    let a := S.indicator (fun _ => (1 : ℝ))
    let b := T.indicator (fun _ => (1 : ℝ))
    let c := U.indicator (fun _ => (1 : ℝ))
    0 ≤ 2 * M (fun x => a x * b x * c x) - M (fun x => a x * b x) * M c -
      M (fun x => a x * c x) * M b - M (fun x => b x * c x) * M a + M a * M b * M c := by
  intro M a b c
  let sect (A : Set (X × Y)) (x : X) := {y : Y | (x, y) ∈ A}
  let height (A : Set (X × Y)) (x : X) := ν.real (sect A x)
  have hsect {A : Set (X × Y)} (hA : MeasurableSet A) (x : X) :
      MeasurableSet (sect A x) := hA.preimage (measurable_const.prodMk measurable_id)
  have hanti {A : Set (X × Y)} (hA : IsLowerSet A) : Antitone (height A) :=
    fun _ _ hxy => measureReal_mono (fun _ hz => hA (Prod.mk_le_mk.mpr ⟨hxy, le_rfl⟩) hz)
  have hunit (A : Set (X × Y)) (x : X) : height A x ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq (by simp)⟩
  have hm {A : Set (X × Y)} (hA : MeasurableSet A) : Measurable (height A) := by
    let F := A.indicator (fun _ : X × Y => (1 : ℝ))
    have hF : StronglyMeasurable F := (measurable_const.indicator hA).stronglyMeasurable
    have e (x : X) : (∫ y, F (x, y) ∂ν) = height A x := by
      change (∫ y, (sect A x).indicator (fun _ => (1 : ℝ)) y ∂ν) = _
      exact integral_indicator_one (hsect hA x)
    simpa only [e] using (hF.integral_prod_right' (ν := ν)).measurable
  have hM {A : Set (X × Y)} (hA : MeasurableSet A) :
      M (A.indicator (fun _ => (1 : ℝ))) = ∫ x, height A x ∂μ := by
    dsimp only [M]
    rw [integral_prod]
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (∫ y, (sect A x).indicator (fun _ => (1 : ℝ)) y ∂ν) = _
        exact integral_indicator_one (hsect hA x)
    · exact integrable_of_measurable_norm_le (measurable_const.indicator hA)
        (B := 1) (fun x => by by_cases hx : x ∈ A <;> simp [Set.indicator, hx])
  have hmin {A B : Set (X × Y)} (lA : IsLowerSet A) (lB : IsLowerSet B) (x : X) :
      height (A ∩ B) x = min (height A x) (height B x) := by
    have hsub : sect A x ⊆ sect B x ∨ sect B x ⊆ sect A x := by
      by_contra! h
      obtain ⟨y, hyA, hyB⟩ := not_subset.mp h.1
      obtain ⟨z, hzB, hzA⟩ := not_subset.mp h.2
      rcases le_total y z with hyz | hzy
      · exact hyB (lB (Prod.mk_le_mk.mpr ⟨le_rfl, hyz⟩) hzB)
      · exact hzA (lA (Prod.mk_le_mk.mpr ⟨le_rfl, hzy⟩) hyA)
    change ν.real (sect A x ∩ sect B x) = _
    rcases hsub with h | h
    · rw [inter_eq_left.mpr h, min_eq_left (measureReal_mono h)]
    · rw [inter_eq_right.mpr h, min_eq_right (measureReal_mono h)]
  have mulInd (A B : Set (X × Y)) :
      (fun x => A.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) x) =
        (A ∩ B).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [Set.indicator, ha, hb]
  have hAB : (fun x => a x * b x) = (S ∩ T).indicator (fun _ => (1 : ℝ)) := mulInd S T
  have hAC : (fun x => a x * c x) = (S ∩ U).indicator (fun _ => (1 : ℝ)) := mulInd S U
  have hBC : (fun x => b x * c x) = (T ∩ U).indicator (fun _ => (1 : ℝ)) := mulInd T U
  have hABC : (fun x => a x * b x * c x) = (S ∩ T ∩ U).indicator (fun _ => (1 : ℝ)) := by
    simpa only [← hAB] using mulInd (S ∩ T) U
  have hma : M a = ∫ x, height S x ∂μ := hM hS
  have hmb : M b = ∫ x, height T x ∂μ := hM hT
  have hmc : M c = ∫ x, height U x ∂μ := hM hU
  rw [hABC, hAB, hAC, hBC, hM (hS.inter hT), hM (hS.inter hU), hM (hT.inter hU),
    hM ((hS.inter hT).inter hU), hma, hmb, hmc]
  simp_rw [hmin (lS.inter lT) lU, hmin lS lT, hmin lS lU, hmin lT lU]
  exact integral_height_bound μ (height S) (height T) (height U)
    (hanti lS) (hanti lT) (hanti lU) (hm hS) (hm hT) (hm hU)
    (hunit S) (hunit T) (hunit U)

private theorem integral_mul_eq_integral_level_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f u : X → ℝ} (hf : Measurable f)
    {B : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) (hu : Integrable u μ) :
    (∫ x, f x * u x ∂μ) = ∫ t in Ioc (0 : ℝ) B,
      ∫ x, ({x | t ≤ f x} : Set X).indicator (fun _ => (1 : ℝ)) x * u x ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 B)
  let S : Set (X × ℝ) := {p | p.2 ≤ f p.1}
  have hs : MeasurableSet S := measurableSet_le measurable_snd (hf.comp measurable_fst)
  let F := S.indicator (fun p : X × ℝ => u p.1)
  have hF : Integrable F (μ.prod ν) := (hu.comp_fst ν).indicator hs
  calc
    _ = ∫ x, ∫ t, F (x, t) ∂ν ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      have e : (fun t => F (x, t)) =
          fun t => (Iic (f x)).indicator (fun _ => (1 : ℝ)) t * u x := by
        funext t
        by_cases ht : t ≤ f x <;> simp [F, S, Set.indicator, ht]
      dsimp only
      rw [e, integral_mul_const]
      change _ = (∫ t, (Iic (f x)).indicator (1 : ℝ → ℝ) t ∂ν) * u x
      rw [integral_indicator_one measurableSet_Iic]
      have hset : Iic (f x) ∩ Ioc 0 B = Ioc 0 (f x) := by
        ext t
        simp only [mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans (hfB x)⟩⟩
      dsimp only [ν]
      rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (hf₀ x)]
    _ = ∫ t, ∫ x, F (x, t) ∂μ ∂ν := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : t ≤ f x <;> simp [F, S, Set.indicator, hx]

private theorem correlation_score_identity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (a b c : X → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (B : ℝ) (haB : ∀ x, ‖a x‖ ≤ B) (hbB : ∀ x, ‖b x‖ ≤ B) (hcB : ∀ x, ‖c x‖ ≤ B) :
    let M := fun f : X → ℝ => ∫ x, f x ∂μ
    let L := fun x => 2 * (b x * c x) - b x * M c - c x * M b +
      (M b * M c - M (fun x => b x * c x))
    M (fun x => a x * L x) = 2 * M (fun x => a x * b x * c x) - M (fun x => a x * b x) * M c -
      M (fun x => a x * c x) * M b - M (fun x => b x * c x) * M a + M a * M b * M c := by
  intro M L
  have ha' := integrable_of_measurable_norm_le (μ := μ) ha haB
  have hb' := integrable_of_measurable_norm_le (μ := μ) hb hbB
  have hc' := integrable_of_measurable_norm_le (μ := μ) hc hcB
  have hab := hb'.bdd_mul ha.aestronglyMeasurable (Eventually.of_forall haB)
  have hac := hc'.bdd_mul ha.aestronglyMeasurable (Eventually.of_forall haB)
  have habc := hab.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hcB)
  have e (x : X) : a x * L x = 2 * (a x * b x * c x) - (a x * b x) * M c -
      (a x * c x) * M b + a x * (M b * M c - M (fun x => b x * c x)) := by
    dsimp only [L]
    ring
  let f₁ (x : X) := 2 * (a x * b x * c x)
  let f₂ (x : X) := (a x * b x) * M c
  let f₃ (x : X) := (a x * c x) * M b
  let f₄ (x : X) := a x * (M b * M c - M (fun x => b x * c x))
  have i₁ : Integrable f₁ μ := habc.const_mul 2
  have i₂ : Integrable f₂ μ := hab.mul_const _
  have i₃ : Integrable f₃ μ := hac.mul_const _
  have i₄ : Integrable f₄ μ := ha'.mul_const _
  calc
    _ = ∫ x, (f₁ - f₂ - f₃ + f₄) x ∂μ :=
      integral_congr_ae (Eventually.of_forall e)
    _ = _ := by
      rw [integral_add' ((i₁.sub i₂).sub i₃) i₄, integral_sub' (i₁.sub i₂) i₃, integral_sub' i₁ i₂]
      simp only [f₁, f₂, f₃, f₄, M, integral_const_mul, integral_mul_const]
      ring

private theorem correlation_nonneg_of_level_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (a b c : X → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (B : ℝ) (ha₀ : ∀ x, 0 ≤ a x) (haB : ∀ x, a x ≤ B)
    (hbB : ∀ x, ‖b x‖ ≤ B) (hcB : ∀ x, ‖c x‖ ≤ B) :
    let M := fun f : X → ℝ => ∫ x, f x ∂μ
    let H := fun a => 2 * M (fun x => a x * b x * c x) - M (fun x => a x * b x) * M c -
      M (fun x => a x * c x) * M b - M (fun x => b x * c x) * M a + M a * M b * M c
    (∀ t ∈ Ioc (0 : ℝ) B, 0 ≤ H (({x | t ≤ a x} : Set X).indicator (fun _ => 1))) →
      0 ≤ H a := by
  intro M H hlevel
  let L (x : X) := 2 * (b x * c x) - b x * M c - c x * M b +
    (M b * M c - M (fun x => b x * c x))
  have hb' := integrable_of_measurable_norm_le (μ := μ) hb hbB
  have hc' := integrable_of_measurable_norm_le (μ := μ) hc hcB
  have hbc := hc'.bdd_mul hb.aestronglyMeasurable (Eventually.of_forall hbB)
  have hL : Integrable L μ :=
    ((((hbc.const_mul 2).sub (hb'.mul_const _)).sub (hc'.mul_const _)).add (integrable_const _))
  have heval : M (fun x => a x * L x) = H a :=
    correlation_score_identity μ a b c ha hb hc B
      (fun x => by rw [Real.norm_of_nonneg (ha₀ x)]; exact haB x) hbB hcB
  rw [← heval]
  change 0 ≤ ∫ x, a x * L x ∂μ
  rw [integral_mul_eq_integral_level_mul μ ha ha₀ haB hL]
  apply integral_nonneg_of_ae
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  let I := ({x | t ≤ a x} : Set X).indicator (fun _ => (1 : ℝ))
  have hI : Measurable I := measurable_const.indicator (measurableSet_le measurable_const ha)
  have hIB (x : X) : ‖I x‖ ≤ max 1 B := by
    by_cases hx : t ≤ a x
    · simp [I, hx]
    · simp [I, hx, le_max_iff]
  have hEq : M (fun x => I x * L x) = H I :=
    correlation_score_identity μ I b c hI hb hc (max 1 B) hIB
      (fun x => (hbB x).trans (le_max_right _ _)) (fun x => (hcB x).trans (le_max_right _ _))
  change 0 ≤ M (fun x => I x * L x)
  rw [hEq]
  exact hlevel t ht

private theorem integral_three_function_antitone {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b c : X × Y → ℝ) (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (haM : Measurable a) (hbM : Measurable b) (hcM : Measurable c)
    (B : ℝ) (hB : 1 ≤ B)
    (ha₀ : ∀ x, a x ∈ Icc (0 : ℝ) B) (hb₀ : ∀ x, b x ∈ Icc (0 : ℝ) B)
    (hc₀ : ∀ x, c x ∈ Icc (0 : ℝ) B) :
    let M := fun f : X × Y → ℝ => ∫ x, f x ∂μ.prod ν
    0 ≤ 2 * M (fun x => a x * b x * c x) - M (fun x => a x * b x) * M c -
      M (fun x => a x * c x) * M b - M (fun x => b x * c x) * M a + M a * M b * M c := by
  intro M
  let H (a b c : X × Y → ℝ) := 2 * M (fun x => a x * b x * c x) -
    M (fun x => a x * b x) * M c - M (fun x => a x * c x) * M b -
    M (fun x => b x * c x) * M a + M a * M b * M c
  change 0 ≤ H a b c
  let I (A : Set (X × Y)) := A.indicator (fun _ => (1 : ℝ))
  let q (f : X × Y → ℝ) (t : ℝ) := {x | t ≤ f x}
  let good (f : X × Y → ℝ) := Measurable f ∧ Antitone f ∧ ∀ x, f x ∈ Icc (0 : ℝ) B
  have hq {f : X × Y → ℝ} (hf : good f) (t : ℝ) :
      MeasurableSet (q f t) ∧ IsLowerSet (q f t) :=
    ⟨measurableSet_le measurable_const hf.1, fun _ _ hxy hy => hy.trans (hf.2.1 hxy)⟩
  have hI {A : Set (X × Y)} (hA : MeasurableSet A) (lA : IsLowerSet A) : good (I A) := by
    refine ⟨measurable_const.indicator hA, ?_, ?_⟩
    · intro x y hxy
      by_cases hy : y ∈ A
      · have hx := lA hxy hy
        simp [I, hx, hy]
      · by_cases hx : x ∈ A <;> simp [I, hx, hy]
    · intro x
      by_cases hx : x ∈ A
      · simpa [I, hx] using hB
      · simp [I, hx, zero_le_one.trans hB]
  have hswap (f g h : X × Y → ℝ) : H f g h = H g f h := by
    dsimp only [H]
    simp only [mul_comm (f _) (g _)]
    ring
  have hrotate (f g h : X × Y → ℝ) : H f g h = H g h f := by
    have e : (fun x => f x * g x * h x) = fun x => g x * h x * f x := by
      funext x
      ring
    dsimp only [H]
    rw [e]
    simp only [mul_comm (f _) (g _), mul_comm (f _) (h _)]
    ring
  have hlayer (f g h : X × Y → ℝ) (hf : good f) (hg : good g) (hh : good h)
      (hpos : ∀ t, 0 ≤ H (I (q f t)) g h) : 0 ≤ H f g h := by
    exact correlation_nonneg_of_level_nonneg (μ.prod ν) f g h hf.1 hg.1 hh.1 B
      (fun x => (hf.2.2 x).1) (fun x => (hf.2.2 x).2)
      (fun x => by rw [Real.norm_of_nonneg (hg.2.2 x).1]; exact (hg.2.2 x).2)
      (fun x => by rw [Real.norm_of_nonneg (hh.2.2 x).1]; exact (hh.2.2 x).2)
      (fun t _ => hpos t)
  have hone (f : X × Y → ℝ) (hf : good f) (S T : Set (X × Y))
      (hS : MeasurableSet S ∧ IsLowerSet S) (hT : MeasurableSet T ∧ IsLowerSet T) :
      0 ≤ H f (I S) (I T) :=
    hlayer f (I S) (I T) hf (hI hS.1 hS.2) (hI hT.1 hT.2) fun t =>
      indicator_height_reduction μ ν (q f t) S T (hq hf t).1 hS.1 hT.1
        (hq hf t).2 hS.2 hT.2
  have htwo (f g : X × Y → ℝ) (hf : good f) (hg : good g) (S : Set (X × Y))
      (hS : MeasurableSet S ∧ IsLowerSet S) : 0 ≤ H f g (I S) := by
    rw [hswap]
    apply hlayer g f (I S) hg hf (hI hS.1 hS.2)
    intro t
    rw [hswap]
    exact hone f hf (q g t) S (hq hg t) hS
  have hga : good a := ⟨haM, ha, ha₀⟩
  have hgb : good b := ⟨hbM, hb, hb₀⟩
  have hgc : good c := ⟨hcM, hc, hc₀⟩
  rw [hrotate, hrotate]
  apply hlayer c a b hgc hga hgb
  intro t
  rw [hrotate]
  exact htwo a b hga hgb (q c t) (hq hgc t)

/-- The three-function higher correlation is nonnegative on the product of two
linearly ordered probability spaces. The proof allows either common monotonicity direction,
and places no restriction on the atoms or the marginal weights. -/
theorem higherCorrelation_nonneg_two_chains {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Fin 3 → X × Y → ℝ) (hf : ∀ i, Measurable (f i))
    (hmono : (∀ i, Antitone (f i)) ∨ ∀ i, Monotone (f i))
    (B : ℝ) (hB : ∀ i x, f i x ∈ Icc (0 : ℝ) B) :
    0 ≤ higherCorrelation (μ.prod ν) univ f := by
  rw [higherCorrelation_fin_three]
  let C := max 1 B
  have hC : 1 ≤ C := le_max_left _ _
  have hFC (i : Fin 3) (x : X × Y) : f i x ∈ Icc (0 : ℝ) C :=
    ⟨(hB i x).1, (hB i x).2.trans (le_max_right _ _)⟩
  rcases hmono with h | h
  · exact integral_three_function_antitone μ ν (f 0) (f 1) (f 2) (h 0) (h 1) (h 2)
      (hf 0) (hf 1) (hf 2) C hC (hFC 0) (hFC 1) (hFC 2)
  · let μ' : Measure Xᵒᵈ := μ
    let ν' : Measure Yᵒᵈ := ν
    let f' (i : Fin 3) (x : Xᵒᵈ × Yᵒᵈ) := f i x
    have : IsProbabilityMeasure μ' := ‹IsProbabilityMeasure μ›
    have : IsProbabilityMeasure ν' := ‹IsProbabilityMeasure ν›
    have hd (i : Fin 3) : Antitone (α := Xᵒᵈ × Yᵒᵈ) (f' i) := by
      intro x y hxy
      apply h i
      exact ⟨hxy.1, hxy.2⟩
    exact integral_three_function_antitone μ' ν' (f' 0) (f' 1) (f' 2) (hd 0) (hd 1) (hd 2)
      (hf 0) (hf 1) (hf 2) C hC (hFC 0) (hFC 1) (hFC 2)

/-- The unit-square specialization uses the product of the two unit-interval Lebesgue laws. -/
theorem higherCorrelation_nonneg_unit_square
    (f : Fin 3 → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ) (hf : ∀ i, Measurable (f i))
    (hmono : (∀ i, Antitone (f i)) ∨ ∀ i, Monotone (f i))
    (B : ℝ) (hB : ∀ i x, f i x ∈ Icc (0 : ℝ) B) :
    0 ≤ higherCorrelation ((volume : Measure (Set.Icc (0 : ℝ) 1)).prod volume) univ f :=
  higherCorrelation_nonneg_two_chains volume volume f hf hmono B hB

/-- Finite chains with discrete measurable structures and any probability weights. -/
theorem higherCorrelation_nonneg_finite_two_chains {X Y : Type*}
    [LinearOrder X] [LinearOrder Y] [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Fin 3 → X × Y → ℝ) (hmono : (∀ i, Antitone (f i)) ∨ ∀ i, Monotone (f i))
    (B : ℝ) (hB : ∀ i x, f i x ∈ Icc (0 : ℝ) B) :
    0 ≤ higherCorrelation (μ.prod ν) univ f :=
  higherCorrelation_nonneg_two_chains μ ν f (fun i => measurable_of_finite (f i)) hmono B hB

end PercLib.Probability
