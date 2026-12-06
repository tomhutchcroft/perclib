/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Analysis.PowerLawConvolution
public import PercLib.Models.LongRange.PowerLaw

/-!
# Weighted sums under radial cutoff bounds

Dyadic inner shells and the lattice power-law tail bound control real power sums
of a rapidly decaying kernel. The shell comparisons use the maximum norm.

## Main results

* `tsum_ite_max_one_norm_rpow_le` gives the inner-shell estimate.
* `radial_cutoff_weighted_power_sums` gives summability and uniform bounds for the
  unweighted and square-weighted powers.
-/

@[expose] public section

open scoped ENNReal

namespace PercLib.Analysis

open PercLib.Models.LongRange

private theorem tsum_ite_max_one_norm_le {d : ℕ} {t : ℝ} (ht : 0 < t) :
    (∑' x : Fin d → ℤ, if max 1 ‖x‖ ≤ t then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (3 ^ d * t ^ (d : ℝ)) := by
  classical
  by_cases ht₁ : 1 ≤ t
  · let n := ⌊t⌋₊
    have hmem (x : Fin d → ℤ) : max 1 ‖x‖ ≤ t ↔ ‖x‖ ≤ n := by
      rw [max_le_iff, and_iff_right ht₁, ← natCast_floor_norm x, Nat.cast_le,
        Nat.le_floor_iff ht.le]
    simp_rw [hmem]
    let S : Set (Fin d → ℤ) := {x | ‖x‖ ≤ (n : ℝ)}
    calc
      _ = ∑' _ : S, (1 : ℝ≥0∞) := (tsum_subtype S (fun _ ↦ 1)).symm
      _ = (((2 * n + 1) ^ d : ℕ) : ℝ≥0∞) := by
        have hf : Finite S := (finite_norm_le (d := d) n).to_subtype
        rw [ENNReal.tsum_const, mul_one, ENat.card_eq_coe_natCard,
          ENat.toENNReal_coe]
        congr 1
        exact card_norm_le d n
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, Real.rpow_natCast, ← mul_pow]
        apply ENNReal.ofReal_le_ofReal
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le ht.le]) d
  · have hfalse (x : Fin d → ℤ) : ¬ max 1 ‖x‖ ≤ t := fun h ↦
      ht₁ ((le_max_left _ _).trans h)
    simp [hfalse]

/-- The inner-shell power sum for a nonnegative exponent strictly below the dimension. -/
theorem tsum_ite_max_one_norm_rpow_le {d : ℕ} {a r : ℝ}
    (ha : 0 ≤ a) (had : a < d) (hr : 0 < r) :
    (∑' x : Fin d → ℤ, if max 1 ‖x‖ ≤ r then ENNReal.ofReal ((max 1 ‖x‖) ^ (-a)) else 0) ≤
      ENNReal.ofReal (3 ^ d * 2 ^ a / (1 - 2 ^ (a - d)) * r ^ ((d : ℝ) - a)) :=
  tsum_ite_le_rpow_le_of_count (fun _ ↦ le_max_left _ _)
    (fun _ ht ↦ tsum_ite_max_one_norm_le ht) (by positivity) ha had hr

private theorem rpow_cutoff_le {h : ℝ → ℝ} {s B N η q : ℝ}
    (hs : 1 ≤ s) (hhs : 0 ≤ h s) (hB : 0 ≤ B) (hη : 0 < η)
    (hdecay : s ^ N * h s ≤ B) (hq : q ≤ N * η) :
    h s ^ η ≤ B ^ η * s ^ (-q) := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hpow : h s ≤ B * s ^ (-N) := by
    rw [Real.rpow_neg hs₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hs₀ _)]
    simpa only [mul_comm] using hdecay
  calc
    _ ≤ (B * s ^ (-N)) ^ η := Real.rpow_le_rpow hhs hpow hη.le
    _ = B ^ η * s ^ ((-N) * η) := by
      rw [Real.mul_rpow hB (Real.rpow_nonneg hs₀.le _), ← Real.rpow_mul hs₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) (Real.rpow_nonneg hB _)

private theorem radial_cutoff_weighted_bound {d : ℕ} (hd : 1 ≤ d)
    {α η C : ℝ} (hα : 0 < α) (hαd : α ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hC : 0 < C) (h : ℝ → ℝ) (hh : ∀ s > 0, h s ∈ Set.Ioc 0 1)
    (hdecay : ∀ N : ℝ, 0 < N → ∃ B > 0, ∀ s ≥ 1, s ^ N * h s ≤ B)
    {p : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 2) :
    ∃ K > 0, ∀ r ≥ 1, ∀ τ : (Fin d → ℤ) → ℝ, (∀ x, τ x ∈ Set.Icc 0 1) →
      (∀ x, x ≠ 0 → τ x ≤ C * ‖x‖ ^ (-(d : ℝ) + α) * h (‖x‖ / r)) →
      Summable (fun x ↦ ‖x‖ ^ p * τ x ^ η) ∧
        (∑' x, ‖x‖ ^ p * τ x ^ η) ≤ K * r ^ ((d : ℝ) - η * ((d : ℝ) - α) + p) := by
  classical
  let a := η * ((d : ℝ) - α)
  let β := (d : ℝ) - a
  have hda : 0 ≤ (d : ℝ) - α := sub_nonneg.mpr hαd
  have ha : 0 ≤ a := mul_nonneg hη.le hda
  have hβ : 0 < β := by
    have hle : a ≤ (d : ℝ) - α := mul_le_of_le_one_left hda hη₁
    dsimp [β]
    linarith
  have had : a < d := sub_pos.mp hβ
  -- Use a single decay order for both weights, then reduce the tail to order d + 1.
  let q := β + p + 1
  let N := (β + 3) / η
  have hN : 0 < N := div_pos (by linarith) hη
  have hqN : q ≤ N * η := by
    dsimp [q, N]
    rw [div_mul_cancel₀ _ hη.ne']
    linarith
  obtain ⟨B, hB, hBdecay⟩ := hdecay N hN
  let I : ℝ := 3 ^ d * 2 ^ a / (1 - 2 ^ (a - d))
  let L : ℝ := ((2 * d * 3 ^ (d - 1) : ℕ) : ℝ) * 2
  have hI : 0 ≤ I := by
    dsimp [I]
    have hden : (2 : ℝ) ^ (a - d) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr had)
    positivity
  have hL : 0 ≤ L := by positivity
  let K := 1 + C ^ η * I + C ^ η * B ^ η * L
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun r hr τ hτ hup ↦ ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let F (x : Fin d → ℤ) := ‖x‖ ^ p * τ x ^ η
  let w (x : Fin d → ℤ) : ℝ := max 1 ‖x‖
  let inner (x : Fin d → ℤ) := if w x ≤ r then ENNReal.ofReal (w x ^ (-a)) else 0
  let outer (x : Fin d → ℤ) :=
    ENNReal.ofReal (if r ≤ ‖x‖ then ‖x‖ ^ (-((d : ℝ) + 1)) else 0)
  let A := C ^ η * r ^ p
  let E := C ^ η * B ^ η * r ^ q
  have hA : 0 ≤ A := by positivity
  have hE : 0 ≤ E := by positivity
  have hF₀ (x : Fin d → ℤ) : 0 ≤ F x := by
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hτ x).1 _)
  have hroot : F 0 ≤ 1 := by
    dsimp only [F]
    rw [norm_zero]
    simpa only [one_mul] using mul_le_mul (Real.zero_rpow_le_one p)
      (Real.rpow_le_one (hτ 0).1 (hτ 0).2 hη.le) (Real.rpow_nonneg (hτ 0).1 _) zero_le_one
  have hpt (x : Fin d → ℤ) (hx : x ≠ 0) :
      τ x ^ η ≤ C ^ η * ‖x‖ ^ (-a) * h (‖x‖ / r) ^ η := by
    have hs : 0 < ‖x‖ / r := div_pos (norm_pos_iff.mpr hx) hr₀
    refine (Real.rpow_le_rpow (hτ x).1 (hup x hx) hη.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (hh _ hs).1.le, Real.mul_rpow hC.le (by positivity),
      ← Real.rpow_mul (norm_nonneg x), show (-(d : ℝ) + α) * η = -a by
        dsimp only [a]
        ring]
  have hinner := tsum_ite_max_one_norm_rpow_le (d := d) ha had hr₀
  have houter : ∑' x, outer x ≤ ENNReal.ofReal (L * r ^ (-1 : ℝ)) := by
    simpa only [outer, L, one_div_one, show (1 : ℝ) + 1 = 2 by norm_num, mul_assoc] using
      tsum_ofReal_powerLaw_tail_le hd (α := 1) zero_lt_one hr
  have hmajorant (x : Fin d → ℤ) :
      ENNReal.ofReal (F x) ≤ (if x = 0 then 1 else 0) +
        (ENNReal.ofReal A * inner x + ENNReal.ofReal E * outer x) := by
    by_cases hx : x = 0
    · refine (ENNReal.ofReal_le_ofReal (hx ▸ hroot)).trans ?_
      simp [hx]
    have hz₁ : 1 ≤ ‖x‖ := by
      rw [← natCast_floor_norm x]
      exact_mod_cast Nat.one_le_iff_ne_zero.2
        (fun h ↦ hx ((floor_norm_eq_zero_iff x).1 h))
    have hs : 0 < ‖x‖ / r := div_pos (norm_pos_iff.mpr hx) hr₀
    by_cases hxr : ‖x‖ ≤ r
    · have hi : w x = ‖x‖ := max_eq_right hz₁
      have hbound : F x ≤ A * ‖x‖ ^ (-a) := by
        dsimp only [F, A]
        calc
          _ ≤ ‖x‖ ^ p * (C ^ η * ‖x‖ ^ (-a) * h (‖x‖ / r) ^ η) :=
            mul_le_mul_of_nonneg_left (hpt x hx) (by positivity)
          _ ≤ r ^ p * (C ^ η * ‖x‖ ^ (-a) * 1) := by
            exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hxr hp)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_one (hh _ hs).1.le (hh _ hs).2 hη.le)
                (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (norm_nonneg x) _)))
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg hC.le _)
                (Real.rpow_nonneg (norm_nonneg x) _)) (Real.rpow_nonneg (hh _ hs).1.le _))
              (Real.rpow_nonneg hr₀.le _)
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
      rw [ENNReal.ofReal_mul hA]
      simpa only [hx, ite_false, zero_add, inner, hi, hxr, ite_true] using
        (le_add_right le_rfl : ENNReal.ofReal A * ENNReal.ofReal (‖x‖ ^ (-a)) ≤
          ENNReal.ofReal A * ENNReal.ofReal (‖x‖ ^ (-a)) + ENNReal.ofReal E * outer x)
    · have hxr' : r ≤ ‖x‖ := (lt_of_not_ge hxr).le
      have hsr : 1 ≤ ‖x‖ / r := (le_div_iff₀ hr₀).2 (by simpa using hxr')
      have hcut := rpow_cutoff_le hsr (hh _ hs).1.le hB.le hη (hBdecay _ hsr) hqN
      have hexp : (‖x‖ / r) ^ (-q) = ‖x‖ ^ (-q) * r ^ q := by
        rw [Real.div_rpow (norm_nonneg _) hr₀.le, Real.rpow_neg hr₀.le, div_inv_eq_mul]
      have hbound : F x ≤ E * ‖x‖ ^ (-((d : ℝ) + 1)) := by
        calc
          _ ≤ ‖x‖ ^ p * (C ^ η * ‖x‖ ^ (-a) * h (‖x‖ / r) ^ η) :=
            mul_le_mul_of_nonneg_left (hpt x hx) (by positivity)
          _ ≤ ‖x‖ ^ p * (C ^ η * ‖x‖ ^ (-a) * (B ^ η * (‖x‖ / r) ^ (-q))) := by
            gcongr
          _ = E * ((‖x‖ ^ p * ‖x‖ ^ (-a)) * ‖x‖ ^ (-q)) := by
            dsimp only [E]
            rw [hexp]
            ring
          _ = _ := by
            rw [← Real.rpow_add (norm_pos_iff.mpr hx), ← Real.rpow_add (norm_pos_iff.mpr hx)]
            congr 2
            dsimp [q, β]
            ring
      refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
      rw [ENNReal.ofReal_mul hE]
      simpa only [hx, ite_false, zero_add, outer, hxr', ite_true] using
        (le_add_left le_rfl : ENNReal.ofReal E * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))) ≤
          ENNReal.ofReal A * inner x +
            ENNReal.ofReal E * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
  have hOrigin : (∑' x : Fin d → ℤ, if x = 0 then (1 : ℝ≥0∞) else 0) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro x hx
      simp [hx]
  have hsum : (∑' x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal (K * r ^ (β + p)) := by
    calc
      _ ≤ ∑' x, ((if x = 0 then 1 else 0) +
          (ENNReal.ofReal A * inner x + ENNReal.ofReal E * outer x)) :=
        tsum_le_tsum hmajorant
      _ = 1 + ENNReal.ofReal A * (∑' x, inner x) + ENNReal.ofReal E * (∑' x, outer x) := by
        rw [tsum_add, tsum_add, hOrigin, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, add_assoc]
      _ ≤ 1 + (ENNReal.ofReal A * ENNReal.ofReal (I * r ^ β)) +
          (ENNReal.ofReal E * ENNReal.ofReal (L * r ^ (-1 : ℝ))) := by
        gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hscale : 1 ≤ r ^ (β + p) := Real.one_le_rpow hr (by linarith)
        have hin : A * (I * r ^ β) = (C ^ η * I) * r ^ (β + p) := by
          dsimp only [A]
          rw [Real.rpow_add hr₀]
          ring
        have hout : E * (L * r ^ (-1 : ℝ)) = (C ^ η * B ^ η * L) * r ^ (β + p) := by
          calc
            _ = (C ^ η * B ^ η * L) * (r ^ q * r ^ (-1 : ℝ)) := by
              dsimp only [E]
              ring
            _ = _ := by
              have hq : q + (-1) = β + p := by
                dsimp only [q]
                ring
              rw [← Real.rpow_add hr₀, hq]
        rw [hin, hout]
        dsimp only [K]
        linarith
  have hS := (summable_iff_tsum_ofReal_ne_top hF₀).2
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)
  rw [← ENNReal.ofReal_tsum_of_nonneg hF₀ hS] at hsum
  exact ⟨hS, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum⟩

/-- Uniform radial cutoff estimates for the unweighted and square-weighted kernel powers. -/
theorem radial_cutoff_weighted_power_sums {d : ℕ} (hd : 1 ≤ d)
    {α η C : ℝ} (hα : 0 < α) (hαd : α ≤ d) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hC : 0 < C) (h : ℝ → ℝ) (_hmono : AntitoneOn h (Set.Ioi 0))
    (hh : ∀ s > 0, h s ∈ Set.Ioc 0 1)
    (hdecay : ∀ N : ℝ, 0 < N → ∃ B > 0, ∀ s ≥ 1, s ^ N * h s ≤ B) :
    let β := (d : ℝ) - η * ((d : ℝ) - α)
    ∃ C₀ C₂ : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ ∀ r ≥ 1, ∀ τ : (Fin d → ℤ) → ℝ,
      (∀ x, τ x ∈ Set.Icc 0 1) →
      (∀ x, x ≠ 0 → τ x ≤ C * ‖x‖ ^ (-(d : ℝ) + α) * h (‖x‖ / r)) →
      Summable (fun x ↦ τ x ^ η) ∧ (∑' x, τ x ^ η) ≤ C₀ * r ^ β ∧
      Summable (fun x ↦ ‖x‖ ^ (2 : ℕ) * τ x ^ η) ∧
        (∑' x, ‖x‖ ^ (2 : ℕ) * τ x ^ η) ≤ C₂ * r ^ (β + 2) := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    radial_cutoff_weighted_bound hd hα hαd hη hη₁ hC h hh hdecay
      (p := 0) le_rfl (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    radial_cutoff_weighted_bound hd hα hαd hη hη₁ hC h hh hdecay
      (p := 2) (by norm_num) le_rfl
  refine ⟨C₀, C₂, hC₀, hC₂, fun r hr τ hτ hup ↦ ?_⟩
  have hs₀ := h₀ r hr τ hτ hup
  have hs₂ := h₂ r hr τ hτ hup
  simp only [Real.rpow_zero, one_mul, add_zero] at hs₀
  norm_cast at hs₂
  exact ⟨hs₀.1, hs₀.2, hs₂.1, hs₂.2⟩

end PercLib.Analysis
