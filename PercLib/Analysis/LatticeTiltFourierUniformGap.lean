/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.LatticeStepExponentialTilt
public import PercLib.Analysis.LatticeStepFourierStrictModulus

/-!
# Uniform Fourier gap for tilted lattice steps

Joint continuity of the Fourier average in the tilt and torus frequency
allows a compact maximum away from the identity.
-/

public section

open Finset UnitAddTorus

namespace PercLib.Analysis

/-- The finite tilted Fourier average is jointly continuous in the tilt and frequency. -/
theorem continuous_lattice_tilt_fourier {d : ℕ}
    (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) :
    let w (tilt : Fin d → ℝ) (z : Fin d → ℤ) :=
      p z * Real.exp (∑ i, tilt i * (z i : ℝ))
    let q (tilt : Fin d → ℝ) (z : Fin d → ℤ) := w tilt z / ∑ y ∈ S, w tilt y
    Continuous (fun t : (Fin d → ℝ) × UnitAddTorus (Fin d) =>
      ∑ z ∈ S, (q t.1 z : ℂ) * mFourier z t.2) := by
  intro w q
  have hw (z : Fin d → ℤ) : Continuous (fun tilt => w tilt z) := by
    exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const))
  have hM : Continuous (fun tilt => ∑ y ∈ S, w tilt y) :=
    continuous_finsetSum _ fun z _ => hw z
  refine continuous_finsetSum _ fun z _ => ?_
  have hq : Continuous (fun tilt => q tilt z) :=
    (hw z).div hM fun tilt => (lattice_step_exponential_tilt_mass_pos S p tilt hp hsum).ne'
  exact (Complex.continuous_ofReal.comp (hq.comp continuous_fst)).mul
    ((mFourier z).continuous.comp continuous_snd)

/-- On compact tilt and frequency sets, with zero excluded from the frequency set, the
Fourier norm of the tilted weights is uniformly bounded by a constant strictly below one. -/
theorem exists_norm_lattice_tilt_fourier_le_lt_one {d : ℕ}
    (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → ℝ)
    (hzero : 0 ∈ S) (hgen : AddSubgroup.closure (S : Set (Fin d → ℤ)) = ⊤)
    (hp : ∀ z ∈ S, 0 < p z) (hsum : ∑ z ∈ S, p z = 1)
    {Λ : Set (Fin d → ℝ)} {K : Set (UnitAddTorus (Fin d))}
    (hΛ : IsCompact Λ) (hK : IsCompact K) (hKzero : 0 ∉ K) :
    let w (tilt : Fin d → ℝ) (z : Fin d → ℤ) :=
      p z * Real.exp (∑ i, tilt i * (z i : ℝ))
    let q (tilt : Fin d → ℝ) (z : Fin d → ℤ) := w tilt z / ∑ y ∈ S, w tilt y
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ tilt ∈ Λ, ∀ θ ∈ K, ‖∑ z ∈ S, (q tilt z : ℂ) * mFourier z θ‖ ≤ ρ := by
  intro w q
  let F (t : (Fin d → ℝ) × UnitAddTorus (Fin d)) :=
    ‖∑ z ∈ S, (q t.1 z : ℂ) * mFourier z t.2‖
  have hF : Continuous F :=
    (continuous_lattice_tilt_fourier S p (fun z hz => (hp z hz).le) hsum).norm
  by_cases hne : (Λ ×ˢ K).Nonempty
  · obtain ⟨t, ht, htmax⟩ := (hΛ.prod hK).exists_isMaxOn hne hF.continuousOn
    have hM : 0 < ∑ y ∈ S, w t.1 y :=
      lattice_step_exponential_tilt_mass_pos S p t.1 (fun z hz => (hp z hz).le) hsum
    have hq (z : Fin d → ℤ) (hz : z ∈ S) : 0 < q t.1 z :=
      div_pos (mul_pos (hp z hz) (Real.exp_pos _)) hM
    have hqsum : ∑ z ∈ S, q t.1 z = 1 := by
      dsimp only [q]
      rw [← sum_div, div_self hM.ne']
    have htK : t.2 ∈ K := ht.2
    have htzero : t.2 ≠ 0 := by
      intro h
      exact hKzero (h ▸ htK)
    have htlt : F t < 1 := by
      change ‖∑ z ∈ S, (q t.1 z : ℂ) * mFourier z t.2‖ < 1
      refine lt_of_le_of_ne (norm_lattice_step_fourier_le_one S (q t.1)
        (fun z hz => (hq z hz).le) hqsum t.2) ?_
      exact fun heq => htzero
        ((norm_lattice_step_fourier_eq_one_iff S (q t.1) hzero hgen hq hqsum t.2).1 heq)
    refine ⟨F t, norm_nonneg _, htlt, ?_⟩
    intro tilt htilt θ hθ
    have hx : (tilt, θ) ∈ Λ ×ˢ K := ⟨htilt, hθ⟩
    change F (tilt, θ) ≤ F t
    exact htmax hx
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro tilt htilt θ hθ
    exact (hne ⟨(tilt, θ), htilt, hθ⟩).elim

end PercLib.Analysis
