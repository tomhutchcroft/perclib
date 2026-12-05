/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Analysis.DiscreteConvolution
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Decay of bubble convolutions

## Main results

* `tendsto_convolution_cofinite_of_squares`: convolution of square-summable kernels
  tends to zero outside finite sets.
* `tendsto_convolution_cofinite_of_mass`: convolution with a summable kernel preserves
  decay of a uniformly bounded kernel.
* `bubble_convolution_error_decay`: the bubble and displaced error are finite, bounded,
  and vanish outside finite sets.
* `bubble_error_norm_escape` and `exists_radius_bubble_error_le` specialize to
  norm escape and give a single cutoff for all pointwise smaller kernels.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace PercLib.Analysis
variable {Γ : Type*} [Group Γ]


private theorem tendsto_convolution_cofinite_of_small_tail (f g : Γ → ℝ≥0∞)
    (hf : ∀ y, f y ≠ ⊤) (hg : Tendsto g cofinite (𝓝 0))
    (htail : ∀ ε > 0, ∃ s : Finset Γ, ∀ z : Γ,
      (∑' x : {x // x ∉ s}, f x * g ((x : Γ)⁻¹ * z)) ≤ ε) :
    Tendsto (fun z => ∑' x, f x * g (x⁻¹ * z)) cofinite (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hhalf := ENNReal.half_pos hε.ne'
  obtain ⟨s, hs⟩ := htail (ε / 2) hhalf
  have hhead : Tendsto (fun z => ∑ y ∈ s, f y * g (y⁻¹ * z)) cofinite (𝓝 0) := by
    have hterm (y : Γ) : Tendsto (fun z => f y * g (y⁻¹ * z)) cofinite (𝓝 0) := by
      have hy := hg.comp ((Equiv.mulLeft y⁻¹).injective.tendsto_cofinite)
      simpa only [Equiv.coe_mulLeft, Function.comp_apply, mul_zero] using
        ENNReal.Tendsto.const_mul hy (Or.inr (hf y))
    simpa using tendsto_finsetSum s fun y _ => hterm y
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hhead (ε / 2) hhalf] with z hz
  calc
    _ = (∑ y ∈ s, f y * g (y⁻¹ * z)) + (∑' y : {y // y ∉ s}, f y * g ((y : Γ)⁻¹ * z)) :=
      (sum_add_tsum_compl s (fun y => f y * g (y⁻¹ * z))).symm
    _ ≤ ε / 2 + ε / 2 := add_le_add hz (hs z)
    _ = ε := ENNReal.add_halves ε

/-- The convolution of two nonnegative square-summable kernels vanishes along the cofinite
filter. Truncate the first factor, using Cauchy–Schwarz for the tail. -/
theorem tendsto_convolution_cofinite_of_squares (f g : Γ → ℝ≥0∞)
    (hf : (∑' x, f x ^ 2) < ⊤) (hg : (∑' x, g x ^ 2) < ⊤) :
    Tendsto (fun z => ∑' x, f x * g (x⁻¹ * z)) cofinite (𝓝 0) := by
  have hf' (x : Γ) : f x ≠ ⊤ := by
    intro hx
    have h := (le_tsum (fun y => f y ^ 2) x).trans_lt hf
    simp [hx] at h
  have hg' : Tendsto g cofinite (𝓝 0) := by
    have h := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hg.ne).ennrpow_const (1 / 2)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    refine h.congr fun x => ?_
    simpa [one_div] using
      (ENNReal.pow_rpow_inv_natCast (n := 2) (by norm_num) (g x))
  refine tendsto_convolution_cofinite_of_small_tail f g hf' hg' fun ε hε => ?_
  let M := (∑' y, g y ^ 2) ^ (1 / 2 : ℝ)
  have hM : M ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg.ne).ne
  have ht := (ENNReal.tendsto_tsum_compl_atTop_zero hf.ne).ennrpow_const (1 / 2)
  have ht' := ENNReal.Tendsto.mul_const ht (Or.inr hM)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at ht'
  obtain ⟨s, hs⟩ := ((ENNReal.tendsto_nhds_zero.1 ht') ε hε).exists
  refine ⟨s, fun z => ?_⟩
  have hsub : (∑' x : {x // x ∉ s}, g ((x : Γ)⁻¹ * z) ^ 2) ≤ ∑' x, g x ^ 2 := by
    let e : Γ ≃ Γ := (Equiv.inv Γ).trans (Equiv.mulRight z)
    exact tsum_comp_le_tsum_of_injective (e.injective.comp Subtype.coe_injective)
      (fun x => g x ^ 2)
  have hcs := tsum_mul_le_Lp_mul_Lq (fun x : {x // x ∉ s} => f x)
    (fun x => g ((x : Γ)⁻¹ * z)) Real.HolderConjugate.two_two
  simp only [ENNReal.rpow_two] at hcs
  exact (hcs.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hsub (by norm_num)))).trans hs

/-- A summable nonnegative kernel convolved with a uniformly bounded kernel that vanishes
on the cofinite filter still vanishes on that filter. -/
theorem tendsto_convolution_cofinite_of_mass (f g : Γ → ℝ≥0∞) (B : ℝ≥0∞)
    (hf : (∑' x, f x) < ⊤) (hB : B ≠ ⊤) (hb : ∀ x, g x ≤ B)
    (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun z => ∑' x, f x * g (x⁻¹ * z)) cofinite (𝓝 0) := by
  refine tendsto_convolution_cofinite_of_small_tail f g
    (ne_top_of_tsum_ne_top hf.ne) hg fun ε hε => ?_
  have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_tsum_compl_atTop_zero hf.ne) (Or.inr hB)
  rw [zero_mul] at ht
  obtain ⟨s, hs⟩ := ((ENNReal.tendsto_nhds_zero.1 ht) ε hε).exists
  refine ⟨s, fun z => ?_⟩
  calc
    _ ≤ ∑' x : {x // x ∉ s}, f x * B :=
      tsum_le_tsum fun x => mul_le_mul' le_rfl (hb ((x : Γ)⁻¹ * z))
    _ = (∑' x : {x // x ∉ s}, f x) * B := ENNReal.tsum_mul_right
    _ ≤ ε := hs

/-- The squared mass bounds the sum of squares of a nonnegative family. -/
theorem tsum_square_le_tsum_sq {ι : Type*} (f : ι → ℝ≥0∞) :
    (∑' x, f x ^ 2) ≤ (∑' x, f x) ^ 2 := by
  calc
    _ ≤ ∑' x, f x * (∑' y, f y) :=
      tsum_le_tsum fun x => by
        rw [pow_two]
        exact mul_le_mul' le_rfl (le_tsum f x)
    _ = _ := by rw [ENNReal.tsum_mul_right, pow_two]

/-- The bubble formed from a nonnegative kernel is bounded by its squared `ℓ²` mass. -/
theorem self_convolution_le_square_mass (t : Γ → ℝ≥0∞) (z : Γ) :
    (∑' x, t x * t (x⁻¹ * z)) ≤ ∑' y, t y ^ 2 := by
  refine (conv_le_sqrt_mul_sqrt t t z).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

private theorem bubble_convolution_comm {G : Type*} [CommGroup G] (f g : G → ℝ≥0∞) :
    ∀ z, (∑' x, f x * g (x⁻¹ * z)) = ∑' x, g x * f (x⁻¹ * z) := by
  intro z
  rw [conv_eq_tsum_mul_inv]
  exact tsum_congr fun x => by rw [mul_comm z, mul_comm (g x)]

private theorem convolution_le_mass_mul_bound (f g : Γ → ℝ≥0∞) {B : ℝ≥0∞}
    (hg : ∀ z, g z ≤ B) (z : Γ) :
    (∑' x, f x * g (x⁻¹ * z)) ≤ (∑' x, f x) * B := by
  calc
    _ ≤ ∑' x, f x * B := tsum_le_tsum fun x => mul_le_mul' le_rfl (hg _)
    _ = _ := ENNReal.tsum_mul_right

/-- The bubble and its displacement error are finite and vanish on the cofinite filter.
The error bound is twice the product of the squared `ℓ²` mass and the displacement mass. -/
theorem bubble_convolution_error_decay {G : Type*} [CommGroup G] (t a : G → ℝ≥0∞)
    (ht : (∑' x, t x ^ 2) < ⊤) (ha : (∑' x, a x) < ⊤) :
    let B := ∑' x, t x ^ 2
    let A := ∑' x, a x
    let H := fun z => ∑' x, t x * t (x⁻¹ * z)
    let D := fun z => ∑' x, t x * a (x⁻¹ * z)
    let E := fun z => A * H z + ∑' x, D x * t (x⁻¹ * z)
    (∀ z, H z ≤ B ∧ H z < ⊤) ∧ Tendsto H cofinite (𝓝 0) ∧
      (∀ z, D z < ⊤ ∧ (∑' x, D x * t (x⁻¹ * z)) < ⊤) ∧
      (∀ z, E z ≤ 2 * B * A ∧ E z < ⊤) ∧ Tendsto E cofinite (𝓝 0) := by
  intro B A H D E
  have hH (z : G) : H z ≤ B := self_convolution_le_square_mass t z
  have hHd : Tendsto H cofinite (𝓝 0) := tendsto_convolution_cofinite_of_squares t t ht ht
  have heq : (fun z => ∑' x, D x * t (x⁻¹ * z)) = fun z => ∑' x, a x * H (x⁻¹ * z) := by
    funext z
    simp_rw [D, bubble_convolution_comm t a]
    exact conv_assoc a t t z
  have hT (z : G) : (∑' x, D x * t (x⁻¹ * z)) ≤ A * B := by
    rw [congrFun heq z]
    exact convolution_le_mass_mul_bound a H hH z
  have hbound (z : G) : t z ≤ B ^ (1 / 2 : ℝ) := by
    have h := ENNReal.rpow_le_rpow (le_tsum (fun x => t x ^ 2) z)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hs : (t z ^ 2) ^ (1 / 2 : ℝ) = t z := by
      simpa [one_div] using (ENNReal.pow_rpow_inv_natCast (n := 2) (by norm_num) (t z))
    rwa [hs] at h
  have hfin (z : G) : D z < ⊤ := by
    dsimp only [D]
    rw [bubble_convolution_comm t a]
    exact (convolution_le_mass_mul_bound a t hbound z).trans_lt
      (ENNReal.mul_lt_top ha (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ht.ne))
  refine ⟨fun z => ⟨hH z, (hH z).trans_lt ht⟩, hHd,
    fun z => ⟨hfin z, (hT z).trans_lt (ENNReal.mul_lt_top ha ht)⟩, fun z => ?_, ?_⟩
  · have hE : E z ≤ 2 * B * A := by
      calc E z ≤ A * B + A * B := add_le_add (mul_le_mul' le_rfl (hH z)) (hT z)
        _ = _ := by ring
    exact ⟨hE, hE.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ht) ha)⟩
  · have hd := tendsto_convolution_cofinite_of_mass a H B ha ht.ne hH hHd
    rw [← heq] at hd
    have h := ENNReal.Tendsto.const_mul hHd (Or.inr ha.ne)
    simpa only [E, mul_zero, add_zero] using h.add hd

private theorem exists_radius_of_eventually_cofinite {α : Type*} (size : α → ℝ)
    {p : α → Prop} (hp : ∀ᶠ x in cofinite, p x) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R ≤ size x → p x := by
  have hfinite := eventually_cofinite.1 hp
  obtain ⟨M, hM⟩ := (hfinite.image size).bddAbove
  refine ⟨max 0 (M + 1), le_max_left _ _, fun x hx => ?_⟩
  by_contra hpx
  have hle : size x ≤ M := hM ⟨x, hpx, rfl⟩
  linarith [le_max_right (0 : ℝ) (M + 1)]

private theorem tendsto_id_comap_size_cofinite {α : Type*} (size : α → ℝ) :
    Tendsto id (comap size atTop) cofinite := by
  refine tendsto_def.2 fun s hs => ?_
  obtain ⟨R, _, hR⟩ := exists_radius_of_eventually_cofinite size (p := (· ∈ s)) hs
  exact mem_comap.2 ⟨Ici R, Ici_mem_atTop R, fun x hx => hR x hx⟩

section Additive

variable {G : Type*} [SeminormedAddCommGroup G]


/-- For nonnegative kernels, including on the integer lattice, an `ℓ²` kernel and an
`ℓ¹` displacement give a finite bubble and a finite error, both decaying in norm.
The displacement can have mass at zero. -/
theorem bubble_error_norm_escape (t J : G → ℝ≥0)
    (ht : (∑' x, (t x : ℝ≥0∞) ^ 2) < ⊤) (hJ : (∑' x, (J x : ℝ≥0∞)) < ⊤) :
    let T := fun x => (t x : ℝ≥0∞)
    let a := fun x => (J x : ℝ≥0∞) ^ 2
    let A := ∑' x, a x
    let B := ∑' x, T x ^ 2
    let H := fun z => ∑' x, T x * T (z - x)
    let D := fun z => ∑' x, T x * a (z - x)
    let E := fun z => A * H z + ∑' x, D x * T (z - x)
    A ≤ (∑' x, (J x : ℝ≥0∞)) ^ 2 ∧ (∑' x, (J x : ℝ≥0∞)) ^ 2 < ⊤ ∧
      (∀ z, H z ≤ B ∧ H z < ⊤) ∧ Tendsto H (comap norm atTop) (𝓝 0) ∧
      (∀ z, D z < ⊤ ∧ (∑' x, D x * T (z - x)) < ⊤) ∧
      (∀ z, E z ≤ 2 * B * A ∧ E z < ⊤) ∧ Tendsto E (comap norm atTop) (𝓝 0) := by
  intro T a A B H D E
  have hA : A ≤ (∑' x, (J x : ℝ≥0∞)) ^ 2 := tsum_square_le_tsum_sq _
  have hJ₂ : (∑' x, (J x : ℝ≥0∞)) ^ 2 < ⊤ := ENNReal.pow_lt_top hJ
  have ha : A < ⊤ := hA.trans_lt hJ₂
  obtain ⟨hH, htH, hfin, hE, htE⟩ :=
    bubble_convolution_error_decay (G := Multiplicative G) T a ht ha
  have hnorm := tendsto_id_comap_size_cofinite (norm : G → ℝ)
  dsimp only [H, D, E]
  simp only [sub_eq_neg_add]
  exact ⟨hA, hJ₂, hH, htH.comp hnorm, hfin, hE, htE.comp hnorm⟩

/-- A single norm cutoff controls the rescaled bubble error for every pair of
nonnegative kernels pointwise dominated by the supplied kernels. -/
theorem exists_radius_bubble_error_le (t J : G → ℝ≥0)
    (ht : (∑' x, (t x : ℝ≥0∞) ^ 2) < ⊤) (hJ : (∑' x, (J x : ℝ≥0∞)) < ⊤)
    (C : ℝ≥0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : G, R ≤ ‖z‖ →
      ∀ t' J' : G → ℝ≥0, t' ≤ t → J' ≤ J →
        let T := fun x => (t' x : ℝ≥0∞)
        let a := fun x => (J' x : ℝ≥0∞) ^ 2
        let D := fun y => ∑' x, T x * a (y - x)
        (C : ℝ≥0∞) * ((∑' x, a x) * (∑' x, T x * T (z - x)) +
          ∑' y, D y * T (z - y)) ≤ 1 / 2 := by
  let T := fun x => (t x : ℝ≥0∞)
  let a := fun x => (J x : ℝ≥0∞) ^ 2
  let D := fun y => ∑' x, T x * a (y - x)
  let E := fun z => (∑' x, a x) * (∑' x, T x * T (z - x)) + ∑' y, D y * T (z - y)
  have hA : (∑' x, a x) < ⊤ :=
    (tsum_square_le_tsum_sq _).trans_lt (ENNReal.pow_lt_top hJ)
  have hE : Tendsto E cofinite (𝓝 0) := by
    simp only [E, D, sub_eq_neg_add]
    exact (bubble_convolution_error_decay (G := Multiplicative G) T a ht hA).2.2.2.2
  have hlim : Tendsto (fun z => (C : ℝ≥0∞) * E z) cofinite (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hE (Or.inr ENNReal.coe_ne_top)
  have hε : 0 < (1 / 2 : ℝ≥0∞) := ENNReal.half_pos one_ne_zero
  obtain ⟨R, hR, hcut⟩ :=
    exists_radius_of_eventually_cofinite norm (ENNReal.tendsto_nhds_zero.1 hlim _ hε)
  refine ⟨R, hR, fun z hz t' J' ht' hJ' => ?_⟩
  refine le_trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' ?_ ?_) ?_)) (hcut z hz)
  · exact tsum_le_tsum fun x => pow_le_pow_left' (ENNReal.coe_le_coe.2 (hJ' x)) 2
  · exact tsum_le_tsum fun x => mul_le_mul'
      (ENNReal.coe_le_coe.2 (ht' x)) (ENNReal.coe_le_coe.2 (ht' (z - x)))
  · exact tsum_le_tsum fun y => mul_le_mul'
      (tsum_le_tsum fun x => mul_le_mul' (ENNReal.coe_le_coe.2 (ht' x))
        (pow_le_pow_left' (ENNReal.coe_le_coe.2 (hJ' (y - x))) 2))
      (ENNReal.coe_le_coe.2 (ht' (z - y)))

end Additive

end PercLib.Analysis
