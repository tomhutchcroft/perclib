/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two- and three-point Möbius covariance

A similarity maps any ordered pair of distinct points to another. Conjugating that
construction by centered inversions sends any ordered distinct triple to another,
including the marked point that goes through infinity.

## Main results

* `dist_mobius_sandwich` establishes the distance identity at finite endpoints.
* `tendsto_mobius_sandwich_center_ratio` computes the length factor at the returning mark.
* `mobius_two_three_point_classification` gives both forms and the inequality for their constants.
-/

@[expose] public section
noncomputable section

open EuclideanGeometry Filter
open scoped Topology

namespace PercLib.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem dist_affine_similarity (c : ℝ) (hc : 0 < c) (U : E ≃ₗᵢ[ℝ] E) (v x y : E) :
    dist (c • U x + v) (c • U y + v) = c * dist x y := by
  rw [dist_add_right, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, U.norm_map, Real.norm_eq_abs,
    abs_of_pos hc, ← dist_eq_norm]

/-- Similarities, including reflections, send any ordered distinct pair to another. -/
theorem exists_similarity_apply_pair [FiniteDimensional ℝ E] {x y x' y' : E}
    (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ∃ (c : ℝ) (U : E ≃ₗᵢ[ℝ] E) (v : E),
      0 < c ∧ c • U x + v = x' ∧ c • U y + v = y' := by
  let p := y - x
  let q := y' - x'
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy'.symm)
  let c := ‖q‖ / ‖p‖
  have hc : 0 < c := div_pos hq hp
  have he : ‖c • p‖ = ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact div_mul_cancel₀ _ hp.ne'
  let U := (Submodule.orthogonal (ℝ ∙ (c • p - q))).reflection
  have hU : U (c • p) = q := Submodule.reflection_sub he
  let v := x' - c • U x
  refine ⟨c, U, v, hc, ?_, ?_⟩
  · dsimp [v]; abel
  · rw [map_smul, show U p = U y - U x from map_sub U y x, smul_sub] at hU
    dsimp only [v]
    calc
      _ = (c • U y - c • U x) + x' := by abel
      _ = y' := by rw [hU]; dsimp [q]; abel

private theorem dist_centered_inversion {a x y : E} (hx : x ≠ a) (hy : y ≠ a) :
    dist (inversion a 1 x - a) (inversion a 1 y - a) =
      dist x y / (dist x a * dist y a) := by
  rw [dist_sub_right, dist_inversion_inversion hx hy]
  ring

private theorem dist_centered_inversion_zero (a x : E) :
    dist (inversion a 1 x - a) 0 = (dist x a)⁻¹ := by
  rw [← sub_self a, dist_sub_right, dist_inversion_center]
  simp [one_div]

open Classical in
/-- Finite-endpoint distance identity for a centered inversion, similarity, and inverse
centered inversion. The center `a` is sent through infinity and returns at `b`. At a regular
mark the local length factor is the square of `k`, and at `a` it is `c⁻¹`. -/
theorem dist_mobius_sandwich (a b v : E) (c : ℝ) (hc : 0 < c) (U : E ≃ₗᵢ[ℝ] E) :
    let S := fun x => c • U (inversion a 1 x - a) + v
    let F := fun x => if x = a then b else inversion (0 : E) 1 (S x) + b
    let k := fun x => if x = a then (Real.sqrt c)⁻¹ else
      Real.sqrt c / (dist x a * dist (S x) 0)
    ∀ x y, (x = a ∨ S x ≠ 0) → (y = a ∨ S y ≠ 0) →
      0 < k x ∧ 0 < k y ∧ dist (F x) (F y) = k x * k y * dist x y := by
  intro S F k x y hx hy
  have hsq := Real.sq_sqrt hc.le
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hpos (z : E) (hz : z = a ∨ S z ≠ 0) : 0 < k z := by
    by_cases ha : z = a
    · simp [k, ha, inv_pos.mpr hs]
    · simpa only [k, ite_eq_right ha] using
        div_pos hs (mul_pos (dist_pos.2 ha) (dist_pos.2 (hz.resolve_left ha)))
  refine ⟨hpos x hx, hpos y hy, ?_⟩
  have hcenter (z : E) (hz : z ≠ a) (hSz : S z ≠ 0) :
      dist (F a) (F z) = k a * k z * dist a z := by
    simp only [F, k, ite_eq_left rfl, ite_eq_right hz]
    have hd := dist_add_right (0 : E) (inversion (0 : E) 1 (S z)) b
    rw [zero_add, dist_center_inversion, one_pow] at hd
    rw [hd, dist_comm a z, dist_comm (0 : E) (S z)]
    field_simp [(dist_pos.2 hz).ne', (dist_pos.2 hSz).ne', hs.ne']
  by_cases hxa : x = a
  · rw [hxa]
    by_cases hya : y = a
    · simp [hya]
    · exact hcenter y hya (hy.resolve_left hya)
  · by_cases hya : y = a
    · rw [hya, dist_comm (F x), dist_comm x, mul_comm (k x)]
      exact hcenter x hxa (hx.resolve_left hxa)
    · have hSx := hx.resolve_left hxa
      have hSy := hy.resolve_left hya
      have hsim : dist (S x) (S y) =
          c * (dist x y / (dist x a * dist y a)) := by
        dsimp only [S]
        rw [dist_affine_similarity c hc, dist_centered_inversion hxa hya]
      simp only [F, k, ite_eq_right hxa, ite_eq_right hya, dist_add_right,
        dist_inversion_inversion hSx hSy, one_pow, hsim]
      field_simp [(dist_pos.2 hxa).ne', (dist_pos.2 hya).ne',
        (dist_pos.2 hSx).ne', (dist_pos.2 hSy).ne']
      rw [hsq]
      ring


open Classical in
/-- At the returning mark, the metric length ratio of the sandwich tends to the inverse
similarity scale. This verifies the length factor without any regularity of the covariant
functions. -/
theorem tendsto_mobius_sandwich_center_ratio (a b v : E) (c : ℝ) (hc : 0 < c)
    (U : E ≃ₗᵢ[ℝ] E) :
    let S := fun x => c • U (inversion a 1 x - a) + v
    let F := fun x => if x = a then b else inversion (0 : E) 1 (S x) + b
    Tendsto (fun x => dist (F x) b / dist x a) (𝓝[≠] a) (𝓝 c⁻¹) := by
  intro S F
  let g (x : E) := dist x a * dist (S x) 0
  have hnear (x : E) (hx : x ≠ a) : dist (g x) c ≤ dist x a * ‖v‖ := by
    let u := dist x a • (c • U (inversion a 1 x - a))
    let w := dist x a • v
    have hnorm : ‖u‖ = c := by
      dsimp only [u]
      rw [norm_smul, norm_smul, U.norm_map, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg dist_nonneg, abs_of_pos hc]
      have e := dist_centered_inversion_zero a x
      rw [dist_zero_right] at e
      rw [e]
      field_simp [(dist_pos.2 hx).ne']
    have hnorm₂ : ‖u + w‖ = g x := by
      dsimp only [u, w, g, S]
      rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_dist, dist_zero_right]
    rw [← hnorm, ← hnorm₂, Real.dist_eq]
    calc
      _ ≤ ‖(u + w) - u‖ := abs_norm_sub_norm_le _ _
      _ = _ := by
        rw [add_sub_cancel_left]
        simp [w, norm_smul, Real.norm_eq_abs, abs_dist]
  have hg : Tendsto g (𝓝[≠] a) (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun x => dist x a * ‖v‖) (𝓝[≠] a) (𝓝 (0 : ℝ)) := by
      have hC : Continuous (fun x : E => dist x a * ‖v‖) :=
        (continuous_id.dist continuous_const).mul continuous_const
      have ht' := (hC.continuousAt (x := a)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({a} : Set E)ᶜ))
      simpa only [dist_self, zero_mul] using ht'
    filter_upwards [ht.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with x hlt hx
    exact (hnear x (by simpa using hx)).trans_lt hlt
  refine (hg.inv₀ hc.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ a := by simpa using hx
  simp only [F, ite_eq_right hx', g]
  have e := dist_add_right (inversion (0 : E) 1 (S x)) 0 b
  rw [zero_add, dist_inversion_center, one_pow] at e
  rw [e]
  simp [div_eq_mul_inv, mul_comm]

private theorem normalized_weight_eq {c d σ T : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    (c ^ (-σ) * T) * (c * d) ^ σ = T * d ^ σ := by
  have hcancel : c ^ (-σ) * c ^ σ = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hc.le hd]
  calc
    _ = (c ^ (-σ) * c ^ σ) * (T * d ^ σ) := by ring
    _ = _ := by rw [hcancel, one_mul]

private theorem recover_from_normalized {d σ T C : ℝ} (hd : 0 < d)
    (h : T * d ^ σ = C) : T = C * d ^ (-σ) := by
  have hc : d ^ σ * d ^ (-σ) = 1 := by
    rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
  rw [← h, mul_assoc, hc, mul_one]

open Classical in
/-- Finite-endpoint Möbius covariance determines the two- and three-point functions.
Only similarities on pairs and the explicit inversion sandwiches on triples are required.
The functions are evaluated exclusively at their finite distinct marks. -/
theorem mobius_two_three_point_classification [FiniteDimensional ℝ E] [Nontrivial E]
    (σ : ℝ) (T₂ : E → E → ℝ) (T₃ : E → E → E → ℝ)
    (h₂ : ∀ x y, x ≠ y → 0 ≤ T₂ x y)
    (h₃ : ∀ x y z, x ≠ y → y ≠ z → z ≠ x → 0 ≤ T₃ x y z)
    (hpair : ∀ (c : ℝ) (U : E ≃ₗᵢ[ℝ] E) (v x y : E), 0 < c → x ≠ y →
      T₂ (c • U x + v) (c • U y + v) = c ^ (-2 * σ) * T₂ x y)
    (htriple : ∀ (a b v : E) (c : ℝ) (U : E ≃ₗᵢ[ℝ] E), 0 < c →
      let S := fun x => c • U (inversion a 1 x - a) + v
      let F := fun x => if x = a then b else inversion (0 : E) 1 (S x) + b
      let k := fun x => if x = a then (Real.sqrt c)⁻¹ else
        Real.sqrt c / (dist x a * dist (S x) 0)
      ∀ x y z, x ≠ y → y ≠ z → z ≠ x →
        (x = a ∨ S x ≠ 0) → (y = a ∨ S y ≠ 0) → (z = a ∨ S z ≠ 0) →
        T₃ (F x) (F y) (F z) = (k x ^ 2) ^ (-σ) * (k y ^ 2) ^ (-σ) *
          (k z ^ 2) ^ (-σ) * T₃ x y z) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      (∀ x y, x ≠ y → T₂ x y = C₂ * (dist x y) ^ (-2 * σ)) ∧
      (∀ x y z, x ≠ y → y ≠ z → z ≠ x →
        T₃ x y z = C₃ * (dist x y * dist y z * dist z x) ^ (-σ)) ∧
      ((∀ x y z, x ≠ y → y ≠ z → z ≠ x →
        T₃ x y z ^ 2 ≤ 8 * T₂ x y * T₂ y z * T₂ z x) → C₃ ^ 2 ≤ 8 * C₂ ^ 3) := by
  let R₂ x y := T₂ x y * (dist x y) ^ (2 * σ)
  let D (x y z : E) := dist x y * dist y z * dist z x
  let R₃ x y z := T₃ x y z * (D x y z) ^ σ
  have hR₂ (x y x' y' : E) (h : x ≠ y) (h' : x' ≠ y') : R₂ x' y' = R₂ x y := by
    obtain ⟨c, U, v, hc, hx, hy⟩ := exists_similarity_apply_pair h h'
    have hcov := hpair c U v x y hc h
    have hd := dist_affine_similarity c hc U v x y
    rw [hx, hy] at hcov hd
    change T₂ x' y' * (dist x' y') ^ (2 * σ) = _
    rw [hcov, hd, show -2 * σ = -(2 * σ) by ring]
    exact normalized_weight_eq hc dist_nonneg
  have hR₃ (x y z x' y' z' : E) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
      (hxy' : x' ≠ y') (hyz' : y' ≠ z') (hzx' : z' ≠ x') :
      R₃ x' y' z' = R₃ x y z := by
    let A (a u : E) := inversion a 1 u - a
    have hA (a : E) : Function.Injective (A a) := by
      intro u w h
      apply inversion_injective a one_ne_zero
      exact sub_left_injective h
    obtain ⟨c, U, v, hc, hx, hy⟩ :=
      exists_similarity_apply_pair ((hA z).ne hxy) ((hA z').ne hxy')
    -- The similarity maps the first two inverted points. The pole returns at the new center.
    let S : E → E := fun u => c • U (A z u) + v
    let F : E → E := fun u => if u = z then z' else inversion (0 : E) 1 (S u) + z'
    let k : E → ℝ := fun u => if u = z then (Real.sqrt c)⁻¹ else
      Real.sqrt c / (dist u z * dist (S u) 0)
    have hsx : S x = A z' x' := hx
    have hsy : S y = A z' y' := hy
    have hA0 (a u : E) (hu : u ≠ a) : A a u ≠ 0 := by
      exact sub_ne_zero.mpr (fun he => hu ((inversion_eq_center one_ne_zero).1 he))
    have hx0 : S x ≠ 0 := hsx ▸ hA0 z' x' hzx'.symm
    have hy0 : S y ≠ 0 := hsy ▸ hA0 z' y' hyz'
    have hback (u : E) : inversion (0 : E) 1 (A z' u) + z' = u := by
      have e : inversion (0 : E) 1 (A z' u) + z' =
          inversion z' 1 (inversion z' 1 u) := by
        simp [A, inversion_def, dist_eq_norm]
      rw [e, inversion_inversion _ one_ne_zero]
    have hFx : F x = x' := by simp only [F, ite_eq_right hzx.symm, hsx, hback]
    have hFy : F y = y' := by simp only [F, ite_eq_right hyz, hsy, hback]
    have hFz : F z = z' := by simp [F]
    have hcov := htriple z z' v c U hc x y z hxy hyz hzx
      (Or.inr hx0) (Or.inr hy0) (Or.inl rfl)
    change T₃ (F x) (F y) (F z) =
      (k x ^ 2) ^ (-σ) * (k y ^ 2) ^ (-σ) * (k z ^ 2) ^ (-σ) * T₃ x y z at hcov
    have hdist (u w : E) (hu : u = z ∨ S u ≠ 0) (hw : w = z ∨ S w ≠ 0) :
        0 < k u ∧ 0 < k w ∧ dist (F u) (F w) = k u * k w * dist u w :=
      dist_mobius_sandwich z z' v c hc U u w hu hw
    obtain ⟨hkx, hky, hdxy⟩ := hdist x y (Or.inr hx0) (Or.inr hy0)
    obtain ⟨_, hkz, hdyz⟩ := hdist y z (Or.inr hy0) (Or.inl rfl)
    obtain ⟨_, _, hdzx⟩ := hdist z x (Or.inl rfl) (Or.inr hx0)
    rw [hFx, hFy, hFz] at hcov
    rw [hFx, hFy] at hdxy
    rw [hFy, hFz] at hdyz
    rw [hFz, hFx] at hdzx
    let K := k x ^ 2 * k y ^ 2 * k z ^ 2
    have hK : 0 < K := by dsimp [K]; positivity
    have hD : D x' y' z' = K * D x y z := by
      dsimp only [D, K]
      rw [hdxy, hdyz, hdzx]
      ring
    have hcov' : T₃ x' y' z' = K ^ (-σ) * T₃ x y z := by
      simpa only [K, Real.mul_rpow (by positivity : 0 ≤ k x ^ 2 * k y ^ 2)
        (sq_nonneg (k z)), Real.mul_rpow (sq_nonneg (k x)) (sq_nonneg (k y))] using hcov
    change T₃ x' y' z' * (D x' y' z') ^ σ = _
    rw [hcov', hD]
    exact normalized_weight_eq hK (by dsimp [D]; positivity)
  obtain ⟨p, hp⟩ := exists_ne (0 : E)
  let q := (2 : ℝ) • p
  have hqp : p ≠ q := by
    intro h
    have hzero : p + p = p + 0 := by
      simpa only [q, two_smul, add_zero] using h.symm
    exact hp (add_left_cancel hzero)
  have hq0 : q ≠ 0 := smul_ne_zero (by norm_num) hp
  let C₂ := R₂ 0 p
  let C₃ := R₃ 0 p q
  have hn₂ : 0 ≤ C₂ := mul_nonneg (h₂ 0 p hp.symm) (Real.rpow_nonneg dist_nonneg _)
  have hn₃ : 0 ≤ C₃ := mul_nonneg (h₃ 0 p q hp.symm hqp hq0)
    (Real.rpow_nonneg (by dsimp [D]; positivity) _)
  have hform₂ (x y : E) (h : x ≠ y) : T₂ x y = C₂ * (dist x y) ^ (-2 * σ) := by
    rw [show -2 * σ = -(2 * σ) by ring]
    exact recover_from_normalized (dist_pos.2 h) (hR₂ 0 p x y hp.symm h)
  have hform₃ (x y z : E) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
      T₃ x y z = C₃ * (D x y z) ^ (-σ) :=
    recover_from_normalized (mul_pos (mul_pos (dist_pos.2 hxy) (dist_pos.2 hyz)) (dist_pos.2 hzx))
      (hR₃ 0 p q x y z hp.symm hqp hq0 hxy hyz hzx)
  refine ⟨C₂, C₃, hn₂, hn₃, hform₂, hform₃, ?_⟩
  intro hineq
  have h := hineq 0 p q hp.symm hqp hq0
  rw [hform₃ 0 p q hp.symm hqp hq0, hform₂ 0 p hp.symm, hform₂ p q hqp,
    hform₂ q 0 hq0] at h
  have hDpos : 0 < D 0 p q :=
    mul_pos (mul_pos (dist_pos.2 hp.symm) (dist_pos.2 hqp)) (dist_pos.2 hq0)
  have hleft : ((D 0 p q) ^ (-σ)) ^ (2 : ℕ) = (D 0 p q) ^ (-2 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
    norm_num
    congr 1
    ring
  have hright : (D 0 p q) ^ (-2 * σ) =
      (dist 0 p) ^ (-2 * σ) * (dist p q) ^ (-2 * σ) * (dist q 0) ^ (-2 * σ) := by
    dsimp only [D]
    rw [Real.mul_rpow (by positivity) dist_nonneg, Real.mul_rpow dist_nonneg dist_nonneg]
  rw [mul_pow, hleft] at h
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hDpos (-2 * σ))).mp
  calc
    C₃ ^ 2 * (D 0 p q) ^ (-2 * σ) ≤ 8 * (C₂ * dist 0 p ^ (-2 * σ)) * (C₂ * dist p q ^ (-2 * σ)) *
        (C₂ * dist q 0 ^ (-2 * σ)) := h
    _ = _ := by rw [hright]; ring

end PercLib.Analysis
