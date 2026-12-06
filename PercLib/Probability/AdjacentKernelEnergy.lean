/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Probability.LazyReturnKernel
public import Mathlib.Analysis.Real.Sqrt

/-!
# Energy and spatial bounds for adjacent walk kernels

The ordinary walk uses the average of its time-`n` and time-`n+1` kernels.
All quadratic forms below are finite sums, with degree weights on vertices.
-/

@[expose] public section
noncomputable section

open Finset

namespace PercLib.Probability

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

private theorem kernel_ball_mass_bound [DecidableEq V] (hG : G.Connected) (o : V)
    (F : Finset V) (r : ℕ) (hF : ∀ x, G.dist o x ≤ r → x ∈ F)
    (f g : V → ℝ) (A B c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ x, g x ≤ c * f x) (ha : f o ≤ A)
    (he : (∑ x ∈ F, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2) / 2 ≤ B) :
    ∑ x ∈ (hG.finite_setOf_dist_le o r).toFinset, (G.degree x : ℝ) * g x ≤
      c * (∑ x ∈ (hG.finite_setOf_dist_le o r).toFinset, (G.degree x : ℝ)) *
        (A + Real.sqrt (r * B)) := by
  calc
    _ ≤ ∑ x ∈ (hG.finite_setOf_dist_le o r).toFinset,
        (G.degree x : ℝ) * (c * (A + Real.sqrt (r * B))) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx
      have hs := sq_sub_le_dist_mul_energy hG o x f (fun y hy => hF y (hy.trans hx))
      have hs' : (f o - f x) ^ 2 ≤ (r : ℝ) * B := hs.trans
        (mul_le_mul (by exact_mod_cast hx) he
          (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by norm_num)) (Nat.cast_nonneg _))
      have ht : f x - f o ≤ Real.sqrt (r * B) := by
        apply Real.le_sqrt_of_sq_le
        rwa [show (f x - f o) ^ 2 = (f o - f x) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left
        ((hg x).trans (mul_le_mul_of_nonneg_left (by linarith) hc)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem ordinary_pair_contraction {F₀ F : Finset V}
    (hdeg : ∀ x, 0 < G.degree x) (hsub : F₀ ⊆ F)
    (hF : ∀ x ∈ F₀, ∀ y, G.Adj x y → y ∈ F)
    (g : V → ℝ) (hg : ∀ x ∉ F₀, g x = 0) :
    ∑ x ∈ F, (G.degree x : ℝ) * ((∑ y ∈ G.neighborFinset x, g y) / G.degree x) ^ 2 ≤
      ∑ x ∈ F, (G.degree x : ℝ) * (g x) ^ 2 := by
  calc
    _ ≤ ∑ x ∈ F, ∑ y ∈ G.neighborFinset x, (g y) ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset x) (f := g)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h
      have hd : (0 : ℝ) < G.degree x := by exact_mod_cast hdeg x
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hd)]
      calc
        _ ≤ (G.degree x : ℝ) * (G.degree x * ∑ y ∈ G.neighborFinset x, (g y) ^ 2) :=
          mul_le_mul_of_nonneg_left h hd.le
        _ = _ := by ring
    _ = ∑ x ∈ F, ∑ y ∈ G.neighborFinset x, (g x) ^ 2 :=
      (sum_neighborFinset_comm_of_vanish hsub hF (fun x _ => (g x) ^ 2)
        (fun x _ hx => by simp [hg x hx])).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- A decreasing sequence of forward differences bounds its final difference by the
telescoping sum over any preceding interval. -/
private theorem mul_diff_le_of_convex (a : ℕ → ℝ) (m l : ℕ)
    (hconv : ∀ k, m ≤ k → k < m + l → a (k + 1) - a (k + 2) ≤ a k - a (k + 1)) :
    (l + 1 : ℝ) * (a (m + l) - a (m + l + 1)) ≤ a m - a (m + l + 1) := by
  have hmono (i : ℕ) (hi : i ≤ l) :
      a (m + l) - a (m + l + 1) ≤ a (m + i) - a (m + i + 1) := by
    induction l with
    | zero => have : i = 0 := by omega
              subst i
              rfl
    | succ l ih =>
      by_cases hil : i ≤ l
      · exact (hconv (m + l) (by omega) (by omega)).trans
          (ih (fun k hk hkl => hconv k hk (by omega)) hil)
      · have : i = l + 1 := by omega
        subst i
        rfl
  calc
    _ = ∑ _k ∈ Finset.range (l + 1), (a (m + l) - a (m + l + 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ k ∈ Finset.range (l + 1), (a (m + k) - a (m + (k + 1))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simpa only [Nat.add_assoc] using hmono k (by simpa using hk)
    _ = _ := by
      simpa only [Nat.add_zero, ← Nat.add_assoc] using
        Finset.sum_range_sub' (fun k => a (m + k)) (l + 1)

section Kernels

variable [DecidableEq V] (hG : G.Connected) (o : V)
include hG

/-- Move successive applications of the walk operator across the degree-weighted pairing.
The parameter is `2` for the ordinary operator `2 * Q - I` and `1` for the lazy operator. -/
private theorem walk_column_moments (hdeg : ∀ x, 0 < G.degree x)
    (Q : (V → ℝ) → V → ℝ)
    (hQ : ∀ g x, Q g x = g x / 2 + (∑ y ∈ G.neighborFinset x, g y) / (2 * G.degree x))
    (t : ℝ) (p : ℕ → V → ℝ)
    (hp0 : ∀ x, p 0 x = if x = o then (1 : ℝ) / G.degree o else 0)
    (hpS : ∀ k x, p (k + 1) x = t * Q (p k) x + (1 - t) * p k x) :
    (∀ k x, k < G.dist o x → p k x = 0) ∧
    ∀ R i j, i + j ≤ R →
      ∑ x ∈ (hG.finite_setOf_dist_le o R).toFinset, (G.degree x : ℝ) * p i x * p j x =
        p (i + j) o := by
  have hs : ∀ k x, k < G.dist o x → p k x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hne : x ≠ o := by rintro rfl; simp at hx
      exact (hp0 x).trans (ite_eq_right hne)
    | succ k ih =>
      intro x hx
      rw [hpS, lazy_eq_zero_of_dist Q hG o hQ ih x hx, ih x (by omega)]
      ring
  refine ⟨hs, ?_⟩
  intro R i
  induction i with
  | zero =>
    intro j _
    rw [zero_add, Finset.sum_eq_single o]
    · rw [hp0, ite_eq_left rfl]
      have hd : (G.degree o : ℝ) ≠ 0 := by exact_mod_cast (hdeg o).ne'
      field_simp
    · intro x _ hx
      simp [hp0, hx]
    · intro ho
      exact (ho (by simp)).elim
  | succ i ih =>
    intro j hij
    have hj : j + 1 ≤ R := by omega
    have hcomm := sum_ball_lazy_comm Q hG o hdeg hQ hj (p i) (p j) (hs j)
    have hleft (x : V) :
        (G.degree x : ℝ) * p (i + 1) x * p j x =
          t * ((G.degree x : ℝ) * Q (p i) x * p j x) +
            (1 - t) * ((G.degree x : ℝ) * p i x * p j x) := by rw [hpS]; ring
    have hright (x : V) :
        (G.degree x : ℝ) * p i x * p (j + 1) x =
          t * ((G.degree x : ℝ) * p i x * Q (p j) x) +
            (1 - t) * ((G.degree x : ℝ) * p i x * p j x) := by rw [hpS]; ring
    rw [show i + 1 + j = i + (j + 1) by omega, ← ih (j + 1) (by omega)]
    simp only [hleft, hright, Finset.sum_add_distrib, ← Finset.mul_sum, hcomm]

end Kernels


section Energy

variable [DecidableEq V] (hG : G.Connected) (o : V)
include hG

/-- The ordinary and lazy spatial energy bounds for simple random walk. The columns are
normalized by degree, and the finite ball of radius `2 * n + r + 4` contains the support
of the adjacent-time average and its neighbours, so its half-sum over directed edges is
the energy over unordered edges. The recurrences use the column started from the
degree-normalized point mass at `o`. In probabilistic notation, these are
`p n x = P^n(x,o) / deg(o)` and `q n x = Q^n(x,o) / deg(o)`; reversibility gives
the corresponding transition masses out of `o` after multiplication by `deg(x)`. -/
theorem adjacent_kernel_energy_bounds (hdeg : ∀ x, 0 < G.degree x)
    (p q : ℕ → V → ℝ)
    (hp0 : ∀ x, p 0 x = if x = o then (1 : ℝ) / G.degree o else 0)
    (hq0 : ∀ x, q 0 x = if x = o then (1 : ℝ) / G.degree o else 0)
    (hpS : ∀ k x, p (k + 1) x = (∑ y ∈ G.neighborFinset x, p k y) / G.degree x)
    (hqS : ∀ k x, q (k + 1) x = q k x / 2 +
      (∑ y ∈ G.neighborFinset x, q k y) / (2 * G.degree x))
    (n r : ℕ) :
    let B := fun k => (hG.finite_setOf_dist_le o k).toFinset
    let W : ℝ := ∑ x ∈ B r, (G.degree x : ℝ)
    let A := p (2 * (n / 2)) o
    let A' := q n o
    let f := fun x => (p n x + p (n + 1) x) / 2
    p (2 * ((n + 1) / 2)) o / 2 ≤ f o ∧ f o ≤ A ∧
      (∑ x ∈ B (2 * n + r + 4), ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2) / 2 ≤
        A / (n + 1) ∧
      (∑ x ∈ B r, (G.degree x : ℝ) * p n x) ≤ 2 * W * (A + Real.sqrt (r * A / (n + 1))) ∧
      (∑ x ∈ B r, (G.degree x : ℝ) * q n x) ≤ W * (A' + Real.sqrt (2 * r * A' / (n + 1))) := by
  intro B W A A' f
  let R := 2 * n + r + 4
  let F := B R
  let F₀ := B (R - 1)
  let Q (g : V → ℝ) (x : V) : ℝ :=
    g x / 2 + (∑ y ∈ G.neighborFinset x, g y) / (2 * G.degree x)
  have hQ (g : V → ℝ) (x : V) :
      Q g x = g x / 2 + (∑ y ∈ G.neighborFinset x, g y) / (2 * G.degree x) := rfl
  have hQp (k : ℕ) (x : V) : Q (p k) x = (p k x + p (k + 1) x) / 2 := by
    rw [hQ, hpS, mul_comm (2 : ℝ), div_mul_eq_div_div]
    ring
  have hQq (k : ℕ) (x : V) : Q (q k) x = q (k + 1) x := (hqS k x).symm
  have hps (k : ℕ) (x : V) : p (k + 1) x = 2 * Q (p k) x + (1 - 2) * p k x := by
    rw [hQp]; ring
  have hqs (k : ℕ) (x : V) : q (k + 1) x = 1 * Q (q k) x + (1 - 1) * q k x := by
    simp [hQq]
  obtain ⟨hpsupp, hpMoment⟩ := walk_column_moments hG o hdeg Q hQ 2 p hp0 hps
  obtain ⟨hqsupp, hqMoment⟩ := walk_column_moments hG o hdeg Q hQ 1 q hq0 hqs
  have hsub : F₀ ⊆ F := by
    intro x hx
    simp only [F₀, F, B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
    omega
  have hclosed : ∀ x ∈ F₀, ∀ y, G.Adj x y → y ∈ F := by
    intro x hx y hxy
    simp only [F₀, F, B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
    have := hG.dist_le_dist_add_one_of_adj (o := o) hxy
    dsimp [R] at *
    omega
  have houter : ∀ x, G.dist o x ≤ r → x ∈ F := by
    intro x hx
    simp only [F, B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    dsimp [R]
    omega
  have hs0 (x : V) (hx : x ∉ F₀) : R - 1 < G.dist o x := by
    simpa only [F₀, B, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] using hx
  have hp (i j : ℕ) (hij : i + j ≤ R) :
      ∑ x ∈ F, (G.degree x : ℝ) * p i x * p j x = p (i + j) o := hpMoment R i j hij
  have hq (i j : ℕ) (hij : i + j ≤ R) :
      ∑ x ∈ F, (G.degree x : ℝ) * q i x * q j x = q (i + j) o := hqMoment R i j hij
  have hpnonneg (k : ℕ) (x : V) : 0 ≤ p k x := by
    induction k generalizing x with
    | zero => rw [hp0]; split_ifs <;> positivity
    | succ k ih =>
      rw [hpS]
      exact div_nonneg (Finset.sum_nonneg fun y _ => ih y) (Nat.cast_nonneg _)
  have hqnonneg (k : ℕ) (x : V) : 0 ≤ q k x := by
    induction k generalizing x with
    | zero => rw [hq0]; split_ifs <;> positivity
    | succ k ih =>
      rw [hqS]
      refine add_nonneg (div_nonneg (ih x) (by norm_num)) (div_nonneg ?_ (by positivity))
      exact Finset.sum_nonneg fun y _ => ih y
  -- Contraction controls the even returns; positivity of the energy controls the odd ones.
  have hhalf (k : ℕ) (hk : 2 * k + 2 ≤ R) : p (2 * (k + 1)) o ≤ p (2 * k) o := by
    have h := ordinary_pair_contraction hdeg hsub hclosed (p k) fun x hx =>
      hpsupp k x (by have := hs0 x hx; omega)
    have h1 := hp (k + 1) (k + 1) (by omega)
    have h2 := hp k k (by omega)
    have hs (x : V) (j : ℕ) :
        (G.degree x : ℝ) * (p j x) ^ 2 = G.degree x * p j x * p j x := by ring
    simp only [← hpS, hs, h1, h2, show k + 1 + (k + 1) = 2 * (k + 1) by omega,
      show k + k = 2 * k by omega] at h
    exact h
  have hodd (k : ℕ) (hk : 2 * k + 2 ≤ R) : p (2 * k + 1) o ≤ p (2 * k) o := by
    have h := (lazy_quadratic_identities Q hdeg hQ hsub hclosed (p k)
      (fun x hx => hpsupp k x (by have := hs0 x hx; omega))).2
    have h1 := hp k k (by omega)
    have h2 := hp k (k + 1) (by omega)
    have hform (x : V) :
        (G.degree x : ℝ) * p k x * Q (p k) x =
          (G.degree x * p k x * p k x + G.degree x * p k x * p (k + 1) x) / 2 := by
      rw [hQp]; ring
    rw [show k + k = 2 * k by omega] at h1
    rw [show k + (k + 1) = 2 * k + 1 by omega] at h2
    rw [Finset.sum_congr rfl (fun x _ => hform x), ← Finset.sum_div,
      Finset.sum_add_distrib, h1, h2] at h
    have hnon : 0 ≤ ∑ x ∈ F, ∑ y ∈ G.neighborFinset x, (p k x - p k y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    linarith
  have heven_le (k l : ℕ) (hkl : k ≤ l) (hl : 2 * l ≤ R) : p (2 * l) o ≤ p (2 * k) o := by
    induction l with
    | zero => have : k = 0 := by omega
              subst k
              rfl
    | succ l ih =>
      by_cases hk : k ≤ l
      · exact (hhalf l (by omega)).trans (ih hk (by omega))
      · have : k = l + 1 := by omega
        subst k
        rfl
  have hdiag_lo : p (2 * ((n + 1) / 2)) o / 2 ≤ f o := by
    have ht : 2 * ((n + 1) / 2) = n ∨ 2 * ((n + 1) / 2) = n + 1 := by omega
    rcases ht with ht | ht <;> rw [ht] <;> dsimp [f]
    · linarith [hpnonneg (n + 1) o]
    · linarith [hpnonneg n o]
  have hdiag_hi : f o ≤ A := by
    have ht : ∀ j, n ≤ j → j ≤ n + 1 → p j o ≤ A := by
      intro j hj hj'
      have hje := heven_le (n / 2) (j / 2) (by omega) (by dsimp [R]; omega)
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · simpa [A] using hje
      · have hk : (2 * k + 1) / 2 = k := by omega
        rw [hk] at hje
        exact (hodd k (by dsimp [R]; omega)).trans hje
    dsimp [f]
    linarith [ht n (by omega) (by omega), ht (n + 1) (by omega) (by omega)]
  let J (u v : V → ℝ) := ∑ x ∈ F, (G.degree x : ℝ) * u x * v x
  let E (u : V → ℝ) := (∑ x ∈ F, ∑ y ∈ G.neighborFinset x, (u x - u y) ^ 2) / 2
  have hJp (i j : ℕ) (hij : i + j ≤ R) : J (p i) (p j) = p (i + j) o := hp i j hij
  have hJq (i j : ℕ) (hij : i + j ≤ R) : J (q i) (q j) = q (i + j) o := hq i j hij
  have hJlin (a b c d : ℝ) (u v w z : V → ℝ) :
      J (fun x => a * u x + b * v x) (fun x => c * w x + d * z x) =
        a * c * J u w + a * d * J u z + b * c * J v w + b * d * J v z := by
    have e (x : V) :
        (G.degree x : ℝ) * (a * u x + b * v x) * (c * w x + d * z x) =
          a * c * ((G.degree x : ℝ) * u x * w x) + a * d * (G.degree x * u x * z x) +
          b * c * (G.degree x * v x * w x) + b * d * (G.degree x * v x * z x) := by ring
    simp only [J, e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hJpos (u : V → ℝ) : 0 ≤ J u u :=
    Finset.sum_nonneg fun x _ => by
      rw [mul_assoc, ← sq]
      positivity
  have hQlin (a b : ℝ) (u v : V → ℝ) :
      Q (fun x => a * u x + b * v x) = fun x => a * Q u x + b * Q v x := by
    funext x
    simp only [hQ, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hQpos (u : V → ℝ) (hu : ∀ x ∉ F₀, u x = 0) : 0 ≤ J u (Q u) := by
    have h := (lazy_quadratic_identities Q hdeg hQ hsub hclosed u hu).1
    have hnon : 0 ≤ ∑ x ∈ F, ∑ y ∈ G.neighborFinset x, (u x + u y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    change _ = 4 * J u (Q u) at h
    linarith
  have hE (u : V → ℝ) (hu : ∀ x ∉ F₀, u x = 0) :
      E u = 2 * (J u u - J u (Q u)) := by
    dsimp only [E]
    rw [(lazy_quadratic_identities Q hdeg hQ hsub hclosed u hu).2]
    ring
  have hps' (k : ℕ) (hk : k + 1 ≤ R) (x : V) (hx : x ∉ F₀) : p k x = 0 :=
    hpsupp k x (by have := hs0 x hx; omega)
  have hqs' (k : ℕ) (hk : k + 1 ≤ R) (x : V) (hx : x ∉ F₀) : q k x = 0 :=
    hqsupp k x (by have := hs0 x hx; omega)
  -- Differences of even returns decrease by the squared norm of a two-step difference.
  have pConv (k : ℕ) (hk : 2 * k + 4 ≤ R) :
      p (2 * (k + 1)) o - p (2 * (k + 2)) o ≤ p (2 * k) o - p (2 * (k + 1)) o := by
    let u (x : V) := 1 * p k x + (-1) * p (k + 2) x
    have h := hJpos u
    dsimp only [u] at h
    rw [hJlin, hJp k k (by omega), hJp k (k + 2) (by omega),
      hJp (k + 2) k (by omega), hJp (k + 2) (k + 2) (by omega)] at h
    rw [show k + k = 2 * k by omega, show k + (k + 2) = 2 * (k + 1) by omega,
      show k + 2 + k = 2 * (k + 1) by omega,
      show k + 2 + (k + 2) = 2 * (k + 2) by omega] at h
    linarith
  have hpDelta : p (2 * n) o - p (2 * (n + 1)) o ≤ 2 * (A / (n + 1)) := by
    let m := n / 2
    let l := n - m
    have hml : m + l = n := by dsimp [m, l]; omega
    have h := mul_diff_le_of_convex (fun k => p (2 * k) o) m l
      (fun k _ hk => pConv k (by dsimp [R]; omega))
    rw [hml] at h
    have hcoeff : (n : ℝ) + 1 ≤ 2 * ((l : ℝ) + 1) := by
      have : n + 1 ≤ 2 * (l + 1) := by dsimp [l, m]; omega
      exact_mod_cast this
    have hd : 0 ≤ p (2 * n) o - p (2 * (n + 1)) o :=
      sub_nonneg.mpr (hhalf n (by dsimp [R]; omega))
    have hbound := (mul_le_mul_of_nonneg_right hcoeff hd).trans
      (show (2 * ((l : ℝ) + 1)) * (p (2 * n) o - p (2 * (n + 1)) o) ≤ 2 * A by
        have hp0' := hpnonneg (2 * (n + 1)) o
        change _ ≤ 2 * p (2 * m) o
        linarith)
    rw [show 2 * (A / ((n : ℝ) + 1)) = (2 * A) / ((n : ℝ) + 1) by ring]
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    nlinarith only [hbound]
  have hQp' (k : ℕ) : Q (p k) = fun x => (1 / 2 : ℝ) * p k x + (1 / 2 : ℝ) * p (k + 1) x := by
    funext x
    rw [hQp]
    ring
  have hQq' (k : ℕ) : Q (q k) = q (k + 1) := funext (hQq k)
  have hEord : E f ≤ A / (n + 1) := by
    -- The lazy quadratic form of the adjacent difference compares the energy with Δₙ/2.
    let w (x : V) := (1 : ℝ) * p n x + (-1 : ℝ) * p (n + 1) x
    have hw := hQpos w (fun x hx => by
      simp only [w, hps' n (by dsimp [R]; omega) x hx,
        hps' (n + 1) (by dsimp [R]; omega) x hx, mul_zero, add_zero])
    have e := hE f (fun x hx => by
      simp only [f, hps' n (by dsimp [R]; omega) x hx,
        hps' (n + 1) (by dsimp [R]; omega) x hx, add_zero, zero_div])
    have hf : f = fun x => (1 / 2 : ℝ) * p n x + (1 / 2 : ℝ) * p (n + 1) x := by
      funext x; dsimp [f]; ring
    have hQf : Q f = fun x => (1 / 2 : ℝ) * Q (p n) x + (1 / 2 : ℝ) * Q (p (n + 1)) x := by
      rw [hf, hQlin]
    have hQw : Q w = fun x => (1 : ℝ) * Q (p n) x + (-1 : ℝ) * Q (p (n + 1)) x :=
      hQlin 1 (-1) (p n) (p (n + 1))
    rw [hQw] at hw
    dsimp only [w] at hw
    have e1 : J f f = (1 / 2) * (1 / 2) * J (p n) (p n) +
        (1 / 2) * (1 / 2) * J (p n) (p (n + 1)) +
        (1 / 2) * (1 / 2) * J (p (n + 1)) (p n) +
        (1 / 2) * (1 / 2) * J (p (n + 1)) (p (n + 1)) := by rw [hf, hJlin]
    have e2 : J f (Q f) = (1 / 2) * (1 / 2) * J (p n) (Q (p n)) +
        (1 / 2) * (1 / 2) * J (p n) (Q (p (n + 1))) +
        (1 / 2) * (1 / 2) * J (p (n + 1)) (Q (p n)) +
        (1 / 2) * (1 / 2) * J (p (n + 1)) (Q (p (n + 1))) := by rw [hQf, hf, hJlin]
    rw [e1, e2] at e
    rw [hJlin] at hw
    have hQmoment (i j : ℕ) (hij : i + j + 1 ≤ R) :
        J (p i) (Q (p j)) = (p (i + j) o + p (i + (j + 1)) o) / 2 := by
      have he := hJlin 1 0 (1 / 2) (1 / 2) (p i) (p i) (p j) (p (j + 1))
      simp only [one_mul, zero_mul, add_zero] at he
      rw [← hQp' j] at he
      rw [he, hJp i j (by omega), hJp i (j + 1) (by omega)]
      ring
    rw [hJp n n (by dsimp [R]; omega), hJp n (n + 1) (by dsimp [R]; omega),
      hJp (n + 1) n (by dsimp [R]; omega), hJp (n + 1) (n + 1) (by dsimp [R]; omega)] at e
    have hQij (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
        J (p (n + i)) (Q (p (n + j))) =
          (p (2 * n + i + j) o + p (2 * n + i + j + 1) o) / 2 := by
      rw [hQmoment _ _ (by dsimp [R]; omega)]
      rw [show n + i + (n + j) = 2 * n + i + j by omega,
        show n + i + (n + j + 1) = 2 * n + i + j + 1 by omega]
    have h00 := hQij 0 0 (by decide) (by decide)
    have h01 := hQij 0 1 (by decide) (by decide)
    have h10 := hQij 1 0 (by decide) (by decide)
    have h11 := hQij 1 1 (by decide) (by decide)
    simp only [Nat.add_zero] at h00 h01 h10 h11
    rw [h00, h01, h10, h11] at hw e
    rw [show n + n = 2 * n by omega, show n + (n + 1) = 2 * n + 1 by omega,
      show n + 1 + n = 2 * n + 1 by omega,
      show n + 1 + (n + 1) = 2 * n + 1 + 1 by omega] at e
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at hpDelta
    linarith
  -- Lazy second differences are a squared norm at even times and a lazy form at odd times.
  have qConv (j : ℕ) (hj : j + 2 ≤ R) :
      q (j + 1) o - q (j + 2) o ≤ q j o - q (j + 1) o := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · let w (x : V) := (1 : ℝ) * q k x + (-1 : ℝ) * q (k + 1) x
      have h := hJpos w
      dsimp only [w] at h
      rw [hJlin, hJq k k (by omega), hJq k (k + 1) (by omega),
        hJq (k + 1) k (by omega), hJq (k + 1) (k + 1) (by omega)] at h
      rw [show k + k = 2 * k by omega, show k + (k + 1) = 2 * k + 1 by omega,
        show k + 1 + k = 2 * k + 1 by omega,
        show k + 1 + (k + 1) = 2 * k + 2 by omega] at h
      linarith
    · let w (x : V) := (1 : ℝ) * q k x + (-1 : ℝ) * q (k + 1) x
      have h := hQpos w (fun x hx => by
        simp only [w, hqs' k (by omega) x hx, hqs' (k + 1) (by omega) x hx, mul_zero, add_zero])
      have hw : Q w = fun x => (1 : ℝ) * q (k + 1) x + (-1 : ℝ) * q (k + 2) x := by
        simp only [w, hQlin, hQq']
      rw [hw] at h
      dsimp only [w] at h
      rw [hJlin, hJq k (k + 1) (by omega), hJq k (k + 2) (by omega),
        hJq (k + 1) (k + 1) (by omega), hJq (k + 1) (k + 2) (by omega)] at h
      rw [show k + (k + 1) = 2 * k + 1 by omega,
        show k + (k + 2) = 2 * k + 1 + 1 by omega,
        show k + 1 + (k + 1) = 2 * k + 1 + 1 by omega,
        show k + 1 + (k + 2) = 2 * k + 1 + 2 by omega] at h
      linarith
  have hElazy : E (q n) ≤ 2 * A' / (n + 1) := by
    have h := mul_diff_le_of_convex (fun k => q k o) n n
      (fun k _ hk => qConv k (by dsimp [R]; omega))
    have e := hE (q n) (hqs' n (by dsimp [R]; omega))
    rw [hQq', hJq n n (by dsimp [R]; omega), hJq n (n + 1) (by dsimp [R]; omega)] at e
    rw [show n + (n + 1) = n + n + 1 by omega] at e
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    change _ ≤ 2 * q n o
    nlinarith only [e, h, hqnonneg (n + n + 1) o]
  refine ⟨hdiag_lo, hdiag_hi, hEord, ?_, ?_⟩
  · have h := kernel_ball_mass_bound hG o F r houter f (p n) A (A / (n + 1)) 2
      (by norm_num) (fun x => by dsimp [f]; linarith [hpnonneg (n + 1) x]) hdiag_hi hEord
    simpa only [W, B, ← mul_div_assoc] using h
  · have h := kernel_ball_mass_bound hG o F r houter (q n) (q n) A' (2 * A' / (n + 1)) 1
      (by norm_num) (fun x => by rw [one_mul]) (le_refl _) hElazy
    simpa only [W, B, one_mul, ← mul_div_assoc, mul_left_comm (r : ℝ) 2, ← mul_assoc] using h

end Energy

end PercLib.Probability
