/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Percolation.Bond.CoalescentMomentEquations.Defs
public import PercLib.Percolation.Bond.FiniteEdgeClockCoalescent

/-!
# Moment equations for the finite edge-clock coalescent

The quotient map induced by adding a joining edge identifies precisely the
two endpoint blocks. The power-sum increment follows from the two block
sizes and the unchanged sizes of the other blocks.

## Main results

* `coalescentPowerSum_one` identifies the first power sum with the total size.
* `coalescentPowerSum_sup_reachableSetoid_singleton` gives the increment from one merger.
* `coalescentGenerator_powerSum` and `coalescentGenerator_powerSum_product`
  compute the generator on a single power sum and a labelled product.
* `edgeClock_hasDerivWithinAt_powerSum` and
  `edgeClock_hasDerivWithinAt_powerSum_product` give the expectation equations.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped NNReal

namespace PercLib.Percolation.Bond

variable {V : Type*} [Fintype V]

/-- The sum of all block sizes is the number of vertices. -/
theorem coalescentPowerSum_one (P : Setoid V) :
    coalescentPowerSum P 1 = Fintype.card V := by
  classical
  unfold coalescentPowerSum
  let _ := Fintype.ofFinite (Quotient P)
  simp only [pow_one, coalescentBlockSize, ← Nat.cast_sum]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk P) (s := (univ : Finset V))
    (t := (univ : Finset (Quotient P))) (fun _ _ => mem_univ _)).symm

open Classical in
/-- Adding an edge between distinct blocks replaces their two contributions by
the power of their combined size. -/
theorem coalescentPowerSum_sup_reachableSetoid_singleton (P : Setoid V)
    (A B : Quotient P) (hAB : A ≠ B) (p : ℕ) :
    coalescentPowerSum (P ⊔ (openGraph {s(A.out, B.out)}).reachableSetoid) p =
      coalescentPowerSum P p - coalescentBlockSize P A ^ p - coalescentBlockSize P B ^ p +
        (coalescentBlockSize P A + coalescentBlockSize P B) ^ p := by
  classical
  let Q := P ⊔ (openGraph {s(A.out, B.out)}).reachableSetoid
  let _ := Fintype.ofFinite (Quotient P)
  let _ := Fintype.ofFinite (Quotient Q)
  let f (C : Quotient P) := if C = A then B else C
  have hfAB : f A = f B := by simp [f]
  have hPQ : P ≤ Q := le_sup_left
  have hne : A.out ≠ B.out := by
    intro h
    exact hAB (by simpa only [Quotient.out_eq] using congrArg (Quotient.mk P) h)
  have hedge : Q A.out B.out :=
    (le_sup_right : (openGraph {s(A.out, B.out)}).reachableSetoid ≤ Q)
      (((openGraph_adj_iff _ _ _).mpr ⟨Set.mem_singleton _, hne⟩).reachable)
  have hcross (x y : V) (hx : Quotient.mk P x = A) (hy : Quotient.mk P y = B) :
      Q x y := by
    have hx' : P x A.out := Quotient.exact (hx.trans (Quotient.out_eq A).symm)
    have hy' : P B.out y := Quotient.exact ((Quotient.out_eq B).trans hy.symm)
    exact Q.iseqv.trans (hPQ hx') (Q.iseqv.trans hedge (hPQ hy'))
  have hle : Q ≤ Setoid.ker (fun x => f (Quotient.mk P x)) := by
    apply sup_le
    · intro x y h
      exact congrArg f (Quotient.sound h)
    · intro x y h
      change (openGraph {s(A.out, B.out)}).Reachable x y at h
      change f (Quotient.mk P x) = f (Quotient.mk P y)
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ hadj ih =>
        apply ih.trans
        have he := ((openGraph_adj_iff _ _ _).mp hadj).1
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa only [Quotient.out_eq] using hfAB
        · simpa only [Quotient.out_eq] using hfAB.symm
  have hrel (x y : V) : Q x y ↔ f (Quotient.mk P x) = f (Quotient.mk P y) := by
    refine ⟨fun h => hle h, fun h => ?_⟩
    by_cases hx : Quotient.mk P x = A <;> by_cases hy : Quotient.mk P y = A
    · exact hPQ (Quotient.exact (hx.trans hy.symm))
    · exact hcross x y hx (by simpa [f, hx, hy] using h.symm)
    · exact Q.iseqv.symm (hcross y x hy (by simpa [f, hx, hy] using h))
    · apply hPQ
      exact Quotient.exact (by simpa [f, hx, hy] using h)
  let q : Quotient P → Quotient Q :=
    Quotient.lift (Quotient.mk Q) (fun _ _ h => Quotient.sound (hPQ h))
  have hq_eq (C D : Quotient P) : q C = q D ↔ f C = f D := by
    refine Quotient.inductionOn₂ C D (fun x y => ?_)
    change Quotient.mk Q x = Quotient.mk Q y ↔ _
    exact ⟨fun h => (hrel x y).mp (Quotient.exact h),
      fun h => Quotient.sound ((hrel x y).mpr h)⟩
  have hf_eq_B (C : Quotient P) : f C = B ↔ C = A ∨ C = B := by
    by_cases h : C = A <;> simp [f, h]
  have hqB (x : V) : Quotient.mk Q x = q B ↔
      Quotient.mk P x = A ∨ Quotient.mk P x = B := by
    change q (Quotient.mk P x) = q B ↔ _
    rw [hq_eq, show f B = B by simp [f], hf_eq_B]
  have hsizeB : coalescentBlockSize Q (q B) =
      coalescentBlockSize P A + coalescentBlockSize P B := by
    have hunion : (univ.filter fun x : V => Quotient.mk Q x = q B) =
        (univ.filter fun x => Quotient.mk P x = A) ∪
          (univ.filter fun x => Quotient.mk P x = B) := by
      ext x
      simp [hqB]
    have hd : Disjoint (univ.filter fun x : V => Quotient.mk P x = A)
        (univ.filter fun x => Quotient.mk P x = B) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact hAB ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    simp only [coalescentBlockSize, hunion, card_union_of_disjoint hd, Nat.cast_add]
  have hsize (C : Quotient P) (ha : C ≠ A) (hb : C ≠ B) :
      coalescentBlockSize Q (q C) = coalescentBlockSize P C := by
    have he : (univ.filter fun x : V => Quotient.mk Q x = q C) =
        (univ.filter fun x => Quotient.mk P x = C) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      change q (Quotient.mk P x) = q C ↔ _
      rw [hq_eq, show f C = C by simp [f, ha]]
      by_cases hx : Quotient.mk P x = A
      · simp [f, hx, hb.symm, ha.symm]
      · simp [f, hx]
    simp only [coalescentBlockSize, he]
  let other := ((univ : Finset (Quotient P)).erase A).erase B
  let rest := (univ : Finset (Quotient Q)).erase (q B)
  have hrest : ∑ C ∈ other, coalescentBlockSize P C ^ p =
      ∑ D ∈ rest, coalescentBlockSize Q D ^ p := by
    refine Finset.sum_bij (fun C _ => q C) ?_ ?_ ?_ ?_
    · intro C hC
      have ha := (mem_erase.mp (mem_erase.mp hC).2).1
      have hb := (mem_erase.mp hC).1
      exact mem_erase.mpr ⟨fun h => hb (by simpa [f, ha] using (hq_eq C B).1 h),
        mem_univ _⟩
    · intro C hC D hD hc
      have haC := (mem_erase.mp (mem_erase.mp hC).2).1
      have haD := (mem_erase.mp (mem_erase.mp hD).2).1
      simpa [f, haC, haD] using (hq_eq C D).1 hc
    · intro D hD
      let C := Quotient.mk P D.out
      have he : q C = D := Quotient.out_eq D
      have hb : C ≠ B := fun h => (mem_erase.mp hD).1 (he.symm.trans (congrArg q h))
      have ha : C ≠ A := by
        intro h
        exact (mem_erase.mp hD).1 (he.symm.trans ((congrArg q h).trans ((hq_eq A B).2 hfAB)))
      exact ⟨C, mem_erase.mpr ⟨hb, mem_erase.mpr ⟨ha, mem_univ _⟩⟩, he⟩
    · intro C hC
      rw [hsize C (mem_erase.mp (mem_erase.mp hC).2).1 (mem_erase.mp hC).1]
  have hP₁ := Finset.sum_erase_add (univ : Finset (Quotient P))
    (fun C => coalescentBlockSize P C ^ p) (mem_univ A)
  have hP₂ := Finset.sum_erase_add ((univ : Finset (Quotient P)).erase A)
    (fun C => coalescentBlockSize P C ^ p) (mem_erase.mpr ⟨hAB.symm, mem_univ B⟩)
  have hQ := Finset.sum_erase_add (univ : Finset (Quotient Q))
    (fun D => coalescentBlockSize Q D ^ p) (mem_univ (q B))
  change ∑ D : Quotient Q, coalescentBlockSize Q D ^ p = _
  unfold coalescentPowerSum
  rw [← hQ, hsizeB, ← hrest, ← hP₁, ← hP₂]
  change _ = ((∑ C ∈ other, coalescentBlockSize P C ^ p) + _ + _) - _ - _ + _
  ring

/-- The sum over ordered distinct blocks counts each unordered pair twice. -/
private theorem sum_ordered_distinct_eq_two_mul_sum_sym2 {α : Type*} [Fintype α]
    [DecidableEq α] [DecidablePred (fun e : Sym2 α => ¬ e.IsDiag)]
    (f : Sym2 α → ℝ) :
    ∑ a : α, ∑ b ∈ (univ : Finset α).erase a, f s(a, b) =
      2 * ∑ e ∈ (univ : Finset (Sym2 α)).filter (fun e => ¬ e.IsDiag), f e := by
  classical
  let S := (univ : Finset (α × α)).filter (fun e => e.1 ≠ e.2)
  let T := (univ : Finset (Sym2 α)).filter (fun e => ¬ e.IsDiag)
  let π (e : α × α) := s(e.1, e.2)
  have hπ (e : α × α) (he : e ∈ S) : π e ∈ T := by
    simpa [T, π, Sym2.mk_isDiag_iff] using (mem_filter.mp he).2
  have hfiber (e : Sym2 α) (he : e ∈ T) :
      (S.filter fun x => π x = e).card = 2 := by
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa [T, Sym2.mk_isDiag_iff] using he
      have hset : (S.filter fun x => π x = s(a, b)) = {(a, b), (b, a)} := by
        ext x
        rcases x with ⟨x,y⟩
        simp only [S, π, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert,
          mem_singleton, Prod.mk.injEq]
        constructor
        · exact fun h => h.2
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, card_pair]
      simp [hab]
  calc
    _ = ∑ e ∈ S, f (π e) := by
      simp only [S, π, sum_filter, ← univ_product_univ, sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [← filter_ne', sum_filter]
      simp only [ne_comm]
    _ = ∑ e ∈ T, ∑ x ∈ S.filter (fun x => π x = e), f e :=
      (Finset.sum_fiberwise_of_maps_to' hπ f).symm
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun e he => by
        rw [sum_const, hfiber e he, nsmul_eq_mul]
        norm_num

/-- The diagonal in an ordered pair of power sums contributes the sum with
the two exponents added. -/
private theorem sum_ordered_distinct_powers {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (r s : ℕ) :
    ∑ a : α, ∑ b ∈ (univ : Finset α).erase a, d a ^ r * d b ^ s =
      (∑ a, d a ^ r) * (∑ b, d b ^ s) - ∑ a, d a ^ (r + s) := by
  classical
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, pow_add, eq_sub_iff_add_eq]
  exact Finset.sum_erase_add univ _ (mem_univ a)

/-- The contribution of a merger to a power sum only uses the internal terms
of the binomial expansion. -/
private theorem add_pow_sub_pow_sub_pow_eq_sum (a b : ℝ) {p : ℕ} (hp : 0 < p) :
    (a + b) ^ p - a ^ p - b ^ p =
      ∑ k ∈ Ico 1 p, (p.choose k : ℝ) * (a ^ k * b ^ (p - k)) := by
  rw [add_pow, sum_range_succ, sum_range_eq_add_Ico _ hp]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self]
  simp_rw [mul_comm (a ^ _ * b ^ _) (↑(p.choose _) : ℝ)]
  ring

open Classical in
/-- Sum an expansion in the sizes of two distinct blocks over the unordered mergers. -/
private theorem coalescentGenerator_eq_sum_blockPowerSums (P : Setoid V)
    (F : Setoid V → ℝ) {K : Type*} (T : Finset K) (c : K → ℝ) (r s t : K → ℕ)
    (ht : ∀ k ∈ T, r k + s k = t k)
    (hpair : ∀ (A B : Quotient P), A ≠ B →
      coalescentBlockSize P A * coalescentBlockSize P B *
        (F (P ⊔ (openGraph {s(A.out, B.out)}).reachableSetoid) - F P) =
        ∑ k ∈ T, c k * (coalescentBlockSize P A ^ r k * coalescentBlockSize P B ^ s k)) :
    coalescentGenerator P F =
      (1 / 2 : ℝ) * ∑ k ∈ T, c k *
        (coalescentPowerSum P (r k) * coalescentPowerSum P (s k) -
          coalescentPowerSum P (t k)) := by
  classical
  let _ := Fintype.ofFinite (Quotient P)
  let d := coalescentBlockSize P
  let f (e : Sym2 (Quotient P)) :=
    (Sym2.lift ⟨fun A B => d A * d B, fun A B => mul_comm (d A) (d B)⟩ e) *
      (F (P ⊔ (openGraph {Sym2.map (fun A : Quotient P => A.out) e}).reachableSetoid) - F P)
  change (∑ e ∈ (univ : Finset (Sym2 (Quotient P))).filter (fun e => ¬ e.IsDiag), f e) = _
  have hexpand : (∑ A : Quotient P, ∑ B ∈ univ.erase A, f s(A, B)) =
      ∑ k ∈ T, c k * (coalescentPowerSum P (r k) * coalescentPowerSum P (s k) -
        coalescentPowerSum P (t k)) := by
    calc
      _ = ∑ A : Quotient P, ∑ B ∈ univ.erase A, ∑ k ∈ T,
          c k * (d A ^ r k * d B ^ s k) :=
        sum_congr rfl fun A _ => sum_congr rfl fun B hB => hpair A B (mem_erase.mp hB).1.symm
      _ = ∑ k ∈ T, c k *
          (∑ A : Quotient P, ∑ B ∈ univ.erase A, d A ^ r k * d B ^ s k) := by
        simp_rw [mul_sum]
        conv_lhs => enter [2, A]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      _ = _ := by
        refine sum_congr rfl fun k hk => ?_
        have hmon := sum_ordered_distinct_powers d (r k) (s k)
        rw [ht k hk] at hmon
        exact congrArg (c k * ·) hmon
  have hsym : (∑ A : Quotient P, ∑ B ∈ univ.erase A, f s(A, B)) =
      2 * ∑ e ∈ (univ : Finset (Sym2 (Quotient P))).filter (fun e => ¬ e.IsDiag), f e :=
    sum_ordered_distinct_eq_two_mul_sum_sym2 f
  rw [hexpand] at hsym
  linarith

/-- The finite edge-clock generator on a single power sum. -/
theorem coalescentGenerator_powerSum (P : Setoid V) {p : ℕ} (hp : 0 < p) :
    coalescentGenerator P (fun R => coalescentPowerSum R p) =
      (1 / 2 : ℝ) * ∑ k ∈ Ico 1 p, (p.choose k : ℝ) *
        (coalescentPowerSum P (k + 1) * coalescentPowerSum P (p - k + 1) -
          coalescentPowerSum P (p + 2)) := by
  refine coalescentGenerator_eq_sum_blockPowerSums P _ _ _ _ _ _
    (fun k hk => ?_) (fun A B hAB => ?_)
  · have := (mem_Ico.mp hk).2
    omega
  · let d := coalescentBlockSize P
    change d A * d B *
        (coalescentPowerSum (P ⊔ (openGraph {s(A.out, B.out)}).reachableSetoid) p -
          coalescentPowerSum P p) = _
    rw [coalescentPowerSum_sup_reachableSetoid_singleton P A B hAB]
    have hcancel : coalescentPowerSum P p - d A ^ p - d B ^ p + (d A + d B) ^ p -
        coalescentPowerSum P p = (d A + d B) ^ p - d A ^ p - d B ^ p := by ring
    rw [hcancel, add_pow_sub_pow_sub_pow_eq_sum _ _ hp, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ, pow_succ]
    ring

/-- In order two only the middle term of the binomial expansion contributes. -/
theorem coalescentGenerator_powerSum_two (P : Setoid V) :
    coalescentGenerator P (fun R => coalescentPowerSum R 2) =
      coalescentPowerSum P 2 ^ 2 - coalescentPowerSum P 4 := by
  rw [coalescentGenerator_powerSum P (by decide : 0 < 2),
    show Ico 1 2 = {1} by decide]
  norm_num [pow_two]
  ring

/-- In order three the two internal terms give equal contributions. -/
theorem coalescentGenerator_powerSum_three (P : Setoid V) :
    coalescentGenerator P (fun R => coalescentPowerSum R 3) =
      3 * (coalescentPowerSum P 2 * coalescentPowerSum P 3 - coalescentPowerSum P 5) := by
  rw [coalescentGenerator_powerSum P (by decide : 0 < 3),
    show Ico 1 3 = {1, 2} by decide]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  norm_num
  ring

private theorem sum_sub_binomialIndices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p k : ι → ℕ) (hk : k ∈ Fintype.piFinset (fun i => Ico 1 (p i))) :
    ∑ i, (p i - k i) = (∑ i, p i) - ∑ i, k i :=
  sum_tsub_distrib univ fun i _ => (mem_Ico.mp (Fintype.mem_piFinset.mp hk i)).2.le

/-- Expand the increment of a product at two merging blocks, retaining the
nonempty subsets of changed factors. -/
private theorem mul_prod_add_sub_prod_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, 0 < p i) (S : ι → ℝ) (a b : ℝ) :
    a * b * ((∏ i, ((a + b) ^ p i - a ^ p i - b ^ p i + S i)) - ∏ i, S i) =
      ∑ J ∈ (univ : Finset ι).powerset.erase ∅, (∏ i ∈ univ \ J, S i) *
        ∑ k ∈ Fintype.piFinset (fun i : J => Ico 1 (p i)),
          (∏ i : J, ((p i).choose (k i) : ℝ)) *
            (a ^ ((∑ i : J, k i) + 1) * b ^ ((∑ i : J, p i) - (∑ i : J, k i) + 1)) := by
  let Δ (i : ι) := (a + b) ^ p i - a ^ p i - b ^ p i
  change a * b * ((∏ i, (Δ i + S i)) - ∏ i, S i) = _
  rw [prod_add, ← sum_erase_add _ _ (by simp : ∅ ∈ (univ : Finset ι).powerset)]
  simp only [prod_empty, sdiff_empty, one_mul, add_sub_cancel_right]
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [mul_comm (∏ i ∈ J, Δ i), mul_left_comm, ← prod_coe_sort (s := J) (f := Δ)]
  simp_rw [Δ, add_pow_sub_pow_sub_pow_eq_sum _ _ (hp _)]
  rw [prod_univ_sum, mul_sum]
  refine congrArg ((∏ i ∈ univ \ J, S i) * ·) (sum_congr rfl fun k hk => ?_)
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum, sum_sub_binomialIndices _ _ hk]
  rw [pow_succ, pow_succ]
  ring

open Classical in
/-- The generator on a product of power sums with a finite set of labelled factors. -/
theorem coalescentGenerator_powerSum_product {ι : Type*} [Fintype ι]
    (P : Setoid V) (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i) :
    coalescentGenerator P (fun R => ∏ i, coalescentPowerSum R (p i)) =
      coalescentMixedPowerSumDrift P p := by
  classical
  let F (R : Setoid V) := ∏ i, coalescentPowerSum R (p i)
  let U := (univ : Finset ι).powerset.erase ∅
  let K (J : Finset ι) := Fintype.piFinset (fun i : J => Ico 1 (p i))
  let outside (J : Finset ι) := ∏ i ∈ univ \ J, coalescentPowerSum P (p i)
  let choose (J : Finset ι) (k : J → ℕ) := ∏ i : J, ((p i).choose (k i) : ℝ)
  let r (x : Σ J : Finset ι, J → ℕ) := (∑ i : x.1, x.2 i) + 1
  let q (x : Σ J : Finset ι, J → ℕ) := (∑ i : x.1, p i) - (∑ i : x.1, x.2 i) + 1
  let t (x : Σ J : Finset ι, J → ℕ) := (∑ i : x.1, p i) + 2
  have ht (x : Σ J : Finset ι, J → ℕ) (hx : x ∈ U.sigma K) : r x + q x = t x := by
    have hk := (mem_sigma.mp hx).2
    have hle : (∑ i : x.1, x.2 i) ≤ ∑ i : x.1, p i :=
      sum_le_sum fun i _ => (mem_Ico.mp (Fintype.mem_piFinset.mp hk i)).2.le
    change (∑ i : x.1, x.2 i) + 1 + ((∑ i : x.1, p i) - (∑ i : x.1, x.2 i) + 1)
      = (∑ i : x.1, p i) + 2
    omega
  let d := coalescentBlockSize P
  change coalescentGenerator P F = _
  rw [coalescentGenerator_eq_sum_blockPowerSums P F (U.sigma K)
    (fun x => outside x.1 * choose x.1 x.2) r q t ht]
  · rw [sum_sigma]
    simp only [mul_assoc, ← mul_sum]
    rfl
  · intro A B hAB
    rw [sum_sigma]
    simp only [mul_assoc, ← mul_sum]
    have hmerge :
        F (P ⊔ (openGraph {s(A.out, B.out)}).reachableSetoid) =
          ∏ i, ((d A + d B) ^ p i - d A ^ p i - d B ^ p i + coalescentPowerSum P (p i)) := by
      refine prod_congr rfl fun i _ => ?_
      rw [coalescentPowerSum_sup_reachableSetoid_singleton P A B hAB]
      ring
    rw [hmerge]
    simpa only [mul_assoc] using mul_prod_add_sub_prod_expand p
      (fun i => by have := hp i; omega) (fun i => coalescentPowerSum P (p i)) (d A) (d B)

/-- An empty product of power sums is constant and has zero generator. -/
theorem coalescentGenerator_powerSum_empty_product {ι : Type*} [Fintype ι] [IsEmpty ι]
    (P : Setoid V) (p : ι → ℕ) :
    coalescentGenerator P (fun R => ∏ i, coalescentPowerSum R (p i)) = 0 := by
  simp [coalescentGenerator]

section Derivatives

variable [MeasurableSpace (Setoid V)] [MeasurableSingletonClass (Setoid V)]
  (ν : Measure (Setoid V)) [IsProbabilityMeasure ν]

private theorem edgeClock_hasDerivWithinAt_of_generator_eq
    (F G : Setoid V → ℝ) (h : ∀ P, coalescentGenerator P F = G P) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ x : Setoid V × Config V, F (x.1 ⊔ (openGraph x.2).reachableSetoid)
        ∂ν.prod (law (intensityProfile (fun _ => 1) u.toNNReal)))
      (∫ x : Setoid V × Config V, G (x.1 ⊔ (openGraph x.2).reachableSetoid)
        ∂ν.prod (law (intensityProfile (fun _ => 1) t))) (Set.Ici 0) t := by
  have hd := (edgeClock_expectation_derivative ν F).2 t
  simp only [Real.toNNReal_coe] at hd
  refine hd.congr_deriv ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => h _))

/-- The derivative of the expected power sum, within the nonnegative time half-line. -/
theorem edgeClock_hasDerivWithinAt_powerSum {p : ℕ} (hp : 2 ≤ p) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ x : Setoid V × Config V,
        coalescentPowerSum (x.1 ⊔ (openGraph x.2).reachableSetoid) p
        ∂ν.prod (law (intensityProfile (fun _ => 1) u.toNNReal)))
      (∫ x : Setoid V × Config V,
        let P := x.1 ⊔ (openGraph x.2).reachableSetoid
        (1 / 2 : ℝ) * ∑ k ∈ Ico 1 p, (p.choose k : ℝ) *
          (coalescentPowerSum P (k + 1) * coalescentPowerSum P (p - k + 1) -
            coalescentPowerSum P (p + 2))
        ∂ν.prod (law (intensityProfile (fun _ => 1) t))) (Set.Ici 0) t :=
  edgeClock_hasDerivWithinAt_of_generator_eq ν _ _
    (fun P => coalescentGenerator_powerSum P (by omega)) t

/-- The order-two expectation equation. -/
theorem edgeClock_hasDerivWithinAt_powerSum_two (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ x : Setoid V × Config V,
        coalescentPowerSum (x.1 ⊔ (openGraph x.2).reachableSetoid) 2
        ∂ν.prod (law (intensityProfile (fun _ => 1) u.toNNReal)))
      (∫ x : Setoid V × Config V,
        let P := x.1 ⊔ (openGraph x.2).reachableSetoid
        coalescentPowerSum P 2 ^ 2 - coalescentPowerSum P 4
        ∂ν.prod (law (intensityProfile (fun _ => 1) t))) (Set.Ici 0) t :=
  edgeClock_hasDerivWithinAt_of_generator_eq ν _ _ coalescentGenerator_powerSum_two t

/-- The order-three expectation equation. -/
theorem edgeClock_hasDerivWithinAt_powerSum_three (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ x : Setoid V × Config V,
        coalescentPowerSum (x.1 ⊔ (openGraph x.2).reachableSetoid) 3
        ∂ν.prod (law (intensityProfile (fun _ => 1) u.toNNReal)))
      (∫ x : Setoid V × Config V,
        let P := x.1 ⊔ (openGraph x.2).reachableSetoid
        3 * (coalescentPowerSum P 2 * coalescentPowerSum P 3 - coalescentPowerSum P 5)
        ∂ν.prod (law (intensityProfile (fun _ => 1) t))) (Set.Ici 0) t :=
  edgeClock_hasDerivWithinAt_of_generator_eq ν _ _ coalescentGenerator_powerSum_three t

/-- The expectation equation for a finite labelled product of power sums,
including its right derivative at time zero. -/
theorem edgeClock_hasDerivWithinAt_powerSum_product {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ x : Setoid V × Config V,
        ∏ i, coalescentPowerSum (x.1 ⊔ (openGraph x.2).reachableSetoid) (p i)
        ∂ν.prod (law (intensityProfile (fun _ => 1) u.toNNReal)))
      (∫ x : Setoid V × Config V,
        coalescentMixedPowerSumDrift (x.1 ⊔ (openGraph x.2).reachableSetoid) p
        ∂ν.prod (law (intensityProfile (fun _ => 1) t))) (Set.Ici 0) t :=
  edgeClock_hasDerivWithinAt_of_generator_eq ν _ _
    (fun P => coalescentGenerator_powerSum_product P p hp) t

/-- The expected empty product has derivative zero. -/
theorem edgeClock_hasDerivWithinAt_powerSum_empty_product {ι : Type*}
    [Fintype ι] [IsEmpty ι] (p : ι → ℕ) (t : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ => ∫ x : Setoid V × Config V,
        ∏ i, coalescentPowerSum (x.1 ⊔ (openGraph x.2).reachableSetoid) (p i)
        ∂ν.prod (law (intensityProfile (fun _ => 1) u.toNNReal)))
      0 (Set.Ici 0) t := by
  simpa only [integral_zero] using edgeClock_hasDerivWithinAt_of_generator_eq ν _
    (fun _ => 0) (fun P => coalescentGenerator_powerSum_empty_product P p) t

end Derivatives

end PercLib.Percolation.Bond
