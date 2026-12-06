/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercLib.Percolation.Bond.CoalescentMomentEquations.Defs

/-!
# Power-sum increments for the finite edge-clock coalescent

The quotient map induced by adding a joining edge identifies precisely the
two endpoint blocks. The power-sum increment follows from the two block
sizes and the unchanged sizes of the other blocks.

## Main results

* `coalescentPowerSum_one` identifies the first power sum with the total size.
* `coalescentPowerSum_sup_reachableSetoid_singleton` gives the increment from one merger.
-/

@[expose] public section

open Finset SimpleGraph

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

end PercLib.Percolation.Bond
