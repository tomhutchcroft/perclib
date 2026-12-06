/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
/-
Connected orderings used in the wiki article “Multipoint trees”, in the argument summing the
regular multigraph bound.
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import PercLib.Percolation.Bond.TreeCounting

/-!
# Connected prefix enumeration of finite graphs

A connected graph can be ordered from a prescribed root or from the ordered endpoints of a
prescribed edge. Each new vertex has a neighbour among the earlier vertices.

## Main results

* `Connected.exists_adj_mem_notMem_of_nonempty` supplies an edge out of a nonempty proper set.
* `connected_induce_range_fin_castLE` turns earlier adjacency into connected induced prefixes.
* `Connected.exists_equiv_fin_of_root` and `Connected.exists_equiv_fin_of_adj` supply the
  two orderings.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A connected graph has an edge crossing any nonempty set with nonempty complement. -/
theorem Connected.exists_adj_mem_notMem_of_nonempty (hG : G.Connected) {S : Set V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hSc
  obtain ⟨w⟩ := hG u v
  exact PercLib.Percolation.Bond.exists_adj_mem_notMem w hu hv

/-- If each positive index has an earlier neighbour, every nonempty prefix is connected
as an induced graph. -/
theorem connected_induce_range_fin_castLE {n k : ℕ} (f : Fin n → V)
    (hprev : ∀ j : Fin n, 0 < j.val → ∃ i < j, G.Adj (f i) (f j))
    (hk : 0 < k) (hkn : k ≤ n) :
    (G.induce (Set.range fun i : Fin k => f (Fin.castLE hkn i))).Connected := by
  let S := Set.range fun i : Fin k => f (Fin.castLE hkn i)
  let v (i : Fin k) : S := ⟨f (Fin.castLE hkn i), ⟨i, rfl⟩⟩
  let root : Fin k := ⟨0, hk⟩
  change (G.induce S).Connected
  let : Nonempty S := ⟨v root⟩
  constructor
  have hreach (m : ℕ) : ∀ j : Fin k, j.val = m → (G.induce S).Reachable (v root) (v j) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj
      by_cases hzero : j.val = 0
      · have hjroot : j = root := Fin.ext hzero
        subst j
        exact Reachable.rfl
      · obtain ⟨i, hij, hadj⟩ := hprev (Fin.castLE hkn j) (Nat.pos_of_ne_zero hzero)
        have hij' : i.val < j.val := hij
        let i' : Fin k := ⟨i.val, hij'.trans j.isLt⟩
        have hcast : Fin.castLE hkn i' = i := Fin.ext rfl
        have hadj' : (G.induce S).Adj (v i') (v j) := by
          change G.Adj (f (Fin.castLE hkn i')) (f (Fin.castLE hkn j))
          rwa [hcast]
        exact (ih i.val (hj ▸ hij') i' rfl).trans hadj'.reachable
  have hroot (x : S) : (G.induce S).Reachable (v root) x := by
    obtain ⟨j, hj⟩ := x.property
    have hvx : v j = x := Subtype.ext hj
    rw [← hvx]
    exact hreach j.val j rfl
  exact fun x y => (hroot x).symm.trans (hroot y)

private theorem exists_fin_embedding_extension [Fintype V] (hG : G.Connected)
    {m k : ℕ} (seed : Fin m ↪ V) (hm : 0 < m)
    (hseed : ∀ j : Fin m, 0 < j.val → ∃ i < j, G.Adj (seed i) (seed j))
    (hmk : m ≤ k) (hk : k ≤ Fintype.card V) :
    ∃ f : Fin k ↪ V, (∀ i : Fin m, f (Fin.castLE hmk i) = seed i) ∧
      ∀ j : Fin k, 0 < j.val → ∃ i < j, G.Adj (f i) (f j) := by
  revert hk
  induction k, hmk using Nat.le_induction with
  | base =>
    intro _
    exact ⟨seed, fun i => congrArg seed (Fin.ext rfl), hseed⟩
  | succ k hmk ih =>
    intro hk
    obtain ⟨f, hf, hprev⟩ := ih (Nat.le_of_succ_le hk)
    have hrange : (Set.range f)ᶜ.Nonempty := by
      by_contra h
      have hsurj : Function.Surjective f := by
        intro x
        by_contra hx
        exact h ⟨x, hx⟩
      have hc := Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, hsurj⟩)
      simp only [Fintype.card_fin] at hc
      omega
    have ha : (Set.range f).Nonempty := ⟨f ⟨0, hm.trans_le hmk⟩, ⟨_, rfl⟩⟩
    obtain ⟨a, ⟨i, rfl⟩, b, hb, hab⟩ := hG.exists_adj_mem_notMem_of_nonempty ha hrange
    refine ⟨Fin.Embedding.snoc f hb, ?_, ?_⟩
    · intro j
      have hcast : Fin.castLE (hmk.trans (Nat.le_succ k)) j = (Fin.castLE hmk j).castSucc :=
        Fin.ext rfl
      rw [hcast, Fin.Embedding.snoc_castSucc, hf]
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · intro _
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by
          rwa [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]⟩
      · intro j hj
        obtain ⟨i, hij, hadj⟩ := hprev j hj
        exact ⟨i.castSucc, hij, by simpa only [Fin.Embedding.snoc_castSucc] using hadj⟩

private theorem exists_equiv_fin_extension [Fintype V] (hG : G.Connected)
    {m : ℕ} (seed : Fin m ↪ V) (hm : 0 < m)
    (hseed : ∀ j : Fin m, 0 < j.val → ∃ i < j, G.Adj (seed i) (seed j))
    (hmV : m ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V) ≃ V, (∀ i : Fin m, e (Fin.castLE hmV i) = seed i) ∧
      ∀ j : Fin (Fintype.card V), 0 < j.val → ∃ i < j, G.Adj (e i) (e j) := by
  obtain ⟨f, hf, hprev⟩ := exists_fin_embedding_extension hG seed hm hseed hmV le_rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simp⟩
  exact ⟨Equiv.ofBijective f hbij, hf, hprev⟩

/-- Order the vertices from a prescribed root with an earlier neighbour at each later index. -/
theorem Connected.exists_equiv_fin_of_root [Fintype V] (hG : G.Connected) (o : V) :
    ∃ (hn : 0 < Fintype.card V) (e : Fin (Fintype.card V) ≃ V),
      e ⟨0, hn⟩ = o ∧
      (∀ j : Fin (Fintype.card V), 0 < j.val → ∃ i < j, G.Adj (e i) (e j)) ∧
      ∀ k (_hk : 0 < k) (hkn : k ≤ Fintype.card V),
        (G.induce (Set.range fun i : Fin k => e (Fin.castLE hkn i))).Connected := by
  let seed : Fin 1 ↪ V := ⟨fun _ => o, fun _ _ _ => Subsingleton.elim _ _⟩
  have hm : 1 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_embedding seed
  obtain ⟨e, he, hprev⟩ := exists_equiv_fin_extension hG seed (by decide)
    (fun j hj => by omega) hm
  exact ⟨hm, e, he 0, hprev, fun k hk hkn =>
    connected_induce_range_fin_castLE e hprev hk hkn⟩

/-- Order the vertices from the endpoints of a prescribed edge, in the specified order. -/
theorem Connected.exists_equiv_fin_of_adj [Fintype V] (hG : G.Connected) {u v : V}
    (huv : G.Adj u v) :
    ∃ (hn : 1 < Fintype.card V) (e : Fin (Fintype.card V) ≃ V),
      e ⟨0, Nat.zero_lt_of_lt hn⟩ = u ∧ e ⟨1, hn⟩ = v ∧
      (∀ j : Fin (Fintype.card V), 0 < j.val → ∃ i < j, G.Adj (e i) (e j)) ∧
      ∀ k (_hk : 0 < k) (hkn : k ≤ Fintype.card V),
        (G.induce (Set.range fun i : Fin k => e (Fin.castLE hkn i))).Connected := by
  let root : Fin 1 ↪ V := ⟨fun _ => u, fun _ _ _ => Subsingleton.elim _ _⟩
  have hv : v ∉ Set.range root := by
    rintro ⟨j, hj⟩
    exact huv.ne hj
  let seed : Fin 2 ↪ V := Fin.Embedding.snoc root hv
  have hzero : seed 0 = u :=
    Fin.Embedding.snoc_castSucc (x := root) (ha := hv) (i := 0)
  have hone : seed 1 = v :=
    Fin.Embedding.snoc_last (x := root) (ha := hv)
  have hm : 2 ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_embedding seed
  have hseed (j : Fin 2) (hj : 0 < j.val) : ∃ i < j, G.Adj (seed i) (seed j) := by
    have heq : j = 1 := Fin.ext (by omega)
    subst j
    exact ⟨0, by decide, by simpa only [hzero, hone] using huv⟩
  obtain ⟨e, he, hprev⟩ := exists_equiv_fin_extension hG seed (by decide) hseed hm
  exact ⟨hm, e, (he 0).trans hzero, (he 1).trans hone, hprev, fun k hk hkn =>
    connected_induce_range_fin_castLE e hprev hk hkn⟩

end SimpleGraph
