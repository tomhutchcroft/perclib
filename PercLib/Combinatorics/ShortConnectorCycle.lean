/-
Copyright (c) 2026 The PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Nat.Dist

/-!
# Long cycles from short path connectors

## Main results

* `Walk.exists_isCycle_of_short_connector` turns a short simple connector between distant
  vertices of a simple path into a cycle with a quantitative length bound.
-/

@[expose] public section

namespace PercLib.Combinatorics

private def consecutivePairs {α : Type*} : List α → List (α × α)
  | x :: y :: xs => (x, y) :: consecutivePairs (y :: xs)
  | _ => []

private theorem consecutivePairs_length {α : Type*} (l : List α) :
    (consecutivePairs l).length = l.length - 1 := by
  induction l with
  | nil => simp [consecutivePairs]
  | cons x xs ih =>
    cases xs with
    | nil => simp [consecutivePairs]
    | cons y ys =>
      simp [consecutivePairs, ih]

private theorem dist_first_last_le_consecutive_sum {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (a b : α), l.head? = some a → l.getLast? = some b →
      Nat.dist (f a) (f b) ≤
        ((consecutivePairs l).map fun p => Nat.dist (f p.1) (f p.2)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [consecutivePairs]
    | cons y ys =>
      cases ys with
      | nil =>
        intro a b ha hb
        simp_all [consecutivePairs]
      | cons z zs =>
        intro a b ha hb
        simp only [List.head?_cons] at ha
        simp only [List.getLast?_cons_cons] at hb
        have hxa : x = a := Option.some.inj ha
        subst a
        simp only [consecutivePairs, List.map_cons, List.sum_cons]
        calc
          Nat.dist (f x) (f b) ≤ Nat.dist (f x) (f y) + Nat.dist (f y) (f b) :=
            Nat.dist.triangle_inequality (f x) (f y) (f b)
          _ ≤ Nat.dist (f x) (f y) +
              ((consecutivePairs (y :: z :: zs)).map
                fun p => Nat.dist (f p.1) (f p.2)).sum := by
            gcongr
            exact ih y b (by simp) (by simpa using hb)

private theorem list_sum_le_length_mul_of_le {l : List ℕ} {C : ℕ}
    (hC : ∀ x ∈ l, x ≤ C) : l.sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ C := hC x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ C := fun y hy => hC y (by simp [hy])
    calc
      x + xs.sum ≤ C + xs.length * C := Nat.add_le_add hx (ih hxs)
      _ = (xs.length + 1) * C := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem exists_consecutive_gap {α : Type*} {l : List α} {f : α → ℕ}
    {a b : α} {ell : ℕ}
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hlen : l.length ≤ ell + 1) (hgap : ell < Nat.dist (f a) (f b)) :
    ∃ x y, (x, y) ∈ consecutivePairs l ∧
      Nat.dist (f a) (f b) ≤ ell * Nat.dist (f x) (f y) := by
  classical
  let pairs := consecutivePairs l
  let gaps := pairs.map fun p => Nat.dist (f p.1) (f p.2)
  have hsum : Nat.dist (f a) (f b) ≤ gaps.sum := by
    exact dist_first_last_le_consecutive_sum f l a b ha hb
  have hne : gaps.toFinset.Nonempty := by
    by_contra h
    have hempty : gaps.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hgaps : gaps = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro g hg
      have : g ∈ gaps.toFinset := by simpa using hg
      rw [hempty] at this
      simp at this)
    have hz : Nat.dist (f a) (f b) = 0 := by simpa [hgaps, gaps, pairs] using hsum
    have hab := Nat.eq_of_dist_eq_zero hz
    omega
  let g := gaps.toFinset.max' hne
  have hgmem : g ∈ gaps := by
    have : g ∈ gaps.toFinset := Finset.max'_mem _ _
    simpa using this
  have hgmax : ∀ z ∈ gaps, z ≤ g := by
    intro z hz
    exact Finset.le_max' _ z (by simpa using hz)
  have hsum_le : gaps.sum ≤ gaps.length * g :=
    list_sum_le_length_mul_of_le hgmax
  have hlenGaps : gaps.length = l.length - 1 := by
    simp [gaps, pairs, consecutivePairs_length]
  have hlen' : gaps.length ≤ ell := by omega
  have hmul : gaps.length * g ≤ ell * g := Nat.mul_le_mul_right g hlen'
  have hbound : Nat.dist (f a) (f b) ≤ ell * g := hsum.trans (hsum_le.trans hmul)
  obtain ⟨⟨x, y⟩, hp, hxy⟩ := List.mem_map.mp (show g ∈ pairs.map
      (fun p => Nat.dist (f p.1) (f p.2)) by
    simpa [gaps, pairs] using hgmem)
  refine ⟨x, y, hp, ?_⟩
  simpa [hxy] using hbound

end PercLib.Combinatorics

namespace SimpleGraph

namespace Walk

private theorem consecutive_pair_endpoints_mem {α : Type*} {l : List α} {x y : α}
    (h : (x, y) ∈ PercLib.Combinatorics.consecutivePairs l) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [PercLib.Combinatorics.consecutivePairs] at h
  | cons z zs ih =>
    cases zs with
    | nil => simp [PercLib.Combinatorics.consecutivePairs] at h
    | cons z' zs' =>
      simp only [PercLib.Combinatorics.consecutivePairs, List.mem_cons] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp
      · obtain ⟨hx, hy⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private theorem rel_of_consecutive_pair {α : Type*} {l : List α} {x y : α}
    {R : α → α → Prop} (hs : l.Pairwise R)
    (h : (x, y) ∈ PercLib.Combinatorics.consecutivePairs l) : R x y := by
  revert hs h
  induction l generalizing x y with
  | nil => intro hs h; simp [PercLib.Combinatorics.consecutivePairs] at h
  | cons z zs ih =>
    cases zs with
    | nil => intro hs h; simp [PercLib.Combinatorics.consecutivePairs] at h
    | cons z' zs' =>
      intro hs h
      simp only [PercLib.Combinatorics.consecutivePairs, List.mem_cons] at h
      rcases h with h | h
      · have hxy := Prod.mk.inj h
        rw [hxy.1, hxy.2]
        exact (List.pairwise_cons.mp hs).1 z' (by simp)
      · exact ih (List.pairwise_cons.mp hs).2 h

private theorem not_strictly_between_of_consecutive_pair {l : List ℕ} {i j k : ℕ}
    (hs : l.Pairwise (· < ·)) (hij : (i, j) ∈ PercLib.Combinatorics.consecutivePairs l)
    (hk : k ∈ l) (hik : i < k) (hkj : k < j) : False := by
  revert hs hij hk hik hkj
  induction l generalizing i j k with
  | nil => intro hs hij hk hik hkj; simp [PercLib.Combinatorics.consecutivePairs] at hij
  | cons x xs ih =>
    cases xs with
    | nil => intro hs hij hk hik hkj; simp [PercLib.Combinatorics.consecutivePairs] at hij
    | cons y ys =>
      intro hs hij hk hik hkj
      simp only [PercLib.Combinatorics.consecutivePairs, List.mem_cons] at hij
      rcases hij with hij | hij
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
        rcases List.mem_cons.mp hk with hkx | hkTail
        · subst k
          omega
        · rcases List.mem_cons.mp hkTail with hky | hkys
          · subst k
            omega
          · have hyk := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 k hkys
            omega
      · rcases List.mem_cons.mp hk with hkx | hkTail
        · subst k
          obtain ⟨iMem, _⟩ := consecutive_pair_endpoints_mem hij
          have hxi := (List.pairwise_cons.mp hs).1 i iMem
          omega
        · exact ih (List.pairwise_cons.mp hs).2 hij hkTail hik hkj

private theorem exists_large_intersection_gap {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {P : G.Walk u v} (hP : P.IsPath)
    {m a b ell : ℕ} (hm : P.length = m) (ha : a ≤ m) (hb : b ≤ m)
    {Q : G.Walk (P.getVert a) (P.getVert b)} (hQ : Q.IsPath)
    (hQlen : Q.length ≤ ell) (_hell : 1 ≤ ell) (hgap : ell < Nat.dist a b) :
    ∃ i j, i < j ∧ j ≤ Q.length ∧
      Q.getVert i ∈ P.support ∧ Q.getVert j ∈ P.support ∧
      (∀ k, i < k → k < j → Q.getVert k ∉ P.support) ∧
      Nat.dist a b ≤ ell * Nat.dist (P.support.idxOf (Q.getVert i))
        (P.support.idxOf (Q.getVert j)) := by
  classical
  have haP : a ≤ P.length := by omega
  have hbP : b ≤ P.length := by omega
  have hEndNe : P.getVert a ≠ P.getVert b := by
    intro h
    have hab : a = b := hP.getVert_injOn haP hbP h
    subst b
    simp at hgap
  have hQpos : 0 < Q.length := by
    by_contra h
    have h0 : Q.length = 0 := Nat.eq_zero_of_not_pos h
    exact hEndNe (Q.eq_of_length_eq_zero h0)
  have hStartMem : Q.getVert 0 ∈ P.support := by simp
  have hEndMem : Q.getVert Q.length ∈ P.support := by
    simp
  let J : List ℕ :=
    ((List.range (Q.length - 1)).map Nat.succ).filter
      (fun k => decide (Q.getVert k ∈ P.support))
  let I : List ℕ := (0 :: J) ++ [Q.length]
  have hIhead : I.head? = some 0 := by
    change ((0 :: J) ++ [Q.length]).head? = some 0
    simp
  have hIlast : I.getLast? = some Q.length := by
    change ((0 :: J) ++ [Q.length]).getLast? = some Q.length
    rw [List.getLast?_append]
    simp
  have hIlen : I.length ≤ ell + 1 := by
    have hJlen : J.length + 1 ≤ Q.length := by
      calc
        J.length + 1 ≤ ((List.range (Q.length - 1)).map Nat.succ).length + 1 :=
          Nat.add_le_add_right (List.length_filter_le _ _) 1
        _ = Q.length := by simp [Nat.sub_add_cancel hQpos]
    have hJleEll : J.length + 1 ≤ ell := hJlen.trans hQlen
    have hIlenEq : I.length = J.length + 2 := by simp [I, Nat.add_assoc]
    rw [hIlenEq]
    omega
  have hJsorted : J.Pairwise (· < ·) := by
    exact List.Pairwise.filter _ <| List.Pairwise.map Nat.succ
      (by intro x y hxy; omega) List.pairwise_lt_range
  have hJlt : ∀ x ∈ J, x < Q.length := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hx', _⟩
    rcases List.mem_map.mp hx' with ⟨y, hy, hEq⟩
    rw [← hEq]
    have hy' : y < Q.length - 1 := List.mem_range.mp hy
    omega
  have hJpos : ∀ x ∈ J, 0 < x := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hx', _⟩
    rcases List.mem_map.mp hx' with ⟨y, hy, hEq⟩
    rw [← hEq]
    omega
  have hIsorted : I.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨?_, by simp, ?_⟩
    · apply List.pairwise_cons.mpr
      exact ⟨fun x hx => hJpos x hx, hJsorted⟩
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hQpos
      · exact hJlt x hx
  have hidx (n : ℕ) (hn : n ≤ P.length) : P.support.idxOf (P.getVert n) = n := by
    have hidxle : P.support.idxOf (P.getVert n) ≤ P.length := by
      have hx := P.support.idxOf_lt_length_of_mem (P.getVert_mem_support n)
      rw [P.length_support] at hx
      omega
    apply hP.getVert_injOn hidxle hn
    exact P.getVert_support_idxOf (P.getVert_mem_support n)
  have hstartIdx : P.support.idxOf (Q.getVert 0) = a := by
    simpa using hidx a haP
  have hendIdx : P.support.idxOf (Q.getVert Q.length) = b := by
    simpa using hidx b hbP
  have hgap' : ell < Nat.dist (P.support.idxOf (Q.getVert 0))
      (P.support.idxOf (Q.getVert Q.length)) := by
    rw [hstartIdx, hendIdx]
    exact hgap
  have hlarge := PercLib.Combinatorics.exists_consecutive_gap
    (f := fun k => P.support.idxOf (Q.getVert k)) hIhead hIlast hIlen hgap'
  · obtain ⟨i, j, hij, hbound⟩ := hlarge
    have hlt : i < j := rel_of_consecutive_pair hIsorted hij
    have hjle : j ≤ Q.length := by
      have hjI := (consecutive_pair_endpoints_mem hij).2
      change j ∈ (0 :: J) ++ [Q.length] at hjI
      rcases List.mem_append.mp hjI with hjPrefix | hjLast
      · rcases List.mem_cons.mp hjPrefix with hjZero | hjJ
        · subst j
          omega
        · exact Nat.le_of_lt (hJlt j hjJ)
      · have : j = Q.length := List.mem_singleton.mp hjLast
        omega
    have hiMem : Q.getVert i ∈ P.support := by
      have hiI := (consecutive_pair_endpoints_mem hij).1
      change i ∈ (0 :: J) ++ [Q.length] at hiI
      rcases List.mem_append.mp hiI with hiPrefix | hiLast
      · rcases List.mem_cons.mp hiPrefix with hiZero | hiJ
        · subst i
          exact hStartMem
        · exact of_decide_eq_true (List.mem_filter.mp hiJ).2
      · have : i = Q.length := List.mem_singleton.mp hiLast
        subst i
        exact hEndMem
    have hjMem : Q.getVert j ∈ P.support := by
      have hjI := (consecutive_pair_endpoints_mem hij).2
      change j ∈ (0 :: J) ++ [Q.length] at hjI
      rcases List.mem_append.mp hjI with hjPrefix | hjLast
      · rcases List.mem_cons.mp hjPrefix with hjZero | hjJ
        · subst j
          exact hStartMem
        · exact of_decide_eq_true (List.mem_filter.mp hjJ).2
      · have : j = Q.length := List.mem_singleton.mp hjLast
        subst j
        exact hEndMem
    have hNoInter : ∀ k, i < k → k < j → Q.getVert k ∉ P.support := by
      intro k hik hkj hmem
      have hklt : k < Q.length := by omega
      have hkI : k ∈ I := by
        change k ∈ (0 :: J) ++ [Q.length]
        apply List.mem_append.mpr
        left
        apply List.mem_cons.mpr
        right
        apply List.mem_filter.mpr
        have hkpos : 0 < k := by omega
        have hpred : k - 1 < Q.length - 1 := by omega
        refine ⟨List.mem_map.mpr ⟨k - 1, List.mem_range.mpr hpred, ?_⟩, ?_⟩
        · omega
        · exact decide_eq_true hmem
      exact not_strictly_between_of_consecutive_pair hIsorted hij hkI hik hkj
    have hbound' := hbound
    rw [hstartIdx, hendIdx] at hbound'
    exact ⟨i, j, hlt, hjle, hiMem, hjMem, hNoInter, hbound'⟩

private theorem exists_path_segment {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) :
    ∃ r : G.Walk (p.getVert i) (p.getVert j),
      r.IsPath ∧ r.length = j - i ∧ r.IsSubwalk p ∧
        ∀ t, t < j - i → r.getVert t = p.getVert (i + t) := by
  let r₀ := (p.drop i).take (j - i)
  have hlen : r₀.length = j - i := by
    simp [r₀, Walk.take_length, Walk.drop_length]
    omega
  have hEnd : r₀.getVert r₀.length = p.getVert j := by
    rw [hlen, Walk.take_getVert, Walk.drop_getVert]
    simp only [Nat.min_eq_left (Nat.le_refl _)]
    congr 1
    omega
  have hEnd' : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert]
    congr 1
    omega
  let r : G.Walk (p.getVert i) (p.getVert j) := r₀.copy rfl hEnd'
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · simpa [r] using (hp.drop i).take (j - i)
  · simpa [r, Walk.length_copy] using hlen
  · have hr₀ : r₀.IsSubwalk p :=
      (Walk.isSubwalk_take (p.drop i) (j - i)).trans (Walk.isSubwalk_drop p i)
    exact hr₀.copy rfl hEnd' rfl rfl
  · intro t ht
    simp only [r, Walk.getVert_copy]
    rw [Walk.take_getVert, Walk.drop_getVert]
    simp [Nat.min_eq_right (Nat.le_of_lt ht)]

private theorem idxOf_eq_of_path_vertex {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {P : G.Walk u v} (hP : P.IsPath)
    {i : ℕ} (hi : i ≤ P.length) : P.support.idxOf (P.getVert i) = i := by
  have hidxle : P.support.idxOf (P.getVert i) ≤ P.length := by
    have hmem := P.getVert_mem_support i
    have hx := P.support.idxOf_lt_length_of_mem hmem
    rw [P.length_support] at hx
    omega
  apply hP.getVert_injOn hidxle hi
  exact P.getVert_support_idxOf (P.getVert_mem_support i)

private theorem segment_interior_index {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {i n t : ℕ} (ht : t < n) :
    ((p.drop i).take n).getVert t = p.getVert (i + t) := by
  rw [Walk.take_getVert, Walk.drop_getVert]
  simp [Nat.min_eq_right (Nat.le_of_lt ht)]

theorem exists_support_index_of_subwalk {V : Type*} {G : SimpleGraph V}
    {u v a b : V} {r : G.Walk a b} {p : G.Walk u v}
    (h : r.IsSubwalk p) (z : V) (hz : z ∈ r.support) :
    ∃ n t, t < r.support.length ∧ n + t < p.support.length ∧
      p.getVert (n + t) = z := by
  rw [Walk.isSubwalk_iff_support_isInfix] at h
  rw [List.infix_iff_getElem?] at h
  obtain ⟨n, hn, hget⟩ := h
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
  have hpos := hget t (by simpa [r.length_support] using ht)
  obtain ⟨hklt, hkval⟩ := List.getElem?_eq_some_iff.mp hpos
  refine ⟨n, t, ht, by simpa [Nat.add_comm] using hklt, ?_⟩
  have hlenp : p.support.length = p.length + 1 := Walk.length_support p
  rw [p.getVert_eq_support_getElem (by omega)]
  simpa [Nat.add_comm] using hkval

theorem exists_subwalk_support_offset {V : Type*} {G : SimpleGraph V}
    {u v a b : V} {r : G.Walk a b} {p : G.Walk u v}
    (h : r.IsSubwalk p) :
    ∃ n, r.support.length + n ≤ p.support.length ∧
      ∀ (t : ℕ) (ht : t < r.support.length),
        p.support[t + n]? = some r.support[t] := by
  rw [Walk.isSubwalk_iff_support_isInfix] at h
  exact List.infix_iff_getElem?.mp h

private theorem segment_offset_eq_start {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ n, ((p.drop i).take (j - i)).support.length + n ≤ p.support.length ∧
      (∀ t (ht : t < ((p.drop i).take (j - i)).support.length),
        p.support[t + n]? = some ((p.drop i).take (j - i)).support[t]) ∧ n = i := by
  have hsub : ((p.drop i).take (j - i)).IsSubwalk p :=
    (Walk.isSubwalk_take (p.drop i) (j - i)).trans (Walk.isSubwalk_drop p i)
  obtain ⟨n, hn, hget⟩ := exists_subwalk_support_offset hsub
  refine ⟨n, hn, hget, ?_⟩
  have hseglen : ((p.drop i).take (j - i)).length = j - i := by
    simp [Walk.take_length, Walk.drop_length]
    omega
  have hzero : 0 < ((p.drop i).take (j - i)).support.length := by
    rw [Walk.length_support, hseglen]
    omega
  have hstartList : p.support[n]? = some (p.getVert i) := by
    have h := hget 0 (by simp [Walk.length_support, hseglen])
    simpa using h
  have hleN : n ≤ p.length := by
    have hpl : p.support.length = p.length + 1 := Walk.length_support p
    omega
  have hstart : p.getVert n = p.getVert i := by
    have hsome := p.getVert_eq_support_getElem? hleN
    have hopt : some (p.getVert n) = some (p.getVert i) := hsome.trans hstartList
    exact Option.some.inj hopt
  have hleI : i ≤ p.length := by omega
  have hni : n = i := hp.getVert_injOn hleN hleI hstart
  exact hni

/-- The start vertex of a path does not occur again in its support tail. -/
private theorem start_not_mem_support_tail {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : u ∉ p.support.tail := by
  have hnd : (u :: p.support.tail).Nodup := by
    rw [p.cons_tail_support]
    exact hp.support_nodup
  exact (List.nodup_cons.mp hnd).1

/-- A simple connector of length at most `ell` between distant vertices of a simple path
contains, together with a subpath of the original path, a cycle whose length is at least the
index distance divided by `ell`. The connector may meet the original path internally. -/
theorem exists_isCycle_of_short_connector {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (P : G.Walk u v) (hP : P.IsPath)
    (m a b ell : ℕ) (hm : P.length = m) (ha : a ≤ m) (hb : b ≤ m)
    {Q : G.Walk (P.getVert a) (P.getVert b)} (hQ : Q.IsPath)
    (hQlen : Q.length ≤ ell) (hell : 1 ≤ ell) (hgap : ell < Nat.dist a b) :
    ∃ w, ∃ C : G.Walk w w, C.IsCycle ∧
      (∀ e ∈ C.edges, e ∈ P.edges ∨ e ∈ Q.edges) ∧
        Nat.dist a b ≤ ell * C.length := by
  classical
  obtain ⟨i, j, hij, hjle, hiMem, hjMem, hNoInter, hbound⟩ :=
    exists_large_intersection_gap hP hm ha hb hQ hQlen hell hgap
  let ai := P.support.idxOf (Q.getVert i)
  let bj := P.support.idxOf (Q.getVert j)
  have hai_le : ai ≤ P.length := by
    have h := P.support.idxOf_lt_length_of_mem hiMem
    rw [P.length_support] at h
    omega
  have hbj_le : bj ≤ P.length := by
    have h := P.support.idxOf_lt_length_of_mem hjMem
    rw [P.length_support] at h
    omega
  have hAi : P.getVert ai = Q.getVert i := P.getVert_support_idxOf hiMem
  have hBj : P.getVert bj = Q.getVert j := P.getVert_support_idxOf hjMem
  let lo := min ai bj
  let hi := max ai bj
  have hlohi : lo ≤ hi := (min_le_left _ _).trans (le_max_left _ _)
  have hhiP : hi ≤ P.length := by
    dsimp [hi]
    exact max_le hai_le hbj_le
  obtain ⟨pLow, hpLow, hpLowLen, hpLowSub, _⟩ :=
    exists_path_segment hP hlohi hhiP
  let pOut : G.Walk (Q.getVert i) (Q.getVert j) :=
    if hab : ai ≤ bj then
      pLow.copy (by simpa [lo, hi, Nat.min_eq_left hab, Nat.max_eq_right hab] using hAi)
        (by simpa [lo, hi, Nat.min_eq_left hab, Nat.max_eq_right hab] using hBj)
    else
      pLow.reverse.copy
        (by have hba : bj ≤ ai := by omega
            simpa [lo, hi, Nat.min_eq_right hba, Nat.max_eq_left hba] using hAi)
        (by have hba : bj ≤ ai := by omega
            simpa [lo, hi, Nat.min_eq_right hba, Nat.max_eq_left hba] using hBj)
  have hpOut : pOut.IsPath := by
    by_cases hab : ai ≤ bj
    · simpa [pOut, hab, Walk.isPath_copy] using hpLow
    · have hba : bj ≤ ai := by omega
      simpa [pOut, hab, Walk.isPath_copy, Walk.isPath_reverse_iff] using hpLow
  have hpOutLen : pOut.length = Nat.dist ai bj := by
    by_cases hab : ai ≤ bj
    · simp [pOut, hab, Walk.length_copy, hpLowLen, lo, hi,
        Nat.dist_eq_sub_of_le hab]
    · have hba : bj ≤ ai := by omega
      have hhi' : hi = ai := by simp [hi, Nat.max_eq_left hba]
      have hlo' : lo = bj := by simp [lo, Nat.min_eq_right hba]
      calc
        pOut.length = hi - lo := by
          simp [pOut, hab, Walk.length_copy, Walk.length_reverse, hpLowLen]
        _ = Nat.dist ai bj := by rw [hhi', hlo', Nat.dist_eq_sub_of_le_right hba]
  have hpOutSupport : pOut.support ⊆ P.support := by
    intro z hz
    by_cases hab : ai ≤ bj
    · have hzLow : z ∈ pLow.support := by
        simpa [pOut, hab, Walk.support_copy] using hz
      exact hpLowSub.support_subset hzLow
    · have hzRev : z ∈ pLow.reverse.support := by
        simpa [pOut, hab, Walk.support_copy] using hz
      have hzLow : z ∈ pLow.support := by
        simpa [Walk.support_reverse] using hzRev
      exact hpLowSub.support_subset hzLow
  obtain ⟨qSeg, hqSeg, hqSegLen, hqSegSub, hqSegVert⟩ :=
    exists_path_segment hQ (Nat.le_of_lt hij) hjle
  let qBack := qSeg.reverse
  have hqBack : qBack.IsPath := by
    simpa [qBack, Walk.isPath_reverse_iff] using hqSeg
  have hPstartNot : Q.getVert i ∉ pOut.support.tail := by
    simpa [pOut] using start_not_mem_support_tail hpOut
  have hQstartNot : Q.getVert j ∉ qBack.support.tail := by
    simpa [qBack] using start_not_mem_support_tail hqBack
  have hdisj : pOut.support.tail.Disjoint qBack.support.tail := by
    rw [List.disjoint_left]
    intro z hzP hzQ
    have hzPMem : z ∈ P.support := hpOutSupport (List.mem_of_mem_tail hzP)
    have hzNotStart : z ≠ Q.getVert i := by
      intro hz
      exact hPstartNot (by simpa [hz] using hzP)
    obtain ⟨t, ht, hzt⟩ := Walk.mem_support_iff_exists_getVert.mp
      (List.mem_of_mem_tail hzQ)
    have hztNotEnd : z ≠ Q.getVert j := by
      intro hz
      exact hQstartNot (by simpa [hz] using hzQ)
    have htpos : 0 < t := by
      by_contra h
      have ht0 : t = 0 := by omega
      apply hztNotEnd
      rw [← ht, ht0]
      simp [qBack]
    have htlt : t < qBack.length := by
      by_contra h
      have hteq : t = qBack.length := by omega
      apply hzNotStart
      rw [← ht, hteq]
      simp [qBack, Walk.getVert_reverse]
    have htltSeg : t < qSeg.length := by simpa [qBack] using htlt
    let s := qSeg.length - t
    have hspos : 0 < s := by dsimp [s]; omega
    have hslt : s < qSeg.length := by dsimp [s]; omega
    have hsltJ : s < j - i := by simpa [hqSegLen] using hslt
    have hNo : Q.getVert (i + s) ∉ P.support := by
      apply hNoInter (i + s) <;> omega
    have hzQmem : Q.getVert (i + s) ∈ P.support := by
      have hget : z = Q.getVert (i + s) := by
        calc
          z = qBack.getVert t := ht.symm
          _ = qSeg.getVert s := by simp [qBack, s, Walk.getVert_reverse]
          _ = Q.getVert (i + s) := hqSegVert s hsltJ
      simpa [hget] using hzPMem
    exact hNo hzQmem
  have hlong : 1 < pOut.length := by
    have hdist : 1 < Nat.dist ai bj := by
      by_contra h
      have hle : Nat.dist ai bj ≤ 1 := by omega
      have hmul : ell * Nat.dist ai bj ≤ ell := by
        calc
          ell * Nat.dist ai bj ≤ ell * 1 := Nat.mul_le_mul_left ell hle
          _ = ell := by simp
      have : Nat.dist a b ≤ ell := hbound.trans hmul
      omega
    rw [hpOutLen]
    exact hdist
  let C := pOut.append qBack
  have hCcyc : C.IsCycle := by
    apply hpOut.isCycle_append hqBack hdisj
    exact Or.inl hlong
  have hPOutEdges : pOut.edges ⊆ P.edges := by
    intro e he
    by_cases hab : ai ≤ bj
    · have heLow : e ∈ pLow.edges := by
        simpa [pOut, hab, Walk.edges_copy] using he
      exact hpLowSub.edges_subset heLow
    · have heRev : e ∈ pLow.reverse.edges := by
        simpa [pOut, hab, Walk.edges_copy] using he
      have heLow : e ∈ pLow.edges := by
        simpa [Walk.edges_reverse] using heRev
      exact hpLowSub.edges_subset heLow
  have hQBackEdges : qBack.edges ⊆ Q.edges := by
    intro e he
    have heSeg : e ∈ qSeg.edges := by
      simpa [qBack, Walk.edges_reverse] using he
    exact hqSegSub.edges_subset heSeg
  have hCEdges : ∀ e ∈ C.edges, e ∈ P.edges ∨ e ∈ Q.edges := by
    intro e he
    rw [Walk.edges_append] at he
    rcases List.mem_append.mp he with hp | hq
    · exact Or.inl (hPOutEdges hp)
    · exact Or.inr (hQBackEdges hq)
  have hCLen : C.length = pOut.length + qBack.length := by simp [C]
  have hboundC : Nat.dist a b ≤ ell * C.length := by
    rw [hCLen, hpOutLen]
    exact hbound.trans (Nat.mul_le_mul_left ell (Nat.le_add_right _ _))
  exact ⟨Q.getVert i, C, hCcyc, hCEdges, hboundC⟩


end Walk

end SimpleGraph
