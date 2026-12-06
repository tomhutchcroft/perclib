/-
Copyright (c) 2026 PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PercLib contributors
-/
module

public import PercLib.Percolation.Bond.Homogeneous.Defs
public import PercLib.Percolation.Bond.Pivotal

/-!
# Orientations of a closed pivotal bond
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace PercLib.Percolation.Bond

variable {V : Type*}

/-- For a closed pivotal pair, the two terminal connections orient the pair.
The two orientations are disjoint because the pair's endpoints are disconnected. -/
theorem closedPivotal_conn_eq_union_orientations (x y a b : V) (hab : a ≠ b) :
    {ω : Config V | (insert s(a, b) ω ∈ conn x y ∧ ω \ {s(a, b)} ∉ conn x y) ∧
        s(a, b) ∉ ω} =
      (conn a x ∩ conn b y ∩ (conn a b)ᶜ) ∪
        (conn a y ∩ conn b x ∩ (conn a b)ᶜ) := by
  classical
  ext ω
  constructor
  · rintro ⟨hp, hc⟩
    have hdel : ω \ {s(a, b)} = ω :=
      Set.sdiff_singleton_eq_self hc
    obtain ⟨hn, h | h⟩ := by
      simpa only [hdel] using (pivotal_conn_iff ω x y a b hab).1 hp
    · exact Or.inl ⟨⟨h.1.symm, h.2.symm⟩,
        fun hh => hn (conn_trans (conn_trans h.1 hh) h.2.symm)⟩
    · exact Or.inr ⟨⟨h.2.symm, h.1.symm⟩,
        fun hh => hn (conn_trans (conn_trans h.1 hh.symm) h.2.symm)⟩
  · intro ho
    have hn : ω ∉ conn a b := ho.elim And.right And.right
    have hc : s(a, b) ∉ ω := fun he => hn (mem_conn_of_mem hab he)
    have hdel : ω \ {s(a, b)} = ω :=
      Set.sdiff_singleton_eq_self hc
    refine ⟨(pivotal_conn_iff ω x y a b hab).2 ?_, hc⟩
    rw [hdel]
    rcases ho with ⟨⟨hax, hby⟩, _⟩ | ⟨⟨hay, hbx⟩, _⟩
    · exact ⟨fun hxy => hn (conn_trans (conn_trans hax hxy) hby.symm),
        Or.inl ⟨hax.symm, hby.symm⟩⟩
    · exact ⟨fun hxy => hn (conn_trans (conn_trans hay hxy.symm) hbx.symm),
        Or.inr ⟨hbx.symm, hay.symm⟩⟩

theorem disjoint_closedPivotal_conn_orientations (x y a b : V) :
    Disjoint (conn a x ∩ conn b y ∩ (conn a b)ᶜ)
      (conn a y ∩ conn b x ∩ (conn a b)ᶜ) := by
  rw [Set.disjoint_left]
  rintro ω ⟨⟨hax, _⟩, hn⟩ ⟨⟨_, hbx⟩, _⟩
  exact hn (conn_trans hax hbx.symm)

/-- Under the homogeneous graph law, the closed-pivotal probability is the sum of
the two separated connection probabilities appearing in the revealed-cluster bound. -/
theorem law_closedPivotal_conn_eq_add_orientations [Countable V] (G : SimpleGraph V)
    (p : unitInterval) (x y : V) {a b : V} (hab : G.Adj a b) :
    law (homogeneousProfile G p)
        {ω | (insert s(a, b) ω ∈ conn x y ∧ ω \ {s(a, b)} ∉ conn x y) ∧ s(a, b) ∉ ω} =
      law (homogeneousProfile G p) (conn a x ∩ conn b y ∩ (conn a b)ᶜ) +
        law (homogeneousProfile G p) (conn a y ∩ conn b x ∩ (conn a b)ᶜ) := by
  rw [closedPivotal_conn_eq_union_orientations x y a b hab.ne]
  exact measure_union (disjoint_closedPivotal_conn_orientations x y a b)
    (((measurableSet_conn a y).inter (measurableSet_conn b x)).inter
      (measurableSet_conn a b).compl)

end PercLib.Percolation.Bond
