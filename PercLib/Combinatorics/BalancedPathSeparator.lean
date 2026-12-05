/-
Copyright (c) 2026 The PercLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card

/-!
# Balanced path separators in finite connected graphs

## Main results

* `exists_balanced_path_separator` constructs a simple path whose support separates the remaining
  vertices into two balanced parts.
* `exists_path_of_no_small_balanced_separator` gives a lower bound on the length of a path when
  every small vertex deletion leaves an oversized component.
-/

@[expose] public section

namespace PercLib.Combinatorics

private structure DFSFrame (V : Type*) where
  vertex : V
  scanned : Finset V
  todo : List V

private structure DFSState (V : Type*) where
  done : Finset V
  unseen : Finset V
  frames : List (DFSFrame V)

private def DFSFrame.Valid {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    (f : DFSFrame V) (unseen : Finset V) : Prop :=
  f.scanned ∪ f.todo.toFinset = Finset.univ ∧
    Disjoint f.scanned f.todo.toFinset ∧ f.todo.Nodup ∧
      ∀ w ∈ f.scanned, G.Adj f.vertex w → w ∉ unseen

private def DFSState.Valid {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    (root : V) (s : DFSState V) : Prop :=
  let stack := s.frames.map DFSFrame.vertex
  let stackSet := stack.toFinset
  (s.done ∪ stackSet) ∪ s.unseen = Finset.univ ∧
    Disjoint s.done stackSet ∧ Disjoint s.done s.unseen ∧ Disjoint stackSet s.unseen ∧
      stack.Nodup ∧ List.IsChain G.Adj stack ∧
        (∀ a ∈ s.done, ∀ b ∈ s.unseen, ¬ G.Adj a b) ∧
          (∀ f ∈ s.frames, f.Valid (G := G) s.unseen) ∧
            (root ∈ s.done ∨ root ∈ stackSet)

private lemma DFSFrame.Valid.mono_unseen {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] {f : DFSFrame V} {B B' : Finset V}
    (h : f.Valid (G := G) B) (hsub : B' ⊆ B) : f.Valid (G := G) B' := by
  rcases h with ⟨hcover, hdisj, hnd, hno⟩
  exact ⟨hcover, hdisj, hnd, fun w hw hadj hmem => hno w hw hadj (hsub hmem)⟩

private lemma DFSFrames.Valid.mono_unseen {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] {frames : List (DFSFrame V)} {B B' : Finset V}
    (h : ∀ f ∈ frames, f.Valid (G := G) B) (hsub : B' ⊆ B) :
    ∀ f ∈ frames, f.Valid (G := G) B' := by
  intro f hf
  exact (h f hf).mono_unseen hsub

private def DFSFrame.scan {V : Type*} [DecidableEq V] (f : DFSFrame V) (w : V) (ws : List V) :
    DFSFrame V :=
  { f with scanned := insert w f.scanned, todo := ws }

private def DFSState.skipCandidate {V : Type*} [DecidableEq V] (s : DFSState V) (f : DFSFrame V)
    (rest : List (DFSFrame V)) (w : V) (ws : List V) : DFSState V :=
  { s with frames := f.scan w ws :: rest }

private def DFSState.discoverChild {V : Type*} [DecidableEq V] (s : DFSState V) (f : DFSFrame V)
    (rest : List (DFSFrame V)) (w : V) (ws all : List V) : DFSState V :=
  { s with unseen := s.unseen.erase w, frames := ⟨w, ∅, all⟩ :: f.scan w ws :: rest }

private def DFSState.finishFrame {V : Type*} [DecidableEq V] (s : DFSState V) (f : DFSFrame V)
    (rest : List (DFSFrame V)) : DFSState V :=
  { s with done := insert f.vertex s.done, frames := rest }

private noncomputable def DFSState.initial {V : Type*} [Fintype V] [DecidableEq V] (root : V) :
    DFSState V :=
  ⟨∅, Finset.univ.erase root, [⟨root, ∅, Finset.univ.toList⟩]⟩

private lemma DFSState.initial_valid {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] (root : V) :
    (DFSState.initial (V := V) root).Valid (G := G) root := by
  simp [DFSState.initial, DFSState.Valid, DFSFrame.Valid, Finset.nodup_toList]

private lemma DFSFrame.valid_scan {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {f : DFSFrame V} {B : Finset V} {w : V} {ws : List V}
    (hf : f.Valid (G := G) B) (htodo : f.todo = w :: ws)
    (hskip : ¬ (G.Adj f.vertex w ∧ w ∈ B)) :
    (f.scan w ws).Valid (G := G) B := by
  rcases hf with ⟨hcover, hdisj, hnd, hno⟩
  rw [htodo] at hcover hdisj hnd
  have hhead : w ∉ f.scanned := by
    intro hw
    have hmem : w ∈ (w :: ws).toFinset := by simp
    exact (Finset.disjoint_left.mp hdisj) hw hmem
  have htailDisj : Disjoint f.scanned ws.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hxws
    exact (Finset.disjoint_left.mp hdisj) hx (by simp [List.toFinset_cons, hxws])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [DFSFrame.scan, List.toFinset_cons, Finset.union_insert,
      Finset.insert_union, Finset.union_assoc, Finset.union_left_comm,
      Finset.union_comm] using hcover
  · rw [Finset.disjoint_left]
    intro x hx hxws
    rcases Finset.mem_insert.mp hx with hxw | hxold
    · subst x
      have hxws' : w ∈ ws := by simpa [DFSFrame.scan] using hxws
      exact (List.nodup_cons.mp hnd).1 hxws'
    · exact (Finset.disjoint_left.mp htailDisj) hxold hxws
  · exact (List.nodup_cons.mp hnd).2
  · intro x hx hadj
    rcases Finset.mem_insert.mp hx with hxw | hxold
    · subst x
      by_contra hmem
      exact hskip ⟨hadj, hmem⟩
    · exact hno x hxold hadj

private lemma DFSFrame.noEdge_of_finished {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {f : DFSFrame V} {B : Finset V}
    (hf : f.Valid (G := G) B) (hempty : f.todo = []) :
    ∀ b ∈ B, ¬ G.Adj f.vertex b := by
  rcases hf with ⟨hcover, _, _, hno⟩
  have hscan : f.scanned = Finset.univ := by simpa [hempty] using hcover
  intro b hb hadj
  exact hno b (by rw [hscan]; simp) hadj hb

private lemma DFSState.valid_skipCandidate {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {root : V} {s : DFSState V} {f : DFSFrame V}
    {rest : List (DFSFrame V)} {w : V} {ws : List V}
    (hvalid : s.Valid (G := G) root) (hframes : s.frames = f :: rest)
    (htodo : f.todo = w :: ws) (hskip : ¬ (G.Adj f.vertex w ∧ w ∈ s.unseen)) :
    (s.skipCandidate f rest w ws).Valid (G := G) root := by
  rcases hvalid with ⟨hpartition, hdoneStack, hdoneUnseen, hstackUnseen, hnodup, hchain,
    hnoEdges, hframeValid, hroot⟩
  have htop : f.Valid (G := G) s.unseen := hframeValid f (by simp [hframes])
  have hnewTop : (f.scan w ws).Valid (G := G) s.unseen :=
    DFSFrame.valid_scan htop htodo hskip
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hpartition
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hdoneStack
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hdoneUnseen
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hstackUnseen
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hnodup
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hchain
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hnoEdges
  · intro g hg
    simp only [DFSState.skipCandidate, List.mem_cons] at hg ⊢
    rcases hg with rfl | hg
    · exact hnewTop
    · exact hframeValid g (by simp [hframes, hg])
  · simpa [DFSState.skipCandidate, hframes, DFSFrame.scan] using hroot

private lemma DFSState.valid_discoverChild {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {root : V} {s : DFSState V} {f : DFSFrame V}
    {rest : List (DFSFrame V)} {w : V} {ws all : List V}
    (hvalid : s.Valid (G := G) root) (hframes : s.frames = f :: rest)
    (htodo : f.todo = w :: ws) (hadj : G.Adj f.vertex w) (hw : w ∈ s.unseen)
    (hall : all.toFinset = Finset.univ) (hndall : all.Nodup) :
    (s.discoverChild f rest w ws all).Valid (G := G) root := by
  rcases hvalid with ⟨hpartition, hdoneStack, hdoneUnseen, hstackUnseen, hnodup, hchain,
    hnoEdges, hframeValid, hroot⟩
  have htop : f.Valid (G := G) s.unseen := hframeValid f (by simp [hframes])
  have hnewUnseenSub : s.unseen.erase w ⊆ s.unseen := Finset.erase_subset _ _
  have htopRemoved : f.Valid (G := G) (s.unseen.erase w) :=
    htop.mono_unseen hnewUnseenSub
  have hskipRemoved : ¬ (G.Adj f.vertex w ∧ w ∈ s.unseen.erase w) := by simp
  have hparent : (f.scan w ws).Valid (G := G) (s.unseen.erase w) :=
    DFSFrame.valid_scan htopRemoved htodo hskipRemoved
  have hchild : (⟨w, ∅, all⟩ : DFSFrame V).Valid (G := G) (s.unseen.erase w) := by
    simp [DFSFrame.Valid, hall, hndall]
  have hwDone : w ∉ s.done := (Finset.disjoint_right.mp hdoneUnseen) hw
  have hwStackSet : w ∉ (s.frames.map DFSFrame.vertex).toFinset :=
    Finset.disjoint_right.mp hstackUnseen hw
  have hwStack : w ∉ s.frames.map DFSFrame.vertex := by
    simpa using hwStackSet
  have hnewFrames : (s.discoverChild f rest w ws all).frames =
      ⟨w, ∅, all⟩ :: f.scan w ws :: rest := by
    simp [DFSState.discoverChild]
  have hwRest : w ∉ (rest.map DFSFrame.vertex).toFinset := by
    intro h
    have h' : w ∈ rest.map DFSFrame.vertex := by simpa using h
    exact hwStack (by simp [hframes, h'])
  have hwHead : w ≠ f.vertex := by
    intro h
    apply hwStack
    simp [hframes, List.map_cons, h]
  have hpartitionOld :
      (s.done ∪ insert f.vertex (rest.map DFSFrame.vertex).toFinset) ∪ s.unseen =
        Finset.univ := by
    simpa [hframes, List.map_cons, List.toFinset_cons, Finset.union_assoc] using hpartition
  have hpartitionMove :
      insert w (insert f.vertex (rest.map DFSFrame.vertex).toFinset) ∪ s.unseen.erase w =
        insert f.vertex (rest.map DFSFrame.vertex).toFinset ∪ s.unseen := by
    ext x
    by_cases hx : x = w
    · subst x
      simp [hw, hwHead, hwRest]
    · simp [hx]
  have hnewPartition :
      (s.done ∪ insert w (insert f.vertex (rest.map DFSFrame.vertex).toFinset)) ∪
          s.unseen.erase w = Finset.univ := by
    calc
      _ = s.done ∪
          (insert f.vertex (rest.map DFSFrame.vertex).toFinset ∪ s.unseen) := by
        rw [Finset.union_assoc, hpartitionMove]
      _ = Finset.univ := by simpa [Finset.union_assoc] using hpartitionOld
  have hnewDoneStack :
      Disjoint s.done (insert w (insert f.vertex (rest.map DFSFrame.vertex).toFinset)) := by
    rw [Finset.disjoint_left]
    intro x hxDone hxStack
    simp only [Finset.mem_insert] at hxStack
    rcases hxStack with hxw | hxStack
    · exact hwDone (hxw ▸ hxDone)
    · exact (Finset.disjoint_left.mp hdoneStack) hxDone (by simpa [hframes] using hxStack)
  have hnewDoneUnseen : Disjoint s.done (s.unseen.erase w) := by
    rw [Finset.disjoint_left]
    intro x hxDone hxErase
    exact (Finset.disjoint_left.mp hdoneUnseen) hxDone (Finset.mem_erase.mp hxErase).2
  have hnewStackUnseen :
      Disjoint (insert w (insert f.vertex (rest.map DFSFrame.vertex).toFinset))
        (s.unseen.erase w) := by
    rw [Finset.disjoint_left]
    intro x hxStack hxErase
    simp only [Finset.mem_insert] at hxStack
    rcases hxStack with hxw | hxStack
    · exact (Finset.mem_erase.mp hxErase).1 hxw
    · exact (Finset.disjoint_left.mp hstackUnseen)
        (by simpa [hframes, List.map_cons, List.toFinset_cons] using hxStack)
        (Finset.mem_erase.mp hxErase).2
  have hnewNodup : (w :: f.vertex :: rest.map DFSFrame.vertex).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, ?_⟩
    · intro hx
      have : w ∈ (s.frames.map DFSFrame.vertex).toFinset := by
        simpa [hframes, List.map_cons, List.toFinset_cons] using hx
      exact hwStackSet this
    · simpa [hframes] using hnodup
  have htailChain : List.IsChain G.Adj (f.vertex :: rest.map DFSFrame.vertex) := by
    simpa [hframes] using hchain
  have hnewChain : List.IsChain G.Adj (w :: f.vertex :: rest.map DFSFrame.vertex) := by
    rw [List.isChain_cons_iff]
    exact Or.inr ⟨f.vertex, rest.map DFSFrame.vertex, hadj.symm, htailChain, rfl⟩
  have hnewRoot : root ∈ s.done ∨
      root ∈ (w :: f.vertex :: rest.map DFSFrame.vertex).toFinset := by
    rcases hroot with hroot | hroot
    · exact Or.inl hroot
    · exact Or.inr (by
        have : root ∈ (f.vertex :: rest.map DFSFrame.vertex).toFinset := by
          simpa [hframes] using hroot
        simp only [List.toFinset_cons, Finset.mem_insert]
        have this' : root = f.vertex ∨ root ∈ (rest.map DFSFrame.vertex).toFinset := by
          simpa [List.toFinset_cons] using this
        exact Or.inr this')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [DFSState.discoverChild, hnewFrames, DFSFrame.scan, List.map_cons,
      List.toFinset_cons, Finset.union_assoc] using hnewPartition
  · simpa [DFSState.discoverChild, hnewFrames, DFSFrame.scan, List.map_cons,
      List.toFinset_cons] using hnewDoneStack
  · exact hnewDoneUnseen
  · simpa [DFSState.discoverChild, hnewFrames, DFSFrame.scan, List.map_cons,
      List.toFinset_cons] using hnewStackUnseen
  · simpa [DFSState.discoverChild, hnewFrames, DFSFrame.scan, List.map_cons] using hnewNodup
  · simpa [DFSState.discoverChild, hnewFrames, DFSFrame.scan, List.map_cons] using hnewChain
  · intro a ha b hb hab
    exact hnoEdges a ha b (Finset.mem_erase.mp hb).2 hab
  · intro g hg
    simp only [hnewFrames, List.mem_cons] at hg ⊢
    rcases hg with rfl | hg
    · exact hchild
    · rcases hg with rfl | hg
      · exact hparent
      · exact (hframeValid g (by simp [hframes, hg])).mono_unseen hnewUnseenSub
  · simpa [DFSState.discoverChild, hnewFrames, DFSFrame.scan, List.map_cons,
      List.toFinset_cons] using hnewRoot

private lemma DFSState.valid_finishFrame {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {root : V} {s : DFSState V} {f : DFSFrame V}
    {rest : List (DFSFrame V)} (hvalid : s.Valid (G := G) root)
    (hframes : s.frames = f :: rest) (hempty : f.todo = []) :
    (s.finishFrame f rest).Valid (G := G) root := by
  rcases hvalid with ⟨hpartition, hdoneStack, hdoneUnseen, hstackUnseen, hnodup, hchain,
    hnoEdges, hframeValid, hroot⟩
  have htop : f.Valid (G := G) s.unseen := hframeValid f (by simp [hframes])
  have hfinishedNoEdge := DFSFrame.noEdge_of_finished htop hempty
  have hstackList : s.frames.map DFSFrame.vertex = f.vertex :: rest.map DFSFrame.vertex := by
    simp [hframes]
  have hstackSet : (s.frames.map DFSFrame.vertex).toFinset =
      insert f.vertex (rest.map DFSFrame.vertex).toFinset := by
    simp [hstackList]
  have hpartitionNew :
      (insert f.vertex s.done ∪ (rest.map DFSFrame.vertex).toFinset) ∪ s.unseen =
        Finset.univ := by
    simpa [hstackSet, Finset.union_assoc, Finset.union_left_comm,
      Finset.union_comm] using hpartition
  have hdoneStackNew :
      Disjoint (insert f.vertex s.done) (rest.map DFSFrame.vertex).toFinset := by
    have hheadNotRest : f.vertex ∉ rest.map DFSFrame.vertex := by
      have hn := hnodup
      rw [hstackList] at hn
      exact (List.nodup_cons.mp hn).1
    rw [Finset.disjoint_left]
    intro x hxDone hxRest
    simp only [Finset.mem_insert] at hxDone
    rcases hxDone with rfl | hxDone
    · exact hheadNotRest (by simpa using hxRest)
    · exact (Finset.disjoint_left.mp hdoneStack) hxDone (by simp [hstackList, hxRest])
  have hdoneUnseenNew : Disjoint (insert f.vertex s.done) s.unseen := by
    rw [Finset.disjoint_left]
    intro x hxDone hxUnseen
    simp only [Finset.mem_insert] at hxDone
    rcases hxDone with rfl | hxDone
    · exact (Finset.disjoint_left.mp hstackUnseen) (by simp [hstackList]) hxUnseen
    · exact (Finset.disjoint_left.mp hdoneUnseen) hxDone hxUnseen
  have hstackUnseenNew : Disjoint (rest.map DFSFrame.vertex).toFinset s.unseen := by
    rw [Finset.disjoint_left]
    intro x hxRest hxUnseen
    exact (Finset.disjoint_left.mp hstackUnseen) (by simp [hstackList, hxRest]) hxUnseen
  have hnodupNew : (rest.map DFSFrame.vertex).Nodup := by
    have h := hnodup
    rw [hstackList] at h
    exact (List.nodup_cons.mp h).2
  have hchainNew : List.IsChain G.Adj (rest.map DFSFrame.vertex) := by
    have h := hchain
    rw [hstackList] at h
    exact h.tail
  have hnoEdgesNew : ∀ a ∈ insert f.vertex s.done, ∀ b ∈ s.unseen, ¬ G.Adj a b := by
    intro a ha b hb hadj
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact hfinishedNoEdge b hb hadj
    · exact hnoEdges a ha b hb hadj
  have hrootNew : root ∈ insert f.vertex s.done ∨
      root ∈ (rest.map DFSFrame.vertex).toFinset := by
    rcases hroot with hroot | hroot
    · exact Or.inl (by simp [hroot])
    · rw [hstackList, List.mem_toFinset] at hroot
      simp only [List.mem_cons] at hroot
      rcases hroot with hroot | hroot
      · exact Or.inl (by simp [hroot])
      · exact Or.inr (by simpa using hroot)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [DFSState.finishFrame, hframes, List.map_cons, List.toFinset_cons,
      Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hpartitionNew
  · simpa [DFSState.finishFrame, hframes, List.map_cons, List.toFinset_cons] using hdoneStackNew
  · simpa [DFSState.finishFrame, hframes, List.map_cons, List.toFinset_cons] using hdoneUnseenNew
  · simpa [DFSState.finishFrame, hframes, List.map_cons, List.toFinset_cons] using hstackUnseenNew
  · simpa [DFSState.finishFrame, hframes, List.map_cons] using hnodupNew
  · simpa [DFSState.finishFrame, hframes, List.map_cons] using hchainNew
  · simpa [DFSState.finishFrame, hframes] using hnoEdgesNew
  · intro g hg
    have hg' : g ∈ rest := by simpa [DFSState.finishFrame, hframes] using hg
    exact hframeValid g (by simp [hframes, hg'])
  · simpa [DFSState.finishFrame, hframes, List.map_cons, List.toFinset_cons] using hrootNew

private noncomputable def DFSState.step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (s : DFSState V) : DFSState V := by
  classical
  match s.frames with
  | [] => exact s
  | f :: rest =>
    match f.todo with
    | [] => exact s.finishFrame f rest
    | w :: ws =>
      if G.Adj f.vertex w ∧ w ∈ s.unseen then
        exact s.discoverChild f rest w ws Finset.univ.toList
      else exact s.skipCandidate f rest w ws

private lemma DFSState.step_valid {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {root : V} {s : DFSState V} (hvalid : s.Valid (G := G) root) :
    (s.step (G := G)).Valid (G := G) root := by
  classical
  cases hframes : s.frames with
  | nil => simpa [DFSState.step, hframes] using hvalid
  | cons f rest =>
    cases htodo : f.todo with
    | nil =>
      simpa [DFSState.step, hframes, htodo] using
        (DFSState.valid_finishFrame hvalid hframes htodo)
    | cons w ws =>
      by_cases h : G.Adj f.vertex w ∧ w ∈ s.unseen
      · have hall : ((Finset.univ : Finset V).toList).toFinset = Finset.univ := by simp
        have hnd : ((Finset.univ : Finset V).toList).Nodup := Finset.nodup_toList _
        simpa [DFSState.step, hframes, htodo, h] using
          (DFSState.valid_discoverChild hvalid hframes htodo h.1 h.2 hall hnd)
      · simpa [DFSState.step, hframes, htodo, h] using
          (DFSState.valid_skipCandidate hvalid hframes htodo h)

private noncomputable def DFSState.measure {V : Type*} [Fintype V]
    (s : DFSState V) : ℕ :=
  s.unseen.card * (Fintype.card V + 1) +
    (s.frames.map (fun f => f.todo.length)).sum + s.frames.length

private lemma DFSState.measure_step_lt {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {s : DFSState V} (hne : s.frames ≠ []) :
    (s.step (G := G)).measure < s.measure := by
  classical
  cases hframes : s.frames with
  | nil => exact (hne hframes).elim
  | cons f rest =>
    cases htodo : f.todo with
    | nil =>
      have hstep : s.step (G := G) = s.finishFrame f rest := by
        simp [DFSState.step, hframes, htodo]
      rw [hstep]
      simp [DFSState.measure, DFSState.finishFrame, hframes, htodo]
    | cons w ws =>
      by_cases h : G.Adj f.vertex w ∧ w ∈ s.unseen
      · have hallLen : ((Finset.univ : Finset V).toList).length = Fintype.card V := by simp
        have hcard : (s.unseen.erase w).card + 1 = s.unseen.card := by
          rw [Finset.card_erase_of_mem h.2]
          have hpos : 0 < s.unseen.card := Finset.card_pos.mpr ⟨w, h.2⟩
          omega
        have hmul : (s.unseen.erase w).card * (Fintype.card V + 1) +
            (Fintype.card V + 1) = s.unseen.card * (Fintype.card V + 1) := by
          calc
            _ = ((s.unseen.erase w).card + 1) * (Fintype.card V + 1) := by
              rw [Nat.add_mul]
              simp
            _ = s.unseen.card * (Fintype.card V + 1) := by rw [hcard]
        have hstep : s.step (G := G) =
            s.discoverChild f rest w ws Finset.univ.toList := by
          simp [DFSState.step, hframes, htodo, h]
        rw [hstep]
        simp [DFSState.measure, DFSState.discoverChild, DFSFrame.scan,
          hframes, htodo, hallLen]
        omega
      · have hstep : s.step (G := G) = s.skipCandidate f rest w ws := by
          simp [DFSState.step, hframes, htodo, h]
        rw [hstep]
        simp [DFSState.measure, DFSState.skipCandidate, DFSFrame.scan,
          hframes, htodo]

private noncomputable def DFSState.search {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (target : ℕ) (s : DFSState V) : DFSState V :=
  if s.done.card = target ∨ s.frames = [] then s
  else DFSState.search (G := G) target (s.step (G := G))
termination_by s.measure
decreasing_by
  apply DFSState.measure_step_lt
  intro hnil
  exact ‹¬ (s.done.card = target ∨ s.frames = [])› (Or.inr hnil)

private lemma DFSState.search_valid {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] (target : ℕ) {root : V} {s : DFSState V}
    (hvalid : s.Valid (G := G) root) :
    (DFSState.search (G := G) target s).Valid (G := G) root := by
  classical
  induction hs : s.measure using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    unfold DFSState.search
    split
    · exact hvalid
    · have hlt : (s.step (G := G)).measure < n := by
        rw [← hs]
        exact DFSState.measure_step_lt (by
          intro hnil
          exact ‹¬ (s.done.card = target ∨ s.frames = [])› (Or.inr hnil))
      apply ih ((s.step (G := G)).measure) hlt
      · exact DFSState.step_valid hvalid
      · rfl

private lemma DFSState.search_stops {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (target : ℕ) (s : DFSState V) :
    let result := DFSState.search (G := G) target s
    result.done.card = target ∨ result.frames = [] := by
  classical
  induction hs : s.measure using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    dsimp only
    unfold DFSState.search
    split
    · assumption
    · have hlt : (s.step (G := G)).measure < n := by
        rw [← hs]
        apply DFSState.measure_step_lt
        intro hnil
        exact ‹¬ (s.done.card = target ∨ s.frames = [])› (Or.inr hnil)
      exact ih _ hlt (s.step (G := G)) rfl

private lemma DFSState.step_done_card_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] (s : DFSState V) :
    (s.step (G := G)).done.card ≤ s.done.card + 1 := by
  classical
  cases hframes : s.frames with
  | nil => simp [DFSState.step, hframes]
  | cons f rest =>
    cases htodo : f.todo with
    | nil =>
      simpa [DFSState.step, hframes, htodo, DFSState.finishFrame] using
        (Finset.card_insert_le f.vertex s.done)
    | cons w ws =>
      by_cases h : G.Adj f.vertex w ∧ w ∈ s.unseen
      · simp [DFSState.step, hframes, htodo, h, DFSState.discoverChild]
      · simp [DFSState.step, hframes, htodo, h, DFSState.skipCandidate]

private lemma DFSState.search_done_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] (target : ℕ) (s : DFSState V)
    (hbound : s.done.card ≤ target) :
    (DFSState.search (G := G) target s).done.card ≤ target := by
  classical
  induction hs : s.measure using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    unfold DFSState.search
    split
    · exact hbound
    · have hneq : s.done.card ≠ target := by
        intro heq
        exact ‹¬ (s.done.card = target ∨ s.frames = [])› (Or.inl heq)
      have hlt : s.done.card < target := Nat.lt_of_le_of_ne hbound hneq
      have hstepBound : (s.step (G := G)).done.card ≤ target := by
        have hstep := DFSState.step_done_card_le (G := G) s
        omega
      have hmeasure : (s.step (G := G)).measure < n := by
        rw [← hs]
        apply DFSState.measure_step_lt
        intro hnil
        exact ‹¬ (s.done.card = target ∨ s.frames = [])› (Or.inr hnil)
      have hrec := ih _ hmeasure (s.step (G := G)) hstepBound rfl
      exact hrec

private lemma DFSState.done_eq_univ_of_empty_of_connected {V : Type*}
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] {root : V}
    {s : DFSState V} (hconn : G.Connected) (hvalid : s.Valid (G := G) root)
    (hempty : s.frames = []) : s.done = Finset.univ := by
  rcases hvalid with ⟨hpartition, hdoneStack, hdoneUnseen, hstackUnseen, hnodup, hchain,
    hnoEdges, hframeValid, hroot⟩
  have hpartition' : s.done ∪ s.unseen = Finset.univ := by
    simpa [hempty] using hpartition
  have hrootDone : root ∈ s.done := by
    rcases hroot with h | h
    · exact h
    · simp [hempty] at h
  have hunseen_empty : s.unseen = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨p, _⟩ := hconn.exists_isPath root x
    have hxNotDone : x ∉ s.done := by
      intro hxDone
      exact (Finset.disjoint_left.mp hdoneUnseen) hxDone hx
    have hxNotDoneSet : x ∉ (s.done : Set V) := by simpa using hxNotDone
    obtain ⟨d, hd, hdf, hds⟩ := p.exists_boundary_dart (s.done : Set V)
      (Finset.mem_coe.mpr hrootDone) hxNotDoneSet
    have hdFirst : d.fst ∈ s.done := Finset.mem_coe.mp hdf
    have hdSecond : d.snd ∈ s.unseen := by
      have hmem : d.snd ∈ Finset.univ := Finset.mem_univ _
      rw [← hpartition'] at hmem
      rcases Finset.mem_union.mp hmem with hdDone | hdUnseen
      · exact (hds (Finset.mem_coe.mpr hdDone)).elim
      · exact hdUnseen
    exact hnoEdges d.fst hdFirst d.snd hdSecond d.adj
  have : s.done ∪ (∅ : Finset V) = Finset.univ := by simpa [hunseen_empty] using hpartition'
  simpa using this

/-- A finite connected graph with at least two vertices has a simple path whose removal
separates the other vertices into two parts, each of size at most two thirds of the graph. -/
theorem exists_balanced_path_separator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hm : 2 ≤ Fintype.card V) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ ∃ A B : Finset V,
      (A ∪ B) ∪ P.support.toFinset = Finset.univ ∧
      Disjoint A B ∧ Disjoint A P.support.toFinset ∧ Disjoint B P.support.toFinset ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      3 * A.card ≤ 2 * Fintype.card V ∧ 3 * B.card ≤ 2 * Fintype.card V := by
  classical
  let m := Fintype.card V
  let target := (m + 2) / 3
  let initial := DFSState.initial (V := V) (Classical.choice hconn.nonempty)
  let result := DFSState.search (G := G) target initial
  have htargetPos : 0 < target := by dsimp [target, m]; omega
  have htargetLt : target < m := by dsimp [target, m]; omega
  have hinitialValid : initial.Valid (G := G) (Classical.choice hconn.nonempty) := by
    exact DFSState.initial_valid _
  have hresultValid : result.Valid (G := G) (Classical.choice hconn.nonempty) := by
    exact DFSState.search_valid target hinitialValid
  have hresultBound : result.done.card ≤ target := by
    apply DFSState.search_done_le
    simp [initial, DFSState.initial]
  have hstop := DFSState.search_stops (G := G) target initial
  dsimp [result] at hstop
  rcases hstop with htarget | hempty
  · have hemptyFalse : result.frames ≠ [] := by
      intro hframes
      have hdoneUniv := DFSState.done_eq_univ_of_empty_of_connected hconn hresultValid hframes
      have : m = target := by simpa [result, hdoneUniv, m] using htarget
      omega
    have hvertices : result.frames.map DFSFrame.vertex ≠ [] := by
      intro hnil
      cases hframes : result.frames with
      | nil => exact hemptyFalse hframes
      | cons f rest => simp [hframes] at hnil
    rcases hresultValid with ⟨hpartition, hdoneStack, hdoneUnseen, hstackUnseen,
      hnodup, hchain, hnoEdges, hframeValid, hroot⟩
    let vertices := result.frames.map DFSFrame.vertex
    let P := SimpleGraph.Walk.ofSupport (G := G) vertices hvertices hchain
    have hPpath : P.IsPath := by
      rw [SimpleGraph.Walk.isPath_def,
        SimpleGraph.Walk.support_ofSupport hvertices hchain]
      exact hnodup
    have hstackCardPos : 0 < vertices.toFinset.card := by
      cases hframes : result.frames with
      | nil => exact (hemptyFalse hframes).elim
      | cons f rest =>
        apply Finset.card_pos.mpr
        exact ⟨f.vertex, by simp [vertices, hframes]⟩
    have hcardParts : result.done.card + vertices.toFinset.card + result.unseen.card = m := by
      have hdisj : Disjoint (result.done ∪ vertices.toFinset) result.unseen := by
        rw [Finset.disjoint_left]
        intro x hx hu
        rcases Finset.mem_union.mp hx with hd | hs
        · exact (Finset.disjoint_left.mp hdoneUnseen) hd hu
        · exact (Finset.disjoint_left.mp hstackUnseen) hs hu
      have heq := congrArg Finset.card hpartition
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_union_of_disjoint hdoneStack] at heq
      simpa [m] using heq
    have hAupper : 3 * result.done.card ≤ 2 * m := by
      dsimp [target, m] at htarget
      omega
    have hBupper : 3 * result.unseen.card ≤ 2 * m := by
      have hparts' : target + vertices.toFinset.card + result.unseen.card = m := by
        rw [← htarget]
        exact hcardParts
      have hceil : m ≤ 3 * target := by dsimp [target]; omega
      omega
    refine ⟨vertices.head hvertices, vertices.getLast hvertices, P, hPpath,
      result.done, result.unseen, ?_, hdoneUnseen, ?_, ?_, hnoEdges, hAupper, hBupper⟩
    · simpa [P, vertices, SimpleGraph.Walk.support_ofSupport,
        Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using hpartition
    · simpa [P, vertices, SimpleGraph.Walk.support_ofSupport] using hdoneStack
    · simpa [P, vertices, SimpleGraph.Walk.support_ofSupport] using hstackUnseen.symm
  · have hdoneUniv := DFSState.done_eq_univ_of_empty_of_connected hconn hresultValid hempty
    have : m ≤ target := by simpa [result, hdoneUniv, m] using hresultBound
    omega

/-- If no deletion of at most `k` vertices admits a balanced separation of its complement,
then the graph has a simple path of at least `k` edges. -/
theorem exists_path_of_no_small_balanced_separator {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hconn : G.Connected) (hm : 2 ≤ Fintype.card V)
    (k : ℕ)
    (hsep : ∀ S A B : Finset V, S.card ≤ k →
      (A ∪ B) ∪ S = Finset.univ → Disjoint A B → Disjoint A S → Disjoint B S →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      3 * A.card ≤ 2 * Fintype.card V → 3 * B.card ≤ 2 * Fintype.card V → False) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ k ≤ P.length := by
  classical
  obtain ⟨u, v, P, hP, A, B, hparts, hAB, hAS, hBS, hnoEdge, hAcard, hBcard⟩ :=
    exists_balanced_path_separator G hconn hm
  have hsupportNodup : P.support.Nodup := P.isPath_def.mp hP
  have hsupportCard : P.support.toFinset.card = P.length + 1 := by
    rw [List.toFinset_card_of_nodup hsupportNodup, P.length_support]
  refine ⟨u, v, P, hP, ?_⟩
  by_contra hk
  have hlen : P.length < k := Nat.lt_of_not_ge hk
  apply hsep P.support.toFinset A B ?_ ?_ hAB ?_ ?_ hnoEdge hAcard hBcard
  · rw [hsupportCard]
    omega
  · simpa using hparts
  · simpa using hAS
  · simpa using hBS

/-- If deleting any at most `k` vertices leaves a connected component with more than two thirds
of the original vertices, then there is a simple path of at least `k` edges. The connected-set
certificate in the hypothesis is a finite witness for such a component in the induced graph. -/
theorem exists_path_of_large_component_after_small_deletions {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hconn : G.Connected) (hm : 2 ≤ Fintype.card V)
    (k : ℕ)
    (hlarge : ∀ S : Finset V, S.card ≤ k →
      ∃ C : Finset V, C ⊆ Finset.univ \ S ∧
        (∀ x y : {v : V // v ∈ Finset.univ \ S}, x.val ∈ C → y.val ∈ C →
          (G.induce (↑(Finset.univ \ S) : Set V)).Reachable x y) ∧
        2 * Fintype.card V < 3 * C.card) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ k ≤ P.length := by
  classical
  obtain ⟨u, v, P, hP, A, B, hparts, hAB, hAS, hBS, hnoEdge, hAcard, hBcard⟩ :=
    exists_balanced_path_separator G hconn hm
  have hsupportCard : P.support.toFinset.card = P.length + 1 := by
    rw [List.toFinset_card_of_nodup (P.isPath_def.mp hP), P.length_support]
  refine ⟨u, v, P, hP, ?_⟩
  by_contra hk
  have hlen : P.length < k := Nat.lt_of_not_ge hk
  let S := P.support.toFinset
  have hpartsS : (A ∪ B) ∪ S = Finset.univ := by simpa [S] using hparts
  have hScard : S.card ≤ k := by dsimp [S]; rw [hsupportCard]; omega
  obtain ⟨C, hCsub, hCconn, hClarge⟩ := hlarge S hScard
  have hSides {x : V} (hx : x ∈ Finset.univ \ S) : x ∈ A ∨ x ∈ B := by
    have hxNotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hxParts : x ∈ (A ∪ B) ∪ S := by rw [hpartsS]; simp
    rcases Finset.mem_union.mp hxParts with hxAB | hxS
    · exact Finset.mem_union.mp hxAB
    · exact (hxNotS hxS).elim
  have hnoMix : ¬ ((∃ a ∈ C, a ∈ A) ∧ (∃ b ∈ C, b ∈ B)) := by
    intro hmix
    rcases hmix with ⟨⟨a, haC, haA⟩, ⟨b, hbC, hbB⟩⟩
    let U := Finset.univ \ S
    let H := G.induce (↑U : Set V)
    let x : U := ⟨a, hCsub haC⟩
    let y : U := ⟨b, hCsub hbC⟩
    obtain ⟨p, _⟩ := (hCconn x y haC hbC).exists_isPath
    have hbNotA : b ∉ A := by
      intro hbA
      exact (Finset.disjoint_left.mp hAB) hbA hbB
    let Aside : Set U := {z | z.val ∈ A}
    have hxAside : x ∈ Aside := by change x.val ∈ A; exact haA
    have hyNotAside : y ∉ Aside := by change y.val ∉ A; exact hbNotA
    obtain ⟨d, _, hdf, hds⟩ := p.exists_boundary_dart Aside hxAside hyNotAside
    change d.fst.val ∈ A at hdf
    change d.snd.val ∉ A at hds
    have hdB : d.snd.val ∈ B := by
      rcases hSides (x := d.snd.val) d.snd.property with hA | hB
      · exact (hds hA).elim
      · exact hB
    have hadj : G.Adj d.fst.val d.snd.val := by simpa [H] using d.adj
    exact hnoEdge d.fst.val hdf d.snd.val hdB hadj
  have hCside : C ⊆ A ∨ C ⊆ B := by
    by_cases hCA : C ⊆ A
    · exact Or.inl hCA
    · right
      obtain ⟨x, hxC, hxNotA⟩ := Finset.not_subset.mp hCA
      have hxB := (hSides (hCsub hxC)).resolve_left hxNotA
      intro y hyC
      rcases hSides (hCsub hyC) with hyA | hyB
      · exact (hnoMix ⟨⟨y, hyC, hyA⟩, ⟨x, hxC, hxB⟩⟩).elim
      · exact hyB
  rcases hCside with hCA | hCB
  · have hcard := Finset.card_le_card hCA
    omega
  · have hcard := Finset.card_le_card hCB
    omega

end PercLib.Combinatorics
