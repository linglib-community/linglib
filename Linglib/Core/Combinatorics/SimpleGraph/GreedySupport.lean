/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.SimpleGraph.Support
public import Linglib.Core.Combinatorics.SubmodularCover
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Supports built one edge at a time

A support of a finite family of vertex sets can be built from the graph with no edges by adding, at
each step, an edge that joins two components of as many of the induced subgraphs as possible, and
stopping when no edge joins any. We show that the graph this ends in is a support, and that it has
at most `1 + 1/2 + ⋯ + 1/n` times as many edges as the smallest support, where `n` bounds the number
of members of the family that contain any two given vertices.

The progress of a graph is measured by the sum, over the members of the family, of the rank of the
subgraph that each induces: its number of vertices less its number of components. An edge raises
the rank of an induced subgraph by one if it joins two of its components and otherwise leaves it as
it is. The more edges a graph has, the fewer components there are to join, so that the sum of ranks
is submodular and the bound is that of the greedy algorithm for submodular covers.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main definitions

* `SimpleGraph.ReachableIn`: two vertices are joined by a walk within a set.
* `SimpleGraph.rankOn`: the rank of an induced subgraph.
* `SimpleGraph.totalRank`: the sum of the ranks over a family.

## Main results

* `SimpleGraph.card_connectedComponent_sup_edge_of_not_reachable`: an edge between two components
  leaves one component fewer.
* `SimpleGraph.hasDiminishingReturns_totalRank`: the sum of ranks is submodular.
* `SimpleGraph.isSupport_of_totalRank_insert_le`: a graph to which no useful edge can be added is a
  support.
* `SimpleGraph.length_le_ncard_edgeSet_mul_harmonic`: the bound on the number of edges.

## Implementation notes

[angluin-aspnes-reyzin-2010] state that the number of edges is within a factor `O(log r)` of the
least for a family of `r` sets. The harmonic number is the factor in their proof, which they take
from [wolsey-1982], and `n` is the number of components that the first edge joins, so `n ≤ r`.

## References

* [angluin-aspnes-reyzin-2010]
* [wolsey-1982]
-/

public section

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {u v a b : V}

theorem reachable_sup_edge_iff : (G ⊔ edge a b).Reachable u v ↔
    G.Reachable u v ∨ G.Reachable u a ∧ G.Reachable b v ∨ G.Reachable u b ∧ G.Reachable a v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p⟩
    induction p with
    | nil => exact .inl .rfl
    | @cons u w v h p ih =>
      have h' : G.Reachable u w ∨ u = a ∧ w = b ∨ u = b ∧ w = a := by
        rcases h with h | h
        · exact .inl h.reachable
        · rw [edge_adj] at h; tauto
      rcases h' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.imp h.trans (Or.imp (.imp_left h.trans) (.imp_left h.trans))
      · rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact .inr (.inl ⟨.rfl, h⟩)
        · exact .inr (.inl ⟨.rfl, h'⟩)
        · exact .inl h'
      · rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact .inr (.inr ⟨.rfl, h⟩)
        · exact .inl h'
        · exact .inr (.inr ⟨.rfl, h'⟩)
  · have hab : (G ⊔ edge a b).Reachable a b := by
      by_cases h : a = b
      · exact h ▸ .rfl
      · exact Adj.reachable (.inr (by simp [edge_adj, h]))
    have hG : ∀ {x y}, G.Reachable x y → (G ⊔ edge a b).Reachable x y := .mono le_sup_left
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact hG h
    · exact (hG h).trans (hab.trans (hG h'))
    · exact (hG h).trans (hab.symm.trans (hG h'))

theorem card_connectedComponent_congr (h : G.Reachable = H.Reachable) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent :=
  Nat.card_congr (Quot.congrRight fun x y ↦ iff_of_eq (congrFun₂ h x y))

theorem card_connectedComponent_sup_edge_of_reachable (h : G.Reachable a b) :
    Nat.card (G ⊔ edge a b).ConnectedComponent = Nat.card G.ConnectedComponent :=
  card_connectedComponent_congr <| by
    ext u v
    rw [reachable_sup_edge_iff]
    exact ⟨fun h' ↦ h'.elim id (·.elim (fun h' ↦ h'.1.trans (h.trans h'.2))
      fun h' ↦ h'.1.trans (h.symm.trans h'.2)), .inl⟩

/-- An edge between two components leaves one component fewer. -/
theorem card_connectedComponent_sup_edge_of_not_reachable [Finite V] (h : ¬ G.Reachable a b) :
    Nat.card (G ⊔ edge a b).ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
  obtain ⟨F, hFG, hF, hr⟩ := G.exists_isAcyclic_reachable_eq_le
  have hn : ¬ F.Reachable a b := by rwa [hr]
  have h1 := hF.ncard_edgeSet_add_card_connectedComponent
  have h2 := (hF.sup_edge_of_not_reachable hn).ncard_edgeSet_add_card_connectedComponent
  have hab : a ≠ b := by rintro rfl; exact h .rfl
  have he : s(a, b) ∉ F.edgeSet := fun h' ↦ hn (Adj.reachable h')
  have h4 : (F ⊔ edge a b).edgeSet = insert s(a, b) F.edgeSet := by
    ext ⟨x, y⟩
    simp only [mem_edgeSet, sup_adj, edge_adj, Set.mem_insert_iff, Sym2.eq_iff]
    aesop
  rw [h4, Set.ncard_insert_of_notMem he] at h2
  have h3 : (F ⊔ edge a b).Reachable = (G ⊔ edge a b).Reachable := by
    ext u v; simp only [reachable_sup_edge_iff, hr]
  rw [card_connectedComponent_congr h3] at h2
  rw [card_connectedComponent_congr hr] at h1
  omega

/-! ### Reachability within a set -/
/-- `u` and `v` are in `s` and joined by a walk that stays in `s`. -/
@[expose] def ReachableIn (G : SimpleGraph V) (s : Set V) (u v : V) : Prop :=
  ∃ (hu : u ∈ s) (hv : v ∈ s), (G.induce s).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem ReachableIn.mono {s : Set V} (h : G ≤ H) (hG : G.ReachableIn s u v) :
    H.ReachableIn s u v :=
  let ⟨hu, hv, hr⟩ := hG
  ⟨hu, hv, hr.mono (comap_monotone _ h)⟩

theorem ReachableIn.symm {s : Set V} (h : G.ReachableIn s u v) : G.ReachableIn s v u :=
  let ⟨hu, hv, hr⟩ := h; ⟨hv, hu, hr.symm⟩

theorem ReachableIn.trans {w : V} {s : Set V} (h : G.ReachableIn s u v) (h' : G.ReachableIn s v w) :
    G.ReachableIn s u w :=
  let ⟨hu, _, hr⟩ := h; let ⟨_, hw, hr'⟩ := h'; ⟨hu, hw, hr.trans hr'⟩

theorem reachableIn_self {s : Set V} : G.ReachableIn s u u ↔ u ∈ s :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, .rfl⟩⟩

theorem induce_sup_edge {s : Set V} (ha : a ∈ s) (hb : b ∈ s) :
    (G ⊔ edge a b).induce s = G.induce s ⊔ edge ⟨a, ha⟩ ⟨b, hb⟩ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [edge_adj]

theorem induce_sup_edge_of_not_mem {s : Set V} (h : ¬ (a ∈ s ∧ b ∈ s)) :
    (G ⊔ edge a b).induce s = G.induce s := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [comap_adj, Function.Embedding.subtype_apply, sup_adj, edge_adj, or_iff_left_iff_imp]
  rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · exact absurd ⟨hu, hv⟩ h
  · exact absurd ⟨hv, hu⟩ h

theorem reachableIn_sup_edge_iff {s : Set V} (ha : a ∈ s) (hb : b ∈ s) :
    (G ⊔ edge a b).ReachableIn s u v ↔ G.ReachableIn s u v ∨
      G.ReachableIn s u a ∧ G.ReachableIn s b v ∨ G.ReachableIn s u b ∧ G.ReachableIn s a v := by
  simp only [ReachableIn, induce_sup_edge ha hb, reachable_sup_edge_iff]
  constructor
  · rintro ⟨hu, hv, h⟩
    exact h.imp (⟨hu, hv, ·⟩) (Or.imp (fun h ↦ ⟨⟨hu, ha, h.1⟩, hb, hv, h.2⟩)
      fun h ↦ ⟨⟨hu, hb, h.1⟩, ha, hv, h.2⟩)
  · rintro (⟨hu, hv, h⟩ | ⟨⟨hu, _, h⟩, _, hv, h'⟩ | ⟨⟨hu, _, h⟩, _, hv, h'⟩)
    exacts [⟨hu, hv, .inl h⟩, ⟨hu, hv, .inr (.inl ⟨h, h'⟩)⟩, ⟨hu, hv, .inr (.inr ⟨h, h'⟩)⟩]

/-! ### The rank of an induced subgraph -/

/-- The number of vertices of `s` less the number of connected components of the subgraph that `s`
induces, which is the number of edges of a spanning forest of that subgraph. -/
noncomputable def rankOn (G : SimpleGraph V) (s : Finset V) : ℕ :=
  s.card - Nat.card (G.induce (s : Set V)).ConnectedComponent

open Classical in
theorem rankOn_sup_edge (s : Finset V) : (G ⊔ edge a b).rankOn s =
    G.rankOn s + if a ∈ s ∧ b ∈ s ∧ ¬ G.ReachableIn s a b then 1 else 0 := by
  unfold rankOn
  by_cases h : a ∈ s ∧ b ∈ s
  · obtain ⟨ha, hb⟩ := h
    have ha' : a ∈ (s : Set V) := ha
    have hb' : b ∈ (s : Set V) := hb
    rw [induce_sup_edge ha' hb']
    by_cases hr : (G.induce (s : Set V)).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩
    · rw [card_connectedComponent_sup_edge_of_reachable hr,
        ite_eq_right fun h ↦ h.2.2 ⟨ha', hb', hr⟩]
      rfl
    · have h1 := card_connectedComponent_sup_edge_of_not_reachable hr
      have h2 : Nat.card (G.induce (s : Set V)).ConnectedComponent ≤ s.card := by
        simpa using Nat.card_le_card_of_surjective
          (f := (G.induce (s : Set V)).connectedComponentMk) Quot.mk_surjective
      rw [ite_eq_left ⟨ha, hb, fun h ↦ hr h.2.2⟩]
      omega
  · rw [induce_sup_edge_of_not_mem h, ite_eq_right (by tauto)]; rfl

theorem rankOn_le (G : SimpleGraph V) (s : Finset V) : G.rankOn s ≤ s.card := Nat.sub_le _ _

theorem rankOn_le_of_connected {s : Finset V} (hH : (H.induce (s : Set V)).Connected) :
    G.rankOn s ≤ H.rankOn s := by
  have := hH.nonempty
  have : 0 < Nat.card (G.induce (s : Set V)).ConnectedComponent := by
    have : Nonempty (G.induce (s : Set V)).ConnectedComponent := this.map (connectedComponentMk _)
    exact Nat.card_pos
  have h := card_connectedComponent_eq_one_iff.2 hH
  unfold rankOn; omega

/-- The sum over the members of `A` of the rank of the subgraph induced by each in the graph with
edges `E`. -/
@[expose] noncomputable def totalRank (A : List (Finset V)) (E : Finset (Sym2 V)) : ℕ :=
  (A.map (fromEdgeSet (E : Set (Sym2 V))).rankOn).sum

variable [DecidableEq V]

theorem fromEdgeSet_insert_mk (E : Finset (Sym2 V)) (a b : V) :
    fromEdgeSet (↑(insert s(a, b) E) : Set (Sym2 V)) = fromEdgeSet ↑E ⊔ edge a b := by
  ext u v
  simp only [fromEdgeSet_adj, Finset.coe_insert, Set.mem_insert_iff, sup_adj, edge_adj,
    Sym2.eq_iff]
  tauto

open Classical in
theorem totalRank_insert (A : List (Finset V)) (E : Finset (Sym2 V)) (a b : V) :
    totalRank A (insert s(a, b) E) = totalRank A E +
      A.countP fun s : Finset V ↦
        a ∈ s ∧ b ∈ s ∧ ¬ (fromEdgeSet (E : Set (Sym2 V))).ReachableIn s a b := by
  unfold totalRank
  rw [fromEdgeSet_insert_mk]
  induction A with
  | nil => simp
  | cons s A ih =>
    simp only [List.map_cons, List.sum_cons, ih, rankOn_sup_edge, List.countP_cons,
      decide_eq_true_eq]
    split_ifs <;> omega

/-- An edge added to a graph joins components of at least as many members of the family as it does
when added to a larger graph. -/
theorem hasDiminishingReturns_totalRank (A : List (Finset V)) :
    Finset.HasDiminishingReturns (totalRank A) := by
  classical
  rintro S T hST ⟨a, b⟩
  change totalRank A (insert s(a, b) T) + _ ≤ totalRank A (insert s(a, b) S) + _
  rw [totalRank_insert, totalRank_insert]
  have : (A.countP fun s : Finset V ↦ a ∈ s ∧ b ∈ s ∧
      ¬ (fromEdgeSet (T : Set (Sym2 V))).ReachableIn s a b) ≤
      A.countP fun s : Finset V ↦ a ∈ s ∧ b ∈ s ∧
      ¬ (fromEdgeSet (S : Set (Sym2 V))).ReachableIn s a b := by
    refine List.countP_mono_left fun s _ h ↦ ?_
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨h.1, h.2.1, fun h' ↦ h.2.2 (h'.mono (fromEdgeSet_mono (Finset.coe_subset.2 hST)))⟩
  omega

omit [DecidableEq V] in
theorem totalRank_le_sum_card (A : List (Finset V)) (E : Finset (Sym2 V)) :
    totalRank A E ≤ (A.map Finset.card).sum :=
  List.sum_le_sum fun s _ ↦ rankOn_le _ s

/-- A graph to which no edge can be added that raises the total rank is a support. -/
theorem isSupport_of_totalRank_insert_le {A : List (Finset V)} {E : Finset (Sym2 V)}
    (hA : ∀ s ∈ A, s.Nonempty) (h : ∀ a b, totalRank A (insert s(a, b) E) ≤ totalRank A E) :
    (fromEdgeSet (E : Set (Sym2 V))).IsSupport ((↑) '' {s | s ∈ A}) := by
  classical
  rintro _ ⟨s, hs, rfl⟩
  have := (hA s hs).coe_sort
  refine ⟨fun a b ↦ ?_⟩
  have h0 := h a b
  rw [totalRank_insert, add_le_iff_nonpos_right, Nat.le_zero, List.countP_eq_zero] at h0
  by_contra hr
  exact h0 s hs (decide_eq_true ⟨a.2, b.2, fun hr' ↦ hr hr'.2.2⟩)

/-- A greedy sequence of edges has at most `harmonic n` times as many edges as any support, where
no two vertices lie together in more than `n` members of the family. -/
theorem length_le_ncard_edgeSet_mul_harmonic [Finite V] {A : List (Finset V)} {l : List (Sym2 V)}
    (hl : Finset.IsGreedy (totalRank A) ∅ l) (hH : H.IsSupport ((↑) '' {s | s ∈ A})) {n : ℕ}
    (hn : ∀ a b, a ≠ b → A.countP (fun s ↦ a ∈ s ∧ b ∈ s) ≤ n) :
    (l.length : ℚ) ≤ H.edgeSet.ncard * harmonic n := by
  classical
  set T := H.edgeSet.toFinite.toFinset with hT
  have hTH : fromEdgeSet (T : Set (Sym2 V)) = H := by simp [hT]
  rw [Set.ncard_eq_toFinset_card _ H.edgeSet.toFinite]
  refine hl.length_le (T := T)
    (hasDiminishingReturns_totalRank A) (fun U ↦ List.sum_le_sum fun s hs ↦
      rankOn_le_of_connected (hTH ▸ hH _ ⟨s, hs, rfl⟩)) (Sym2.ind fun a b ↦ by
        rw [totalRank_insert]
        refine Nat.add_le_add_left ?_ _
        by_cases hab : a = b
        · subst hab
          rw [List.countP_eq_zero.2 fun s _ h ↦ ?_]
          · exact Nat.zero_le _
          · simp only [decide_eq_true_eq] at h
            exact h.2.2 (reachableIn_self.2 h.1)
        · refine le_trans (List.countP_mono_left fun s _ h ↦ ?_) (hn a b hab)
          simp only [decide_eq_true_eq] at h ⊢
          exact ⟨h.1, h.2.1⟩)

end SimpleGraph
