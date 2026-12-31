/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Linglib.Core.Order.OrdConnected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Order.Bounds.Defs

/-!
# Supports of a family of vertex sets

A support of a hypergraph is a graph on its vertices in which every hyperedge induces a connected
subgraph. We define when a graph `G` on `V` is a support of a family `A : Set (Set V)`, the
hyperedges, and study which edges the family requires.

A graph with more edges than a support is a support, and the complete graph is one when no member
of the family is empty. Two distinct vertices are adjacent in every support exactly when the pair of
them is a member of the family: when it is not, the complete graph without that edge is a support. A
support is therefore the least one exactly when each of its edges is a member. The Hasse diagram of
a locally finite linear order is a support of the families of nonempty intervals, and the least
support of those that contain every pair `{a, b}` with `a ⋖ b`. It is a support of the fibres of a
map exactly when the map is contiguous.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main definitions

* `SimpleGraph.IsSupport`: every member of a family of vertex sets induces a connected graph.

## Main results

* `SimpleGraph.forall_isSupport_adj_iff`: the edges that every support has are the pairs in the
  family.
* `SimpleGraph.isLeast_isSupport_iff`: a support is the least one exactly when its edges are in the
  family.
* `SimpleGraph.isLeast_isSupport_image_edgeSet`: a graph is the least support of its edges.
* `SimpleGraph.isLeast_isSupport_hasse_iff`: the families whose least support is the Hasse diagram
  of a linear order.
* `SimpleGraph.isSupport_hasse_range_preimage_iff`: the maps whose fibres the Hasse diagram of a
  linear order supports are the contiguous ones.

## Implementation notes

The family is a set of sets and not a `Hypergraph`, whose vertex set would play no part: the
vertices are the type. The support of a graph in the sense of `SimpleGraph.support`, the vertices that have a
neighbour, is unrelated.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {A B : Set (Set V)} {a b : V}

/-- A graph is a support of a family of vertex sets when every member of the family induces a
connected graph. -/
@[expose] def IsSupport (G : SimpleGraph V) (A : Set (Set V)) : Prop :=
  ∀ s ∈ A, (G.induce s).Connected

theorem IsSupport.mono (hGH : G ≤ H) (h : G.IsSupport A) : H.IsSupport A :=
  fun s hs ↦ (h s hs).mono fun _ _ hab ↦ hGH hab

theorem IsSupport.anti (hBA : B ⊆ A) (h : G.IsSupport A) : G.IsSupport B :=
  fun s hs ↦ h s (hBA hs)

theorem IsSupport.nonempty (h : G.IsSupport A) {s : Set V} (hs : s ∈ A) : s.Nonempty :=
  Set.nonempty_coe_sort.1 (h s hs).nonempty

@[simp]
theorem isSupport_top : (⊤ : SimpleGraph V).IsSupport A ↔ ∀ s ∈ A, s.Nonempty := by
  refine ⟨fun h _ ↦ h.nonempty, fun h s hs ↦ ?_⟩
  have := (h s hs).coe_sort
  rw [induce_top]
  exact connected_top

theorem IsSupport.adj (h : G.IsSupport A) (hab : a ≠ b) (hA : {a, b} ∈ A) : G.Adj a b :=
  (induce_pair_connected_iff hab).1 (h _ hA)

/-- The complete graph without one edge induces a connected graph on every nonempty set but the two
ends of the edge. -/
theorem induce_top_deleteEdges_connected {s : Set V} (hs : s.Nonempty) (hab : s ≠ {a, b}) :
    (((⊤ : SimpleGraph V).deleteEdges {s(a, b)}).induce s).Connected := by
  have := hs.coe_sort
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · exact hxy ▸ .rfl
  have hne : (x : V) ≠ y := Subtype.coe_injective.ne hxy
  by_cases he : s((x : V), (y : V)) = s(a, b)
  · obtain ⟨c, hc, hcx, hcy⟩ : ∃ c ∈ s, c ≠ x ∧ c ≠ y := by
      by_contra! hc
      refine hab (.trans (Set.Subset.antisymm (fun z hz ↦ ?_) ?_)
        (show ({(x : V), (y : V)} : Set V) = {a, b} from ?_))
      · exact or_iff_not_imp_left.2 (hc z hz)
      · exact Set.insert_subset x.2 (Set.singleton_subset_iff.2 y.2)
      · rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, Set.pair_comm]
    refine (Adj.reachable (v := ⟨c, hc⟩) ?_).trans (Adj.reachable ?_) <;>
      simp [← he, hcx, hcy, hcx.symm]
  · exact Adj.reachable (by simpa [hne] using he)

/-- Two distinct vertices are adjacent in every support of a family exactly when the pair of them is
a member of the family. -/
theorem forall_isSupport_adj_iff (hA : ∀ s ∈ A, s.Nonempty) (hab : a ≠ b) :
    (∀ G : SimpleGraph V, G.IsSupport A → G.Adj a b) ↔ {a, b} ∈ A := by
  refine ⟨fun h ↦ by_contra fun hn ↦ ?_, fun h G hG ↦ hG.adj hab h⟩
  simpa using h _ fun s hs ↦
    induce_top_deleteEdges_connected (hA s hs) (ne_of_mem_of_not_mem hs hn)

/-- A support of a family is the least one exactly when each of its edges is a member of the
family. -/
theorem isLeast_isSupport_iff : IsLeast {H : SimpleGraph V | H.IsSupport A} G ↔
    G.IsSupport A ∧ ∀ ⦃a b⦄, G.Adj a b → {a, b} ∈ A :=
  and_congr_right fun h ↦
    ⟨fun hl _ _ hab ↦ (forall_isSupport_adj_iff (fun _ ↦ h.nonempty) hab.ne).1
      fun _ hH ↦ hl hH hab, fun hp _ hH _ _ hab ↦ hH.adj hab.ne (hp hab)⟩

/-- A graph is the least support of the family of its edges. -/
theorem isLeast_isSupport_image_edgeSet (G : SimpleGraph V) :
    IsLeast {H : SimpleGraph V | H.IsSupport ((↑) '' G.edgeSet : Set (Set V))} G := by
  refine isLeast_isSupport_iff.2 ⟨?_, fun a b h ↦ ⟨s(a, b), h, Sym2.coe_mk⟩⟩
  rintro _ ⟨⟨a, b⟩, h, rfl⟩
  have h : G.Adj a b := h
  exact Sym2.coe_mk (α := V) ▸ (induce_pair_connected_iff h.ne).2 h

section Hasse

variable {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] {A : Set (Set α)}

theorem isSupport_hasse_iff : (hasse α).IsSupport A ↔ ∀ s ∈ A, s.Nonempty ∧ s.OrdConnected :=
  forall₂_congr fun _ _ ↦ induce_hasse_connected_iff_of_linearOrder

/-- The Hasse diagram of a linear order is the least support of a family exactly when the members
are nonempty intervals and every covering pair is one of them. -/
theorem isLeast_isSupport_hasse_iff : IsLeast {G : SimpleGraph α | G.IsSupport A} (hasse α) ↔
    (∀ s ∈ A, s.Nonempty ∧ s.OrdConnected) ∧ ∀ ⦃a b : α⦄, a ⋖ b → {a, b} ∈ A := by
  rw [isLeast_isSupport_iff, isSupport_hasse_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b hab ↦ h (hasse_adj.2 (.inl hab)), fun h a b hab ↦ ?_⟩
  exact (hasse_adj.1 hab).elim (h ·) fun hba ↦ Set.pair_comm b a ▸ h hba

/-- The Hasse diagram of a linear order is a support of the fibres of a map exactly when the map is
contiguous. -/
theorem isSupport_hasse_range_preimage_iff {F : Type*} {p : α → F} :
    (hasse α).IsSupport (Set.range fun a ↦ p ⁻¹' {p a}) ↔ IsContiguous p := by
  rw [isSupport_hasse_iff, Set.forall_mem_range, isContiguous_iff_ordConnected_preimage_apply]
  exact forall_congr' fun a ↦ and_iff_right ⟨a, rfl⟩

end Hasse

end SimpleGraph
