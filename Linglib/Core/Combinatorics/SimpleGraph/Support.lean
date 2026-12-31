/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Linglib.Core.Order.OrdConnected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Minimal

/-!
# Supports of a family of vertex sets

A support of a hypergraph is a graph on its vertices in which every hyperedge induces a connected
subgraph. We define when a graph `G` on `V` is a support of a family `A : Set (Set V)`, the
hyperedges, and study which edges the family requires.

A graph with more edges than a support is a support, so the supports are an upper set in the lattice
of graphs, and the complete graph is one when no member of the family is empty. Two distinct
vertices are adjacent in every support exactly when the pair of them is a member of the family: when
it is not, the complete graph without that edge is a support. The infimum of the supports is
therefore the graph whose edges are the pairs in the family, and there is a least support exactly
when this graph is one.

On finitely many vertices every support contains a minimal one, a support that stops being one when
any edge is deleted. A family may have several. For example, the minimal supports of the family
whose only member is the set of all vertices are the trees. The Hasse diagram of
a locally finite linear order is a support of the families of nonempty intervals, and the least
support of those that contain every pair `{a, b}` with `a ⋖ b`. It is a support of the fibres of a
map exactly when the map is contiguous.

A member of the family may be known only in part, by the vertices it is known to contain and those
it is known to lack. A graph is a partial support when some way of completing each member makes it
connected. Such a graph can cease to be one as more becomes known, and one that is not never
becomes one.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main definitions

* `SimpleGraph.IsSupport`: every member of a family of vertex sets induces a connected graph.
* `SimpleGraph.IsPartialSupport`: every member of a family of partially known vertex sets can be
  completed to one that induces a connected graph.

## Main results

* `SimpleGraph.forall_isSupport_adj_iff`: the edges that every support has are the pairs in the
  family.
* `SimpleGraph.sInf_setOf_isSupport`: the infimum of the supports.
* `SimpleGraph.exists_isLeast_isSupport_iff`: when there is a least support.
* `SimpleGraph.minimal_isSupport_iff`: a support is minimal exactly when no edge can be deleted.
* `SimpleGraph.minimal_isSupport_singleton_univ_iff`: the minimal supports of the set of all
  vertices are the trees.
* `SimpleGraph.isLeast_isSupport_iff`: a support is the least one exactly when its edges are in the
  family.
* `SimpleGraph.isLeast_isSupport_image_edgeSet`: a graph is the least support of its edges.
* `SimpleGraph.isLeast_isSupport_hasse_iff`: the families whose least support is the Hasse diagram
  of a linear order.
* `SimpleGraph.exists_mem_Icc_induce_connected_iff`: when a partially known set can be completed.
* `SimpleGraph.exists_mem_Icc_compl_induce_connected_iff`: it can when the vertices it is known to
  lack separate no two that it is known to contain.
* `SimpleGraph.forall_isPartialSupport_adj_iff`: the edges that every partial support has.
* `SimpleGraph.isSupport_hasse_range_preimage_iff`: the maps whose fibres the Hasse diagram of a
  linear order supports are the contiguous ones.

## Implementation notes

The family is a set of sets and not a `Hypergraph`, whose vertex set would play no part: the
vertices are the type. The support of a graph in the sense of `SimpleGraph.support`, the vertices
that have a neighbour, is unrelated.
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

theorem isUpperSet_setOf_isSupport : IsUpperSet {G : SimpleGraph V | G.IsSupport A} :=
  fun _ _ hGH hG ↦ hG.mono hGH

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

/-- The infimum of the supports of a family is the graph whose edges are the pairs in it. -/
theorem sInf_setOf_isSupport (hA : ∀ s ∈ A, s.Nonempty) :
    sInf {G : SimpleGraph V | G.IsSupport A} = fromEdgeSet {e | (e : Set V) ∈ A} := by
  ext a b
  rw [sInf_adj, fromEdgeSet_adj]
  exact and_congr_left fun hab ↦ by simpa using forall_isSupport_adj_iff hA hab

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

/-- A family has a least support exactly when the graph whose edges are the pairs in it is a
support. -/
theorem exists_isLeast_isSupport_iff : (∃ G : SimpleGraph V, IsLeast {G | G.IsSupport A} G) ↔
    (fromEdgeSet {e : Sym2 V | (e : Set V) ∈ A}).IsSupport A := by
  refine ⟨fun ⟨G, hG⟩ ↦ ?_, fun h ↦ ⟨_, isLeast_isSupport_iff.2 ⟨h, fun a b hab ↦ ?_⟩⟩⟩
  · rw [← sInf_setOf_isSupport fun _ ↦ hG.1.nonempty, hG.isGLB.sInf_eq]
    exact hG.1
  · simpa using ((fromEdgeSet_adj _).1 hab).1

theorem isLeast_isSupport_edge_sup_edge {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) :
    IsLeast {G : SimpleGraph V | G.IsSupport {{a, b}, {b, c}}} (edge a b ⊔ edge b c) := by
  refine isLeast_isSupport_iff.2 ⟨?_, fun x y h ↦ ?_⟩
  · simp [IsSupport, induce_pair_connected_iff, hab, hbc, edge_adj]
  · simp only [sup_adj, edge_adj] at h
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := h <;>
      simp [Set.pair_comm]

/-! ### Minimal supports -/

/-- On finitely many vertices every support contains a minimal one. -/
theorem IsSupport.exists_minimal_le [Finite V] (h : G.IsSupport A) :
    ∃ H ≤ G, Minimal (IsSupport · A) H :=
  exists_minimal_le_of_wellFoundedLT (IsSupport · A) G h

/-- A support is minimal exactly when deleting any of its edges leaves no support. -/
theorem minimal_isSupport_iff : Minimal (IsSupport · A) G ↔
    G.IsSupport A ∧ ∀ e ∈ G.edgeSet, ¬ (G.deleteEdges {e}).IsSupport A := by
  refine ⟨fun h ↦ ⟨h.prop, fun e he hs ↦ ?_⟩, fun ⟨h, hd⟩ ↦ ⟨h, fun H hH hle a b hab ↦ ?_⟩⟩
  · simpa using edgeSet_mono (h.le_of_le hs (deleteEdges_le _)) he
  · by_contra hn
    refine hd s(a, b) hab (hH.mono fun x y hxy ↦ deleteEdges_adj.2 ⟨hle hxy, fun he ↦ hn ?_⟩)
    rw [← mem_edgeSet, ← Set.mem_singleton_iff.1 he]
    exact hxy

theorem isSupport_singleton_univ : G.IsSupport {Set.univ} ↔ G.Connected := by
  simpa [IsSupport] using (induceUnivIso G).connected_iff

/-- The minimal supports of the family whose only member is the set of all vertices are the
trees. -/
theorem minimal_isSupport_singleton_univ_iff : Minimal (IsSupport · {Set.univ}) G ↔ G.IsTree := by
  simp only [isSupport_singleton_univ, isTree_iff_minimal_connected]

/-! ### Partially known families -/

/-- Some set between `s` and `t` induces a connected graph exactly when one connected component of
the graph on `t` contains `s`. -/
theorem exists_mem_Icc_induce_connected_iff {s t : Set V} :
    (∃ u ∈ Set.Icc s t, (G.induce u).Connected) ↔
      ∃ C : (G.induce t).ConnectedComponent, s ⊆ (↑) '' C.supp := by
  refine ⟨fun ⟨u, ⟨hsu, hut⟩, hu⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨_, ⟨hC, Subtype.coe_image_subset t _⟩, ?_⟩⟩
  · obtain ⟨v, hv⟩ := hu.nonempty
    exact ⟨connectedComponentMk _ ⟨v, hut hv⟩, fun a ha ↦ ⟨⟨a, hut (hsu ha)⟩,
      ConnectedComponent.sound ((hu.preconnected ⟨a, hsu ha⟩ ⟨v, hv⟩).map
        (induceHomOfLE G hut).toHom), rfl⟩⟩
  · let f : (G.induce t).induce C.supp →g G.induce ((↑) '' C.supp : Set V) :=
      ⟨fun x ↦ ⟨x, x, x.2, rfl⟩, fun h ↦ h⟩
    exact C.connected_toSimpleGraph.map f fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

/-- Some set that contains `s` and misses `t` induces a connected graph exactly when removing `t`
separates no two elements of `s`. -/
theorem exists_mem_Icc_compl_induce_connected_iff {s t : Set V} (hs : s.Nonempty)
    (hst : s ⊆ tᶜ) : (∃ u ∈ Set.Icc s tᶜ, (G.induce u).Connected) ↔
      ∀ a (ha : a ∈ s) b (hb : b ∈ s), (G.induce tᶜ).Reachable ⟨a, hst ha⟩ ⟨b, hst hb⟩ := by
  rw [exists_mem_Icc_induce_connected_iff]
  refine ⟨fun ⟨C, hC⟩ a ha b hb ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨⟨_, _⟩, hx, rfl⟩ := hC ha
    obtain ⟨⟨_, _⟩, hy, rfl⟩ := hC hb
    exact ConnectedComponent.exact (hx.trans hy.symm)
  · obtain ⟨a, ha⟩ := hs
    exact ⟨connectedComponentMk _ ⟨a, hst ha⟩, fun b hb ↦
      ⟨⟨b, hst hb⟩, ConnectedComponent.sound (h b hb a ha), rfl⟩⟩

variable {P Q : Set (Set (Set V))}

/-- A graph is a partial support of a family of partially known vertex sets when it induces a
connected graph on some candidate for each. A partially known set is given by its candidates, for
example those in `Set.Icc s tᶜ` when it is known to contain `s` and to be disjoint from `t`. -/
@[expose] def IsPartialSupport (G : SimpleGraph V) (P : Set (Set (Set V))) : Prop :=
  ∀ c ∈ P, ∃ s ∈ c, (G.induce s).Connected

theorem IsPartialSupport.mono (hGH : G ≤ H) (h : G.IsPartialSupport P) : H.IsPartialSupport P :=
  fun c hc ↦ (h c hc).imp fun _ hs ↦ ⟨hs.1, hs.2.mono fun _ _ hab ↦ hGH hab⟩

/-- A partial support remains one when less is known, that is, when members are dropped or
candidates added. A graph that is not a partial support is therefore none when more is known. -/
theorem IsPartialSupport.anti (hPQ : ∀ c ∈ P, ∃ d ∈ Q, d ⊆ c) (h : G.IsPartialSupport Q) :
    G.IsPartialSupport P := fun c hc ↦
  let ⟨d, hd, hdc⟩ := hPQ c hc
  (h d hd).imp fun _ hs ↦ ⟨hdc hs.1, hs.2⟩

/-- On fully known sets the partial supports are the supports. -/
@[simp]
theorem isPartialSupport_image_singleton :
    G.IsPartialSupport ((fun s ↦ {s}) '' A) ↔ G.IsSupport A := by
  simp [IsPartialSupport, IsSupport]

/-- A connected graph is a partial support of every family that rules no vertex out. -/
theorem Connected.isPartialSupport (hG : G.Connected) (hP : ∀ c ∈ P, Set.univ ∈ c) :
    G.IsPartialSupport P :=
  fun c hc ↦ ⟨_, hP c hc, isSupport_singleton_univ.2 hG _ rfl⟩

/-- Two distinct vertices are adjacent in every partial support exactly when the pair of them is the
only nonempty candidate for some member of the family. -/
theorem forall_isPartialSupport_adj_iff (hab : a ≠ b) :
    (∀ G : SimpleGraph V, G.IsPartialSupport P → G.Adj a b) ↔
      ∃ c ∈ P, ∀ s ∈ c, s.Nonempty → s = {a, b} := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, h⟩ G hG ↦ ?_⟩
  · by_contra! hn
    simpa using h _ fun c hc ↦ (hn c hc).imp fun s hs ↦
      ⟨hs.1, induce_top_deleteEdges_connected hs.2.1 hs.2.2⟩
  · obtain ⟨s, hs, hG⟩ := hG c hc
    exact (induce_pair_connected_iff hab).1 (h s hs (Set.nonempty_coe_sort.1 hG.nonempty) ▸ hG)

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
