/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Order.SuccPred.Relation
public import Linglib.Core.Order.ForestOrder

/-!
# Vertex sets that induce a connected graph

For a graph `G` on `V` and a set `s : Set V` we study when `(G.induce s).Connected`. The sets
with this property determine `G`, since two distinct vertices induce a connected graph exactly
when they are adjacent.

Under the Hasse diagram of a forest, an order whose elements each have at most one predecessor,
they are the nonempty sets that are order-connected and codirected: with any two elements they
contain everything between them and an element below both. When `<` is well-founded, such a set has
a least element, its root. The Hasse diagram of a forest has no cycle, and that of a forest with a
least element is a tree. In a linear order every set is codirected, and the sets that induce a
connected graph are the nonempty intervals.

`[UPSTREAM]` candidates for `Mathlib/Combinatorics/SimpleGraph/Connectivity/Subgraph.lean` and
`Mathlib/Combinatorics/SimpleGraph/Hasse.lean`.

## Main results

* `SimpleGraph.exists_adj_of_induce_preconnected`: a set that induces a preconnected graph and
  meets both `t` and its complement has an edge from `t` to the complement.
* `SimpleGraph.inter_nonempty_of_induce_preconnected`: if every edge out of `t` ends in `c`, such a
  set meets `c`.
* `SimpleGraph.forall_induce_connected_inter_nonempty_iff`: every set that induces a connected graph
  and contains `a` and `b` meets `c` exactly when removing `c` separates `a` from `b`.
* `SimpleGraph.exists_adj_mem_of_induce_preconnected`: in a set with more than one
  element that induces a preconnected graph, every vertex has a neighbour in the set.
* `SimpleGraph.induce_pair_connected_iff`: two distinct vertices induce a connected graph exactly
  when they are adjacent.
* `SimpleGraph.induce_triple_connected_of_adj`: three vertices on a path induce a connected graph.
* `SimpleGraph.induce_hasse_connected_iff`: under the Hasse diagram of a forest, the sets that
  induce a connected graph are the nonempty, order-connected, codirected sets.
* `SimpleGraph.induce_hasse_connected_iff_exists_isLeast`: when `<` is well-founded, they are the
  order-connected sets with a least element.
* `SimpleGraph.isTree_hasse`: the Hasse diagram of a forest with a least element is a tree.
* `SimpleGraph.induce_hasse_connected_iff_of_linearOrder`: under the Hasse diagram of a locally
  finite linear order, they are the nonempty intervals.

## Implementation notes

A forest is given as in `Mathlib/Order/SuccPred/Tree.lean`, by a `PredOrder` whose predecessor is
archimedean. That half of the characterization which reads the order off the graph holds in any
`IsForestOrder`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s : Set V}

/-- A preconnected graph has an edge from any set that is neither empty nor everything to its
complement. -/
theorem Preconnected.exists_adj_of_mem_of_notMem (hG : G.Preconnected) {t : Set V} {u w : V}
    (hu : u ∈ t) (hw : w ∉ t) : ∃ a ∈ t, ∃ b ∉ t, G.Adj a b := by
  obtain ⟨p⟩ := hG u w
  obtain ⟨d, -, hd, hd'⟩ := p.exists_boundary_dart t hu hw
  exact ⟨d.fst, hd, d.snd, hd', d.adj⟩

/-- A set that induces a preconnected graph and meets both `t` and its complement has an edge
from `t` to the complement. -/
theorem exists_adj_of_induce_preconnected (hs : (G.induce s).Preconnected) {t : Set V} {u w : V}
    (hu : u ∈ s) (hut : u ∈ t) (hw : w ∈ s) (hwt : w ∉ t) :
    ∃ a ∈ s, ∃ b ∈ s, a ∈ t ∧ b ∉ t ∧ G.Adj a b := by
  obtain ⟨a, ha, b, hb, hab⟩ :=
    hs.exists_adj_of_mem_of_notMem (t := Subtype.val ⁻¹' t) (u := ⟨u, hu⟩) (w := ⟨w, hw⟩) hut hwt
  exact ⟨a, a.2, b, b.2, ha, hb, hab⟩

/-- If every edge out of `t` ends in `c`, a set that induces a preconnected graph and meets both `t`
and its complement meets `c`. -/
theorem inter_nonempty_of_induce_preconnected (hs : (G.induce s).Preconnected) {t c : Set V}
    {u w : V} (hu : u ∈ s) (hut : u ∈ t) (hw : w ∈ s) (hwt : w ∉ t)
    (h : ∀ a ∈ t, ∀ b ∉ t, G.Adj a b → b ∈ c) : (s ∩ c).Nonempty :=
  let ⟨a, _, b, hb, ha, hbt, hab⟩ := exists_adj_of_induce_preconnected hs hu hut hw hwt
  ⟨b, hb, h a ha b hbt hab⟩

/-- Every set that induces a connected graph and contains `a` and `b` meets `c` exactly when
removing `c` separates `a` from `b`. -/
theorem forall_induce_connected_inter_nonempty_iff {c : Set V} {a b : V} (ha : a ∉ c) (hb : b ∉ c) :
    (∀ s, (G.induce s).Connected → a ∈ s → b ∈ s → (s ∩ c).Nonempty) ↔
      ¬ (G.induce cᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine ⟨fun h ⟨p⟩ ↦ ?_, fun h s hs has hbs ↦ ?_⟩
  · let q := p.map (Embedding.induce cᶜ).toHom
    obtain ⟨x, hx, hxc⟩ := h _ q.connected_induce_support q.start_mem_support q.end_mem_support
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (Walk.support_map _ p ▸ hx)
    exact y.2 hxc
  · by_contra hn
    have hsub : s ⊆ cᶜ := fun x hx hxc ↦ hn ⟨x, hx, hxc⟩
    exact h ((hs.preconnected ⟨a, has⟩ ⟨b, hbs⟩).map (induceHomOfLE G hsub).toHom)

/-- In a set with more than one element that induces a preconnected graph, every vertex has a
neighbour in the set. -/
theorem exists_adj_mem_of_induce_preconnected (hs : (G.induce s).Preconnected)
    (hs' : s.Nontrivial) {u : V} (hu : u ∈ s) : ∃ v ∈ s, G.Adj u v := by
  have := hs'.coe_sort
  obtain ⟨v, h⟩ := hs.exists_adj_of_nontrivial ⟨u, hu⟩
  exact ⟨v, v.2, h⟩

/-- A set with more than one element that induces a preconnected graph contains, with a vertex
whose only neighbour is `v`, the vertex `v`. -/
theorem mem_of_induce_preconnected_of_forall_adj_eq (hs : (G.induce s).Preconnected)
    (hs' : s.Nontrivial) {u v : V} (hu : u ∈ s) (h : ∀ w, G.Adj u w → w = v) : v ∈ s := by
  obtain ⟨w, hw, huw⟩ := exists_adj_mem_of_induce_preconnected hs hs' hu
  exact h w huw ▸ hw

/-- Two distinct vertices induce a connected graph exactly when they are adjacent. -/
theorem induce_pair_connected_iff {u v : V} (h : u ≠ v) :
    (G.induce {u, v}).Connected ↔ G.Adj u v := by
  refine ⟨fun hc ↦ ?_, induce_pair_connected_of_adj⟩
  obtain ⟨a, -, b, hb, rfl, hba, hab⟩ := exists_adj_of_induce_preconnected hc.preconnected
    (t := {u}) (Set.mem_insert _ _) rfl (by simp) h.symm
  exact hb.resolve_left hba ▸ hab

/-- Three vertices on a path induce a connected graph. -/
theorem induce_triple_connected_of_adj {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) :
    (G.induce {u, v, w}).Connected := by
  have := induce_union_connected (induce_pair_connected_of_adj huv).preconnected
    (induce_pair_connected_of_adj hvw).preconnected ⟨v, by simp⟩
  rwa [Set.insert_union, Set.singleton_union, Set.insert_eq_of_mem (Set.mem_insert v _)] at this

/-! ### Hasse diagrams -/

section Hasse

variable {α : Type*} {s : Set α}

/-- On an order-connected set the Hasse diagram of the order induces the Hasse diagram of the
set. -/
theorem induce_hasse_of_ordConnected [Preorder α] (hs : s.OrdConnected) :
    (hasse α).induce s = hasse s := by
  ext a b
  have key (a b : s) : (a : α) ⋖ b ↔ a ⋖ b :=
    Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ s)) (by simpa using hs)
  simp [hasse_adj, key]

/-- In a forest, two vertices joined by a path of the Hasse diagram inside `s` have a common lower
bound in `s` from which `s` contains the interval up to each of them. -/
theorem Reachable.exists_Icc_subset [PartialOrder α] [IsForestOrder α] {x y : s}
    (h : ((hasse α).induce s).Reachable x y) :
    ∃ m ∈ s, m ≤ x ∧ m ≤ y ∧ Set.Icc m ↑x ⊆ s ∧ Set.Icc m ↑y ⊆ s := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨x, x.2, le_rfl, le_rfl, by simp, by simp⟩
  | @tail y z _ hyz ih =>
    obtain ⟨m, hm, hmx, hmy, hx, hy⟩ := ih
    obtain hyz | hzy : (y : α) ⋖ z ∨ (z : α) ⋖ y := hyz
    · refine ⟨m, hm, hmx, hmy.trans hyz.le, hx, fun c hc ↦ ?_⟩
      obtain h | h := hc.2.eq_or_lt
      · exact h ▸ z.2
      · exact hy ⟨hc.1, IsForestOrder.le_of_lt_of_covBy hyz h⟩
    · obtain rfl | h := hmy.eq_or_lt
      · refine ⟨z, z.2, hzy.le.trans hmx, le_rfl, fun c hc ↦ ?_, by simp⟩
        obtain h | h := IsForestOrder.le_total_of_le_of_le hc.2 hmx
        · obtain h | h := hzy.eq_or_eq hc.1 h
          exacts [h ▸ z.2, h ▸ y.2]
        · exact hx ⟨h, hc.2⟩
      · exact ⟨m, hm, hmx, IsForestOrder.le_of_lt_of_covBy hzy h, hx,
          (Set.Icc_subset_Icc_right hzy.le).trans hy⟩

theorem isAcyclic_hasse_of_predOrder (α : Type*) [PartialOrder α] [PredOrder α] :
    (hasse α).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_
  wlog h : u ⋖ v generalizing u v
  · have := this v u huv.symm (huv.resolve_left h)
    rwa [Sym2.eq_swap]
  -- the only edge into the elements above `v` is the one from `u`
  refine isBridge_iff.mpr fun ⟨w⟩ ↦ ?_
  obtain ⟨⟨⟨x, y⟩, hd⟩, -, h₁, h₂⟩ :=
    w.exists_boundary_dart (Set.Ici v)ᶜ h.lt.not_ge (by simp)
  simp only [Set.mem_compl_iff, Set.mem_Ici, not_not] at h₁ h₂
  simp only [deleteEdges_adj, hasse_adj, Set.mem_singleton_iff] at hd
  obtain ⟨hd | hd, hne⟩ := hd
  · obtain rfl | h' := h₂.eq_or_lt
    · exact hne (by rw [← hd.pred_eq, h.pred_eq])
    · exact h₁ (hd.pred_eq ▸ Order.le_pred_of_lt h')
  · exact h₁ (h₂.trans hd.le)

section PredOrder

variable [PartialOrder α] [PredOrder α] [IsPredArchimedean α]

theorem reachable_hasse_of_le {a b : α} (h : a ≤ b) : (hasse α).Reachable a b :=
  (reachable_iff_reflTransGen _ _).2 <| reflTransGen_of_pred_of_le _
    (fun _ hc ↦ .inl (Order.pred_covBy_of_not_isMin hc.1.not_isMin)) h

/-- Under the Hasse diagram of a forest, the sets that induce a preconnected graph are the
order-connected sets any two elements of which have a lower bound in the set. -/
theorem induce_hasse_preconnected_iff :
    ((hasse α).induce s).Preconnected ↔ s.OrdConnected ∧ DirectedOn (· ≥ ·) s := by
  refine ⟨fun h ↦ ⟨⟨fun x hx y hy c hc ↦ ?_⟩, fun x hx y hy ↦ ?_⟩, fun ⟨hs, hd⟩ x y ↦ ?_⟩
  · obtain ⟨m, -, hmx, -, -, hy⟩ := (h ⟨x, hx⟩ ⟨y, hy⟩).exists_Icc_subset
    exact hy ⟨hmx.trans hc.1, hc.2⟩
  · obtain ⟨m, hm, hmx, hmy, -⟩ := (h ⟨x, hx⟩ ⟨y, hy⟩).exists_Icc_subset
    exact ⟨m, hm, hmx, hmy⟩
  · obtain ⟨m, hm, hmx, hmy⟩ := hd x x.2 y y.2
    rw [induce_hasse_of_ordConnected hs]
    exact (reachable_hasse_of_le (a := ⟨m, hm⟩) hmx).symm.trans (reachable_hasse_of_le hmy)

/-- Under the Hasse diagram of a forest, the sets that induce a connected graph are the nonempty,
order-connected, codirected sets. -/
theorem induce_hasse_connected_iff :
    ((hasse α).induce s).Connected ↔ s.Nonempty ∧ s.OrdConnected ∧ DirectedOn (· ≥ ·) s := by
  rw [connected_iff, induce_hasse_preconnected_iff, Set.nonempty_coe_sort, and_comm]

/-- Under the Hasse diagram of a forest in which `<` is well-founded, the sets that induce a
connected graph are the order-connected sets with a least element. -/
theorem induce_hasse_connected_iff_exists_isLeast [WellFoundedLT α] :
    ((hasse α).induce s).Connected ↔ s.OrdConnected ∧ ∃ r, IsLeast s r := by
  rw [induce_hasse_connected_iff, and_left_comm]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hd⟩ ↦ ?_, fun ⟨r, hr, hle⟩ ↦
    ⟨⟨r, hr⟩, fun x hx y hy ↦ ⟨r, hr, hle hx, hle hy⟩⟩⟩
  obtain ⟨r, hr, hmin⟩ := wellFounded_lt.has_min s hne
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  obtain ⟨m, hm, hmr, hmx⟩ := hd r hr x hx
  exact hmr.eq_of_not_lt (hmin m hm) ▸ hmx

/-- The Hasse diagram of a forest with a least element is a tree. -/
theorem isTree_hasse (α : Type*) [PartialOrder α] [PredOrder α] [IsPredArchimedean α]
    [OrderBot α] : (hasse α).IsTree where
  connected := connected_iff _ |>.2 ⟨fun _ _ ↦
    (reachable_hasse_of_le bot_le).symm.trans (reachable_hasse_of_le bot_le), ⟨⊥⟩⟩
  isAcyclic := isAcyclic_hasse_of_predOrder α

end PredOrder

/-- Under the Hasse diagram of a locally finite linear order, the sets that induce a connected
graph are the nonempty intervals. -/
theorem induce_hasse_connected_iff_of_linearOrder [LinearOrder α] [LocallyFiniteOrder α] :
    ((hasse α).induce s).Connected ↔ s.Nonempty ∧ s.OrdConnected := by
  let := LinearLocallyFiniteOrder.predOrder α
  rw [induce_hasse_connected_iff]
  exact and_congr_right fun _ ↦ and_iff_left fun x hx y hy ↦ (le_total x y).elim
    (fun h ↦ ⟨x, hx, le_rfl, h⟩) fun h ↦ ⟨y, hy, h, le_rfl⟩

end Hasse

end SimpleGraph
