/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.Digraph.Finite
public import Linglib.Core.Combinatorics.Digraph.Reachable
public import Linglib.Core.Combinatorics.SimpleGraph.Acyclic
public import Linglib.Core.Order.OfAcyclic

/-!
# Branchings and arborescences

A digraph is a *branching* if it has no directed cycle and every vertex has at most one
in-neighbour. A branching is a forest of rooted trees, with the arcs pointing away from the roots.
A digraph is an *arborescence* with root `r` if it is a branching in which every vertex is
reachable from `r`, that is, a single rooted tree.

In a branching, the vertices that reach a given vertex form a chain under reachability. Two
vertices neither of which reaches the other therefore have disjoint reach sets. Reachability is a
partial order in which the in-neighbour of a vertex is its predecessor, and the undirected view of a
branching is the Hasse diagram of that order. The undirected view of a branching is therefore
acyclic, and that of an arborescence is a tree.

## Main definitions

* `Digraph.IsBranching`: no directed cycle, and at most one in-neighbour for each vertex.
* `Digraph.IsArborescence`: a branching all of whose vertices are reachable from a root.
* `Digraph.IsBranching.partialOrder`: the reachability order of a branching, which is a forest.
* `Digraph.IsBranching.predOrder`: the in-neighbour of a vertex as its predecessor.

## Main statements

* `Digraph.isArborescence_iff_forall_not_adj_iff`: an arborescence is a branching whose only vertex
  without an in-neighbour is the root.
* `Digraph.isArborescence_iff_leftUnique_adj`: acyclicity follows when no vertex has two
  in-neighbours, the root has none, and every vertex is reachable from the root.
* `Digraph.IsBranching.disjoint_reachSet`: vertices neither of which reaches the other have
  disjoint reach sets.
* `Digraph.IsBranching.toSimpleGraphInclusive_eq_hasse`: the undirected view of a branching is the
  Hasse diagram of its reachability order.
* `Digraph.IsArborescence.isTree_toSimpleGraphInclusive`: the undirected view of an arborescence is
  a tree.
* `Digraph.IsArborescence.card_arcs_add_one`: an arborescence has one arc fewer than vertices.

## Implementation notes

The root is an argument of `IsArborescence` and not data of the digraph; it is determined by the
digraph (`Digraph.IsArborescence.root_unique`). `Quiver.Arborescence` is the same notion for a
quiver, as a class on the vertex type. Here several digraphs on one vertex type are compared, so
the notion is a predicate on a digraph.
-/

@[expose] public section

namespace Digraph

open Relation

variable {V W : Type*} {G : Digraph V} {r u v w x : V}

/-- A digraph is a branching when no vertex is reachable from one of its out-neighbours and no
vertex has two in-neighbours. -/
structure IsBranching (G : Digraph V) : Prop where
  /-- There is no directed cycle: a vertex is not reachable from its out-neighbours. -/
  not_reachable_of_adj ⦃v w : V⦄ : G.Adj v w → ¬ G.Reachable w v
  /-- A vertex has at most one in-neighbour. -/
  leftUnique_adj : Relator.LeftUnique G.Adj

/-- A digraph is an arborescence with root `r` when it is a branching in which every vertex is
reachable from `r`. -/
structure IsArborescence (G : Digraph V) (r : V) : Prop extends G.IsBranching where
  /-- Every vertex is reachable from the root. -/
  reachable (v : V) : G.Reachable r v

theorem reachable_toSimpleGraphInclusive (h : G.Reachable v w) :
    G.toSimpleGraphInclusive.Reachable v w := by
  induction h with
  | refl => exact .rfl
  | @tail b c _ hbc ih =>
    obtain rfl | hne := eq_or_ne b c
    exacts [ih, ih.trans (SimpleGraph.Adj.reachable ⟨hne, .inl hbc⟩)]

namespace IsBranching

variable (hB : G.IsBranching)
include hB

theorem not_adj_self : ¬ G.Adj v v := fun h ↦ hB.not_reachable_of_adj h .refl

theorem ne_of_adj (h : G.Adj v w) : v ≠ w := by
  rintro rfl
  exact hB.not_adj_self h

theorem not_transGen_self (v : V) : ¬ TransGen G.Adj v v := fun h ↦
  have ⟨_, hvw, hwv⟩ := TransGen.head'_iff.1 h
  hB.not_reachable_of_adj hvw hwv

theorem wellFounded_transGen [Finite V] : WellFounded (TransGen G.Adj) :=
  haveI : Std.Irrefl (TransGen G.Adj) := ⟨hB.not_transGen_self⟩
  Finite.wellFounded_of_trans_of_irrefl _

theorem wellFounded_flip_transGen [Finite V] : WellFounded fun v w ↦ TransGen G.Adj w v :=
  haveI : Std.Irrefl fun v w ↦ TransGen G.Adj w v := ⟨hB.not_transGen_self⟩
  haveI : IsTrans V fun v w ↦ TransGen G.Adj w v := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  Finite.wellFounded_of_trans_of_irrefl _

/-- The reachability order of a branching: `v ≤ w` when `w` is reachable from `v`. -/
@[reducible] def partialOrder : PartialOrder V := partialOrderOfAcyclic G.Adj hB.not_transGen_self

/-- The reachability order of a branching is a forest. -/
theorem isForestOrder : @IsForestOrder V hB.partialOrder.toLE :=
  isForestOrder_partialOrderOfAcyclic hB.leftUnique_adj

theorem covBy_iff_adj : @CovBy V hB.partialOrder.toLT v w ↔ G.Adj v w :=
  covBy_partialOrderOfAcyclic_iff_of_leftUnique hB.leftUnique_adj

open Classical in
/-- The in-neighbour of a vertex of a branching is its predecessor in the reachability order. -/
@[reducible] noncomputable def predOrder : @PredOrder V hB.partialOrder.toPreorder :=
  letI := hB.partialOrder
  { pred := fun w ↦ if h : ∃ v, G.Adj v w then h.choose else w
    pred_le := fun w ↦ by
      split_ifs with h
      exacts [.single h.choose_spec, le_rfl]
    min_of_le_pred := fun {w} hw ↦ by
      split_ifs at hw with h
      · exact absurd hw (hB.not_reachable_of_adj h.choose_spec)
      · intro v hv
        obtain rfl | ⟨u, -, hu⟩ := ReflTransGen.cases_tail hv
        exacts [le_rfl, (h ⟨u, hu⟩).elim]
    le_pred_of_lt := fun {v w} hvw ↦ by
      obtain ⟨u, hvu, huw⟩ := TransGen.tail'_iff.1 (partialOrderOfAcyclic_lt_iff.1 hvw)
      have h : ∃ v, G.Adj v w := ⟨u, huw⟩
      rw [dite_eq_left h, hB.leftUnique_adj h.choose_spec huw]
      exact hvu }

theorem isPredArchimedean : @IsPredArchimedean V hB.partialOrder.toPreorder hB.predOrder :=
  let := hB.partialOrder
  let := hB.predOrder
  ⟨fun h ↦ by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, (hB.covBy_iff_adj.2 h).pred_eq, hn]⟩⟩

/-- The undirected view of a branching is the Hasse diagram of its reachability order. -/
theorem toSimpleGraphInclusive_eq_hasse :
    G.toSimpleGraphInclusive = @SimpleGraph.hasse V hB.partialOrder.toPreorder := by
  let := hB.partialOrder
  ext v w
  rw [SimpleGraph.hasse_adj, hB.covBy_iff_adj, hB.covBy_iff_adj]
  exact and_iff_right_of_imp fun h ↦ h.elim hB.ne_of_adj fun h ↦ (hB.ne_of_adj h).symm

theorem isAcyclic_toSimpleGraphInclusive : G.toSimpleGraphInclusive.IsAcyclic := by
  let := hB.partialOrder
  let := hB.predOrder
  exact hB.toSimpleGraphInclusive_eq_hasse ▸ SimpleGraph.isAcyclic_hasse_of_predOrder V

theorem reachable_antisymm (hvw : G.Reachable v w) (hwv : G.Reachable w v) : v = w :=
  hB.partialOrder.le_antisymm v w hvw hwv

theorem reachable_of_reachable_of_adj (hvw : G.Reachable v w) (hne : v ≠ w) (hu : G.Adj u w) :
    G.Reachable v u := by
  obtain rfl | ⟨z, hvz, hzw⟩ := ReflTransGen.cases_tail hvw
  · exact absurd rfl hne
  · exact hB.leftUnique_adj hzw hu ▸ hvz

/-- Vertices of a branching neither of which reaches the other have disjoint reach sets. -/
theorem disjoint_reachSet (hvw : ¬ G.Reachable v w) (hwv : ¬ G.Reachable w v) :
    Disjoint (G.reachSet v) (G.reachSet w) :=
  (@IsForestOrder.disjoint_Ici_iff V hB.partialOrder.toPreorder hB.isForestOrder v w).2 ⟨hvw, hwv⟩

theorem disjoint_reachSet_of_adj (hw : G.Adj v w) (hu : G.Adj v u) (hne : w ≠ u) :
    Disjoint (G.reachSet w) (G.reachSet u) :=
  hB.disjoint_reachSet
    (fun hd ↦ hB.not_reachable_of_adj hw (hB.reachable_of_reachable_of_adj hd hne hu))
    fun hd ↦ hB.not_reachable_of_adj hu (hB.reachable_of_reachable_of_adj hd hne.symm hw)

theorem reachSet_injective : Function.Injective G.reachSet := fun v w h ↦
  hB.reachable_antisymm (h ▸ (ReflTransGen.refl : G.Reachable w w) : w ∈ G.reachSet v)
    (h.symm ▸ (ReflTransGen.refl : G.Reachable v v) : v ∈ G.reachSet w)

theorem comap (e : W ≃ V) : (G.comap e).IsBranching where
  not_reachable_of_adj _ _ h hd := hB.not_reachable_of_adj h ((reachable_comap e).1 hd)
  leftUnique_adj _ _ _ hu hv := e.injective (hB.leftUnique_adj hu hv)

end IsBranching

namespace IsArborescence

variable (hA : G.IsArborescence r)
include hA

theorem not_adj_root (v : V) : ¬ G.Adj v r := fun h ↦
  hA.not_reachable_of_adj h (hA.reachable v)

theorem exists_adj_of_ne_root (hw : w ≠ r) : ∃ v, G.Adj v w :=
  ((ReflTransGen.cases_tail (hA.reachable w)).resolve_left hw).imp fun _ h ↦ h.2

theorem root_unique {r' : V} (hA' : G.IsArborescence r') : r = r' :=
  hA.reachable_antisymm (hA.reachable r') (hA'.reachable r)

theorem comap (e : W ≃ V) : (G.comap e).IsArborescence (e.symm r) where
  toIsBranching := hA.toIsBranching.comap e
  reachable v := (reachable_comap e).2 (by simpa using hA.reachable (e v))

/-- The undirected view of an arborescence is a tree. -/
theorem isTree_toSimpleGraphInclusive : G.toSimpleGraphInclusive.IsTree where
  connected := (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨r, fun v ↦ reachable_toSimpleGraphInclusive (hA.reachable v)⟩
  isAcyclic := hA.isAcyclic_toSimpleGraphInclusive

/-- An arborescence has one arc fewer than vertices. -/
theorem card_arcs_add_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.arcs.card + 1 = Fintype.card V := by
  rw [← Finset.card_univ, ← Finset.card_erase_add_one (Finset.mem_univ r)]
  refine congrArg (· + 1) (Finset.card_bij (fun a _ ↦ a.2) ?_ ?_ ?_)
  · rintro ⟨v, w⟩ h
    exact Finset.mem_erase.2
      ⟨fun e ↦ hA.not_adj_root v (e ▸ (mem_arcs (p := (v, w))).1 h), Finset.mem_univ _⟩
  · rintro ⟨v, w⟩ h ⟨v', w'⟩ h' (rfl : w = w')
    have e : v = v' := hA.leftUnique_adj ((mem_arcs (p := (v, w))).1 h)
      ((mem_arcs (p := (v', w))).1 h')
    rw [e]
  · intro w hw
    obtain ⟨v, hv⟩ := hA.exists_adj_of_ne_root (Finset.ne_of_mem_erase hw)
    exact ⟨(v, w), (mem_arcs (p := (v, w))).2 hv, rfl⟩

end IsArborescence

theorem isArborescence_iff_forall_not_adj_iff [Finite V] :
    G.IsArborescence r ↔ G.IsBranching ∧ ∀ w, (∀ v, ¬ G.Adj v w) ↔ w = r := by
  refine ⟨fun hA ↦ ⟨hA.toIsBranching, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hA.not_adj_root⟩⟩,
    fun ⟨hB, h⟩ ↦ ⟨hB, fun w ↦ ?_⟩⟩
  · by_contra hne
    exact (hA.exists_adj_of_ne_root hne).elim hw
  · induction w using (Finite.wellFounded_of_irrefl_transGen hB.not_transGen_self).induction with
    | _ w ih
    by_cases hw : w = r
    · exact hw ▸ .refl
    · obtain ⟨v, hv⟩ := not_forall_not.1 (mt (h w).1 hw)
      exact (ih v hv).tail hv

theorem IsArborescence.rootFinset_eq [Fintype V] [DecidableRel G.Adj] (hA : G.IsArborescence r) :
    G.rootFinset = {r} := by
  ext w
  simpa using (isArborescence_iff_forall_not_adj_iff.1 hA).2 w

/-- A digraph is an arborescence when no vertex has two in-neighbours, the root has none, and every
vertex is reachable from the root. -/
theorem isArborescence_iff_leftUnique_adj :
    G.IsArborescence r ↔
      Relator.LeftUnique G.Adj ∧ (∀ v, ¬ G.Adj v r) ∧ ∀ v, G.Reachable r v := by
  refine ⟨fun hA ↦ ⟨hA.leftUnique_adj, hA.not_adj_root, hA.reachable⟩,
    fun ⟨hU, hr, hd⟩ ↦ ⟨⟨fun v w hvw hwv ↦ ?_, hU⟩, hd⟩⟩
  have hroot : ¬ TransGen G.Adj r r := fun h ↦
    have ⟨y, _, hy⟩ := TransGen.tail'_iff.1 h
    hr y hy
  obtain ⟨c, d, hcd, hc, hdS, -, -⟩ :=
    (hd v).exists_boundary (S := {z | ¬ TransGen G.Adj z z}) hroot
      (not_not_intro (TransGen.head' hvw hwv))
  obtain ⟨y, hdy, hyd⟩ := TransGen.tail'_iff.1 (not_not.1 hdS)
  exact hc (TransGen.head' hcd (hU hyd hcd ▸ hdy))

section Decidable

variable [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

instance : Decidable G.IsBranching :=
  decidable_of_iff ((∀ v w, G.Adj v w → ¬ G.Reachable w v) ∧
      ∀ w u, G.Adj u w → ∀ v, G.Adj v w → u = v)
    ⟨fun h ↦ ⟨fun _ _ ↦ h.1 _ _, fun _ _ _ hu hv ↦ h.2 _ _ hu _ hv⟩,
      fun h ↦ ⟨fun _ _ ↦ @h.1 _ _, fun _ _ hu _ hv ↦ h.2 hu hv⟩⟩

instance (r : V) : Decidable (G.IsArborescence r) :=
  decidable_of_iff ((∀ w u, G.Adj u w → ∀ v, G.Adj v w → u = v) ∧
      (∀ v, ¬ G.Adj v r) ∧ ∀ v, G.Reachable r v)
    ⟨fun h ↦ isArborescence_iff_leftUnique_adj.2 ⟨fun _ _ _ hu hv ↦ h.1 _ _ hu _ hv, h.2⟩,
      fun h ↦ ⟨fun _ _ hu _ hv ↦ h.leftUnique_adj hu hv, h.not_adj_root, h.reachable⟩⟩

end Decidable

end Digraph
