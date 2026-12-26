/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.Digraph.Arborescence
public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Linglib.Core.Order.SuccPred.OrdConnected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Catenae and constituents

A *catena* is a set of words connected by dependencies, taken in either direction. In *Catenae are
everywhere*, where the verb heads the other two words, every set of words is a catena except the
pair of the two dependents. A *constituent* is the yield of a word: the word together with
everything it dominates.

In a forest both notions can be read off the order of dominance. A set of words is a catena exactly
when it has a root, a word of the set that dominates all the others, and contains every word that
lies between two of its words. Equivalently, exactly one of its words has no head in the set, or it
holds one dependency fewer than words. The constituents are the catenae that contain the dependents
of each of their words.

The same description applies to the order of the words in the sentence, where the sets connected by
adjacency are the unbroken stretches. The existence of a root is then automatic.

## Main definitions

* `Digraph.IsCatena`: the words of `s` induce a connected subgraph.
* `Digraph.IsConstituent`: `s` is the yield of a word.
* `Digraph.IsConvex`: `s` contains every word between two of its words.

## Main statements

* `Digraph.IsBranching.isCatena_iff`: in a forest, a catena is a convex set with a root.
* `Digraph.IsBranching.isCatena_iff_existsUnique`: in a forest, a catena is a set exactly one word
  of which has no head in the set.
* `Digraph.IsBranching.isCatena_iff_card_arcs`: in a forest, a catena is a set with one arc fewer
  than words.
* `Digraph.IsBranching.isConstituent_iff`: in a forest, a constituent is a catena closed under
  dependents.
* `Digraph.IsBranching.isCatena_inter`: in a forest, two catenae that meet do so in a catena.
* `Digraph.IsBranching.card_isConstituent`: a forest has as many constituents as words.
* `Digraph.IsBranching.card_isCatena`: the catenae of a forest with a given root are counted by a
  product over the dependents of the root.

## Implementation notes

Dominance is the reflexive order `G.Reachable`, so a word lies between itself and any word it
dominates. In a forest the convex sets are the order-connected sets of the reachability order, and
the results on roots, intersections and counting are those of that order.

## References

* [osborne-2019]
-/

@[expose] public section

open Finset Relation

namespace Digraph

variable {V : Type*} {G : Digraph V} {s t : Set V} {v w : V}

/-- A set of words is a *catena* if it induces a connected subgraph of the undirected view. -/
def IsCatena (G : Digraph V) (s : Set V) : Prop := (G.toSimpleGraphInclusive.induce s).Connected

/-- A set of words is a *constituent* if it is the yield of a word. -/
def IsConstituent (G : Digraph V) (s : Set V) : Prop := ∃ v, G.reachSet v = s

/-- A set of words is *convex* if it contains every word that lies between two of its words in the
order of dominance. -/
def IsConvex (G : Digraph V) (s : Set V) : Prop :=
  ∀ ⦃u v w⦄, u ∈ s → w ∈ s → G.Reachable u v → G.Reachable v w → v ∈ s

section Decidable

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

instance (s : Finset V) : Decidable (G.IsCatena s) :=
  inferInstanceAs (Decidable (SimpleGraph.Connected _))

instance (s : Finset V) : Decidable (G.IsConstituent s) :=
  decidable_of_iff (∃ v, ∀ w, G.Reachable v w ↔ w ∈ s) (by simp [IsConstituent, Set.ext_iff])

instance (s : Finset V) : Decidable (G.IsConvex s) :=
  decidable_of_iff (∀ u ∈ s, ∀ w ∈ s, ∀ v, G.Reachable u v → G.Reachable v w → v ∈ s)
    ⟨fun h _ _ _ hu hw ↦ h _ hu _ hw _, fun h _ hu _ hw _ ↦ h hu hw⟩

end Decidable

/-- A set is a catena when one of its words reaches each of the others by arcs inside the set. -/
theorem isCatena_of_forall_reflTransGen (hv : v ∈ s)
    (h : ∀ w ∈ s, ReflTransGen (fun a b ↦ a ∈ s ∧ b ∈ s ∧ G.Adj a b) v w) : G.IsCatena s := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨v, hv⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  induction h w hw with
  | refl => exact .rfl
  | @tail b c _ hbc ih =>
    obtain rfl | hne := eq_or_ne b c
    exacts [ih _, (ih hbc.1).trans (SimpleGraph.Adj.reachable ⟨hne, .inl hbc.2.2⟩)]

theorem isCatena_singleton (G : Digraph V) (v : V) : G.IsCatena {v} := .of_subsingleton

theorem isCatena_pair_iff (h : v ≠ w) : G.IsCatena {v, w} ↔ SymmGen G.Adj v w :=
  (SimpleGraph.induce_pair_connected_iff h).trans (and_iff_right h)

theorem isCatena_reachSet (G : Digraph V) (v : V) : G.IsCatena (G.reachSet v) :=
  isCatena_of_forall_reflTransGen .refl fun _ h ↦ by
    induction h with
    | refl => exact .refl
    | tail hb hbc ih => exact ih.tail ⟨hb, .tail hb hbc, hbc⟩

theorem IsConstituent.isCatena (h : G.IsConstituent s) : G.IsCatena s := by
  obtain ⟨v, rfl⟩ := h
  exact G.isCatena_reachSet v

theorem isCatena_insert_outNeighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.IsCatena (insert v (G.outNeighborFinset v) : Finset V) :=
  isCatena_of_forall_reflTransGen (v := v) (by simp) fun w hw ↦ by
    obtain rfl | h := by simpa using hw
    exacts [.refl, .single ⟨by simp, hw, h⟩]

theorem IsArborescence.isConstituent_univ {r : V} (hA : G.IsArborescence r) :
    G.IsConstituent Set.univ :=
  ⟨r, Set.eq_univ_of_forall hA.reachable⟩

/-! ### Catenae and constituents of a forest -/

namespace IsBranching

variable (hB : G.IsBranching)
include hB

section Finite

variable [Finite V]

omit [Finite V] in
theorem isConvex_iff_ordConnected :
    G.IsConvex s ↔ @Set.OrdConnected V hB.partialOrder.toPreorder s := by
  let := hB.partialOrder
  rw [Set.ordConnected_def]
  exact ⟨fun h _ hu _ hw _ hv ↦ h hu hw hv.1 hv.2, fun h _ _ _ hu hw huv hvw ↦ h hu hw ⟨huv, hvw⟩⟩

/-- In a forest a set of words is a catena exactly when it is convex and one of its words, the root,
dominates them all. -/
theorem isCatena_iff : G.IsCatena s ↔ G.IsConvex s ∧ ∃ r ∈ s, ∀ v ∈ s, G.Reachable r v := by
  let := hB.partialOrder
  let := hB.predOrder
  have := hB.isPredArchimedean
  rw [IsCatena, hB.toSimpleGraphInclusive_eq_hasse,
    SimpleGraph.induce_hasse_connected_iff_exists_isLeast, hB.isConvex_iff_ordConnected]
  exact Iff.rfl

/-- In a forest a set of words is a catena exactly when one and only one of its words has no head
in the set. -/
theorem isCatena_iff_existsUnique : G.IsCatena s ↔ ∃! v, v ∈ s ∧ ∀ u ∈ s, ¬ G.Adj u v := by
  refine ⟨fun h ↦ ?_, fun ⟨r, ⟨hr, _⟩, huniq⟩ ↦
    isCatena_of_forall_reflTransGen hr fun x hx ↦ ?_⟩
  · obtain ⟨hs, r, hr, hrs⟩ := hB.isCatena_iff.1 h
    refine ⟨r, ⟨hr, fun u hu hur ↦ hB.not_reachable_of_adj hur (hrs u hu)⟩, fun v ⟨hv, h⟩ ↦ ?_⟩
    obtain rfl | ⟨u, hru, huv⟩ := ReflTransGen.cases_tail (hrs v hv)
    exacts [rfl, (h u (hs hr hv hru (.single huv)) huv).elim]
  · induction x using hB.wellFounded_transGen.induction with
    | _ x ih =>
      by_cases hx' : ∀ u ∈ s, ¬ G.Adj u x
      · exact huniq x ⟨hx, hx'⟩ ▸ .refl
      · push Not at hx'
        obtain ⟨u, hu, hux⟩ := hx'
        exact (ih u (.single hux) hu).tail ⟨hu, hx, hux⟩

/-- In a forest a set of words is a constituent exactly when it is a catena that contains the
dependents of each of its words. -/
theorem isConstituent_iff :
    G.IsConstituent s ↔ G.IsCatena s ∧ ∀ ⦃v w⦄, v ∈ s → G.Adj v w → w ∈ s := by
  refine ⟨?_, fun ⟨hs, h⟩ ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨G.isCatena_reachSet v, fun _ _ ↦ .tail⟩
  · obtain ⟨-, r, hr, hrs⟩ := hB.isCatena_iff.1 hs
    refine ⟨r, Set.Subset.antisymm (fun w hw ↦ ?_) hrs⟩
    induction hw with
    | refl => exact hr
    | tail _ hbc ih => exact h ih hbc

theorem isCatena_inter (hs : G.IsCatena s) (ht : G.IsCatena t) (h : (s ∩ t).Nonempty) :
    G.IsCatena (s ∩ t) := by
  let := hB.partialOrder
  let := hB.predOrder
  have := hB.isPredArchimedean
  rw [hB.isCatena_iff, hB.isConvex_iff_ordConnected] at hs ht ⊢
  exact ⟨hs.1.inter ht.1, hs.1.exists_isLeast_inter ht.1 hs.2 ht.2 h⟩

end Finite

section Fintype

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- In a forest a word with its dependents is a constituent exactly when the dependents have no
dependents of their own. -/
theorem isConstituent_insert_outNeighborFinset_iff :
    G.IsConstituent (insert v (G.outNeighborFinset v) : Finset V) ↔
      ∀ ⦃w u⦄, G.Adj v w → ¬ G.Adj w u := by
  rw [hB.isConstituent_iff, and_iff_right (isCatena_insert_outNeighborFinset v)]
  simp only [mem_coe, mem_insert, mem_outNeighborFinset]
  refine ⟨fun h w u hw hu ↦ ?_, fun h w u hw hu ↦ ?_⟩
  · obtain rfl | hvu := h (.inr hw) hu
    exacts [hB.not_reachable_of_adj hu (.single hw), hB.ne_of_adj hw (hB.leftUnique_adj hvu hu)]
  · obtain rfl | hw := hw
    exacts [.inr hu, (h hw hu).elim]

/-- In a forest a set of words is a catena exactly when it holds one arc fewer than words. -/
theorem isCatena_iff_card_arcs {s : Finset V} :
    G.IsCatena s ↔ #{a ∈ G.arcs | a.1 ∈ s ∧ a.2 ∈ s} + 1 = #s := by
  have h : #{a ∈ G.arcs | a.1 ∈ s ∧ a.2 ∈ s} = #{v ∈ s | ¬ ∀ u ∈ s, ¬ G.Adj u v} := by
    refine card_bij (fun a _ ↦ a.2) (fun a ha ↦ ?_) (fun a ha b hb e ↦ ?_) fun v hv ↦ ?_
    · simp only [mem_filter, mem_arcs] at ha ⊢
      exact ⟨ha.2.2, fun h ↦ h _ ha.2.1 ha.1⟩
    · simp only [mem_filter, mem_arcs] at ha hb
      exact Prod.ext (hB.leftUnique_adj ha.1 (e ▸ hb.1)) e
    · simp only [mem_filter, not_forall, not_not] at hv
      obtain ⟨hv, u, hu, huv⟩ := hv
      exact ⟨(u, v), by simp [hu, hv, huv], rfl⟩
  rw [hB.isCatena_iff_existsUnique, h, ← card_filter_add_card_filter_not (s := s)
    (fun v ↦ ∀ u ∈ s, ¬ G.Adj u v), add_comm, Nat.add_right_cancel_iff, eq_comm, card_eq_one]
  simp [Finset.eq_singleton_iff_unique_mem, ExistsUnique]

/-- A forest has as many constituents as words. -/
theorem card_isConstituent : #{s : Finset V | G.IsConstituent s} = Fintype.card V := by
  refine (card_bij (fun v _ ↦ (G.reachSet v).toFinset)
    (fun v _ ↦ mem_filter.2 ⟨mem_univ _, v, by simp⟩)
    (fun v _ w _ h ↦ hB.reachSet_injective (Set.toFinset_inj.1 h)) fun s hs ↦ ?_).symm
  obtain ⟨v, hv⟩ := (mem_filter.1 hs).2
  exact ⟨v, mem_univ v, by simp [hv]⟩

/-- A forest has `∑ v, f v` catenae, where `f v`, the number of those with root `v`, is the product
of `f w + 1` over the dependents `w` of `v`: the catena leaves `w` out or goes on from it. -/
theorem card_isCatena {f : V → ℕ} (hf : ∀ v, f v = ∏ w ∈ G.outNeighborFinset v, (f w + 1)) :
    #{s : Finset V | G.IsCatena s} = ∑ v, f v := by
  classical
  let := hB.partialOrder
  let := hB.predOrder
  have := hB.isPredArchimedean
  rw [← Order.card_ordConnected_exists_isLeast (f := f) fun r ↦ (hf r).trans
    (prod_congr (by ext; simp [hB.covBy_iff_adj]) fun _ _ ↦ rfl)]
  congr 1
  exact filter_congr fun s _ ↦ by
    rw [hB.isCatena_iff, hB.isConvex_iff_ordConnected]
    exact Iff.rfl

end Fintype

end IsBranching

end Digraph
