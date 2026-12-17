/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.Digraph.Arborescence
public import Linglib.Core.Combinatorics.SimpleGraph.Induce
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

## Main statements

* `Digraph.IsBranching.isCatena_iff`: in a forest, a catena is a set that has a root and contains
  everything between two of its words.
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
dominates. The characterization by a root and betweenness is
`SimpleGraph.induce_hasse_connected_iff_exists_isLeast` for the reachability order of the forest.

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

section Decidable

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

instance (s : Finset V) : Decidable (G.IsCatena s) :=
  inferInstanceAs (Decidable (SimpleGraph.Connected _))

instance (s : Finset V) : Decidable (G.IsConstituent s) :=
  decidable_of_iff (∃ v, ∀ w, G.Reachable v w ↔ w ∈ s) (by simp [IsConstituent, Set.ext_iff])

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

theorem isCatena_treelet [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.IsCatena (G.treelet (some v)) :=
  isCatena_of_forall_reflTransGen (v := v) (by simp) fun w hw ↦ by
    obtain rfl | h := mem_treelet_some.1 hw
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

/-- In a forest a set of words is a catena exactly when it contains every word between two of its
words, and one of its words, the root, dominates them all. -/
theorem isCatena_iff : G.IsCatena s ↔
    (∀ ⦃u v w⦄, u ∈ s → w ∈ s → G.Reachable u v → G.Reachable v w → v ∈ s) ∧
      ∃ r ∈ s, ∀ v ∈ s, G.Reachable r v := by
  let := hB.partialOrder
  let := hB.predOrder
  have := hB.isPredArchimedean
  rw [IsCatena, hB.toSimpleGraphInclusive_eq_hasse,
    SimpleGraph.induce_hasse_connected_iff_exists_isLeast, Set.ordConnected_def]
  exact and_congr_left fun _ ↦ ⟨fun h _ _ _ hu hw huv hvw ↦ h hu hw ⟨huv, hvw⟩,
    fun h _ hu _ hw _ hv ↦ h hu hw hv.1 hv.2⟩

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
  obtain ⟨hs, r, hr, hrs⟩ := hB.isCatena_iff.1 hs
  obtain ⟨ht, q, hq, hqt⟩ := hB.isCatena_iff.1 ht
  obtain ⟨x, hxs, hxt⟩ := h
  refine hB.isCatena_iff.2 ⟨fun _ _ _ hu hw huv hvw ↦
    ⟨hs hu.1 hw.1 huv hvw, ht hu.2 hw.2 huv hvw⟩, ?_⟩
  obtain h | h := hB.reachable_total (hrs x hxs) (hqt x hxt)
  · exact ⟨q, ⟨hs hr hxs h (hqt x hxt), hq⟩, fun v hv ↦ hqt v hv.2⟩
  · exact ⟨r, ⟨hr, ht hq hxt h (hrs x hxs)⟩, fun v hv ↦ hrs v hv.1⟩

end Finite

section Fintype

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- In a forest the treelet of a word is a constituent exactly when the dependents of the word have
no dependents. -/
theorem isConstituent_treelet_iff :
    G.IsConstituent (G.treelet (some v)) ↔ ∀ ⦃w u⦄, G.Adj v w → ¬ G.Adj w u := by
  rw [hB.isConstituent_iff, and_iff_right (isCatena_treelet v)]
  simp only [mem_coe, mem_treelet_some]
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

variable (G) in
/-- The catenae with root `v`. -/
private def catenaeFrom (v : V) : Finset (Finset V) :=
  {s | G.IsCatena s ∧ v ∈ s ∧ ∀ w ∈ s, G.Reachable v w}

omit hB in
private theorem mem_catenaeFrom {s : Finset V} :
    s ∈ catenaeFrom G v ↔ G.IsCatena s ∧ v ∈ s ∧ ∀ w ∈ s, G.Reachable v w := by
  simp [catenaeFrom]

private theorem insert_biUnion_mem_catenaeFrom {f : V → Finset V}
    (hf : ∀ w, f w = ∅ ∨ G.Adj v w ∧ f w ∈ catenaeFrom G w) :
    insert v (univ.biUnion f) ∈ catenaeFrom G v := by
  have hf' {w x : V} (hx : x ∈ f w) : G.Adj v w ∧ f w ∈ catenaeFrom G w :=
    (hf w).resolve_left (ne_empty_of_mem hx)
  have hv {x : V} (hx : x ∈ insert v (univ.biUnion f)) : G.Reachable v x := by
    obtain rfl | hx := mem_insert.1 hx
    · exact .refl
    · obtain ⟨w, -, hx⟩ := mem_biUnion.1 hx
      exact .head (hf' hx).1 ((mem_catenaeFrom.1 (hf' hx).2).2.2 x hx)
  refine mem_catenaeFrom.2 ⟨hB.isCatena_iff.2 ⟨fun a b c ha hc hab hbc ↦ ?_,
    v, by simp, fun _ ↦ hv⟩, by simp, fun _ ↦ hv⟩
  have hvb := (hv ha).trans hab
  obtain rfl | hc := mem_insert.1 hc
  · exact hB.reachable_antisymm hbc hvb ▸ by simp
  · obtain ⟨w, -, hc⟩ := mem_biUnion.1 hc
    obtain ⟨hvw, hw⟩ := hf' hc
    obtain ⟨hw, hww, hwr⟩ := mem_catenaeFrom.1 hw
    have mem {x : V} (hx : x ∈ f w) : x ∈ insert v (univ.biUnion f) :=
      mem_insert_of_mem (mem_biUnion.2 ⟨w, mem_univ w, hx⟩)
    obtain h | h := hB.reachable_total hbc (hwr c hc)
    · obtain rfl | hne := eq_or_ne b w
      · exact mem hww
      · exact hB.reachable_antisymm (hB.reachable_of_reachable_of_adj h hne hvw) hvb ▸ by simp
    · exact mem ((hB.isCatena_iff.1 hw).1 hww hc h hbc)

private theorem filter_reachable_eq_empty_or_mem_catenaeFrom {s : Finset V}
    (hs : s ∈ catenaeFrom G v) (hw : G.Adj v w) :
    {x ∈ s | G.Reachable w x} = ∅ ∨ {x ∈ s | G.Reachable w x} ∈ catenaeFrom G w := by
  obtain ⟨hs, hv, -⟩ := mem_catenaeFrom.1 hs
  refine (eq_empty_or_nonempty _).imp id fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨hx, hwx⟩ := mem_filter.1 hx
  have hws : w ∈ s := (hB.isCatena_iff.1 hs).1 hv hx (.single hw) hwx
  have he : (↑({x ∈ s | G.Reachable w x} : Finset V) : Set V) = ↑s ∩ G.reachSet w := by
    ext; simp
  exact mem_catenaeFrom.2 ⟨he ▸ hB.isCatena_inter hs (G.isCatena_reachSet w) ⟨w, hws, .refl⟩,
    mem_filter.2 ⟨hws, .refl⟩, fun _ hx ↦ (mem_filter.1 hx).2⟩

private theorem card_catenaeFrom (v : V) :
    #(catenaeFrom G v) = ∏ w ∈ G.outNeighborFinset v, (#(catenaeFrom G w) + 1) := by
  let t (w : V) : Finset (Finset V) := if G.Adj v w then insert ∅ (catenaeFrom G w) else {∅}
  have ht {f : V → Finset V} : f ∈ Fintype.piFinset t ↔
      ∀ w, f w = ∅ ∨ G.Adj v w ∧ f w ∈ catenaeFrom G w := by
    refine Fintype.mem_piFinset.trans (forall_congr' fun w ↦ ?_)
    by_cases h : G.Adj v w <;> simp [t, h]
  have hcard (w : V) : #(t w) = if G.Adj v w then #(catenaeFrom G w) + 1 else 1 := by
    by_cases h : G.Adj v w
    · simp only [t, h, ite_true]
      exact card_insert_of_notMem fun h ↦ by simpa using (mem_catenaeFrom.1 h).2.1
    · simp [t, h]
  rw [outNeighborFinset, prod_filter, ← prod_congr rfl fun w _ ↦ hcard w, ← Fintype.card_piFinset]
  refine card_nbij' (fun s w ↦ if G.Adj v w then {x ∈ s | G.Reachable w x} else ∅)
    (fun f ↦ insert v (univ.biUnion f)) (fun s hs ↦ mem_coe.2 (ht.2 fun w ↦ ?_))
    (fun f hf ↦ hB.insert_biUnion_mem_catenaeFrom (ht.1 hf)) (fun s hs ↦ ?_) fun f hf ↦ ?_
  · by_cases h : G.Adj v w
    · simpa [h] using hB.filter_reachable_eq_empty_or_mem_catenaeFrom hs h
    · simp [h]
  · obtain ⟨-, hv, hs⟩ := mem_catenaeFrom.1 hs
    ext x
    simp only [mem_insert, mem_biUnion, mem_univ, true_and]
    refine ⟨?_, fun hx ↦ (ReflTransGen.cases_head (hs x hx)).imp Eq.symm
      fun ⟨w, hvw, hwx⟩ ↦ ⟨w, by simp [hvw, hx, hwx]⟩⟩
    rintro (rfl | ⟨w, hx⟩)
    · exact hv
    · split_ifs at hx
      exacts [(mem_filter.1 hx).1, by simp at hx]
  · have hf := ht.1 hf
    have hf' {w x : V} (hx : x ∈ f w) : G.Adj v w ∧ G.Reachable w x :=
      have h := (hf w).resolve_left (ne_empty_of_mem hx)
      ⟨h.1, (mem_catenaeFrom.1 h.2).2.2 x hx⟩
    ext w x
    by_cases h : G.Adj v w
    · simp only [h, ite_true, mem_filter, mem_insert, mem_biUnion, mem_univ, true_and]
      refine ⟨?_, fun hx ↦ ⟨.inr ⟨w, hx⟩, (hf' hx).2⟩⟩
      rintro ⟨rfl | ⟨u, hx⟩, hwx⟩
      · exact (hB.not_reachable_of_adj h hwx).elim
      · by_contra hne
        have huw : u ≠ w := fun e ↦ hne (e ▸ hx)
        exact Set.disjoint_left.1 (hB.disjoint_reachSet_of_adj (hf' hx).1 h huw) (hf' hx).2 hwx
    · simpa [h] using fun hx ↦ h (hf' hx).1

/-- A forest has `∑ v, f v` catenae, where `f v`, the number of those with root `v`, is the product
of `f w + 1` over the dependents `w` of `v`: the catena leaves `w` out or goes on from it. -/
theorem card_isCatena {f : V → ℕ} (hf : ∀ v, f v = ∏ w ∈ G.outNeighborFinset v, (f w + 1)) :
    #{s : Finset V | G.IsCatena s} = ∑ v, f v := by
  have key (v : V) : f v = #(catenaeFrom G v) := by
    induction v using hB.wellFounded_flip_transGen.induction with
    | _ v ih =>
      rw [hf, hB.card_catenaeFrom]
      exact prod_congr rfl fun w hw ↦ by rw [ih w (.single (mem_outNeighborFinset.1 hw))]
  have he : ({s | G.IsCatena s} : Finset (Finset V)) = univ.biUnion (catenaeFrom G) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_catenaeFrom]
    exact ⟨fun h ↦ (hB.isCatena_iff.1 h).2.imp fun _ hr ↦ ⟨h, hr⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [he, card_biUnion, sum_congr rfl fun v _ ↦ key v]
  refine fun v _ w _ hne ↦ disjoint_left.2 fun s hv hw ↦ hne ?_
  obtain ⟨-, hv, hv'⟩ := mem_catenaeFrom.1 hv
  obtain ⟨-, hw, hw'⟩ := mem_catenaeFrom.1 hw
  exact hB.reachable_antisymm (hv' w hw) (hw' v hv)

end Fintype

end IsBranching

end Digraph
