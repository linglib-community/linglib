/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.SimpleGraph.BlockGraph
public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Linglib.Core.Order.SuccPred.OrdConnected
public import Linglib.Syntax.WordOrder.Arcs

/-!
# Catenae and constituents

A *catena* is a set of words connected by dependencies, taken in either direction. In *Catenae are
everywhere*, where the verb heads the other two words, every set of words is a catena except the
pair of the two dependents. A *constituent* is the yield of a word: the word together with
everything it dominates.

Both notions can be read off the order of dominance. A set of words is a catena exactly when it has
a root, a word of the set that dominates all the others, and contains every word that lies between
two of its words. Equivalently, exactly one of its words has no head in the set, or it holds one
dependency fewer than words. The constituents are the catenae that contain the dependents of each
of their words.

The same description applies to the order of the words in the sentence, where the sets connected by
adjacency are the unbroken stretches. The existence of a root is then automatic.

## Main definitions

* `DependencyGrammar.IsCatena`: the words of `s` induce a connected graph.
* `DependencyGrammar.IsConstituent`: `s` is the yield of a word.

## Main results

* `DependencyGrammar.isCatena_iff`: a catena is an order-connected set with a least element.
* `DependencyGrammar.isCatena_iff_existsUnique`: a catena is a set exactly one word of which has no
  head in the set.
* `DependencyGrammar.isCatena_iff_card_arcs`: a catena is a set with one arc fewer than words.
* `DependencyGrammar.isConstituent_iff`: a constituent is a catena closed under dependents.
* `DependencyGrammar.isCatena_iff_exists_sdiff`: a catena is a constituent less the constituents of
  some of its words other than the root.
* `DependencyGrammar.IsCatena.inter`: two catenae that meet do so in a catena.
* `DependencyGrammar.card_isConstituent`: a tree has as many constituents as words.
* `DependencyGrammar.card_isCatena`: the catenae with a given root are counted by a product over the
  dependents of the root.

## References

* [osborne-2019]
-/

@[expose] public section

open Finset WordOrder

namespace DependencyGrammar

variable {α : Type*} [PartialOrder α]

/-- A set of words is a *catena* if it induces a connected subgraph of the Hasse diagram. -/
def IsCatena (s : Set α) : Prop := ((SimpleGraph.hasse α).induce s).Connected

/-- A set of words is a *constituent* if it is the yield of a word. -/
def IsConstituent (s : Set α) : Prop := ∃ a, Set.Ici a = s

theorem isCatena_singleton (a : α) : IsCatena {a} := .of_subsingleton

theorem isCatena_pair_iff {a b : α} (h : a ≠ b) : IsCatena {a, b} ↔ a ⋖ b ∨ b ⋖ a :=
  SimpleGraph.induce_pair_connected_iff h

theorem isConstituent_univ [OrderBot α] : IsConstituent (Set.univ : Set α) := ⟨⊥, Set.Ici_bot⟩

instance [Fintype α] [DecidableLE α] [DecidableEq α] (s : Finset α) :
    Decidable (IsConstituent (s : Set α)) :=
  decidable_of_iff (∃ a, ∀ b, a ≤ b ↔ b ∈ s) (by simp [IsConstituent, Set.ext_iff])

variable [Finite α] [PredOrder α] {s t : Set α}

/-- A set of words is a catena exactly when it contains every word between two of its words and one
of its words, the root, dominates them all. -/
theorem isCatena_iff : IsCatena s ↔ s.OrdConnected ∧ ∃ r, IsLeast s r :=
  SimpleGraph.induce_hasse_connected_iff_exists_isLeast

theorem isCatena_Ici (a : α) : IsCatena (Set.Ici a) :=
  isCatena_iff.2 ⟨Set.ordConnected_Ici, a, isLeast_Ici⟩

theorem IsConstituent.isCatena (h : IsConstituent s) : IsCatena s := by
  obtain ⟨a, rfl⟩ := h
  exact isCatena_Ici a

/-- A set of words is a constituent exactly when it is a catena that contains the dependents of each
of its words. -/
theorem isConstituent_iff : IsConstituent s ↔ IsCatena s ∧ ∀ ⦃a b⦄, a ∈ s → a ⋖ b → b ∈ s := by
  refine ⟨fun h ↦ ⟨h.isCatena, ?_⟩, fun ⟨hs, h⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := h
    exact fun _ _ hb hbc ↦ hb.trans hbc.le
  · obtain ⟨-, r, hr, hrs⟩ := isCatena_iff.1 hs
    refine ⟨r, Set.Subset.antisymm (fun b hb ↦ ?_) hrs⟩
    induction b using WellFoundedLT.induction with
    | _ b ih =>
      obtain rfl | hlt := (Set.mem_Ici.1 hb).eq_or_lt
      · exact hr
      · have hp := Order.pred_covBy_of_not_isMin hlt.not_isMin
        exact h (ih _ hp.lt (Order.le_pred_of_lt hlt)) hp

/-- A set of words is a catena exactly when it is what is left of a constituent once the
constituents of some of its words other than the root are taken out. Taking out a word without its
dependents need not leave a catena. -/
theorem isCatena_iff_exists_sdiff :
    IsCatena s ↔ ∃ a, ∃ t ⊆ Set.Ioi a, s = Set.Ici a \ ⋃ b ∈ t, Set.Ici b := by
  rw [isCatena_iff]
  constructor
  · rintro ⟨hs, a, ha, hmin⟩
    refine ⟨a, Set.Ioi a \ s, Set.sdiff_subset, Set.Subset.antisymm (fun x hx ↦ ⟨hmin hx, ?_⟩)
      fun x hx ↦ by_contra fun hxs ↦ hx.2 ?_⟩
    · simp only [Set.mem_iUnion, not_exists]
      exact fun r hr h ↦ hr.2 (hs.out ha hx ⟨hr.1.le, h⟩)
    · exact Set.mem_biUnion ⟨hx.1.lt_of_ne fun h ↦ hxs (h ▸ ha), hxs⟩ Set.self_mem_Ici
  · rintro ⟨a, t, ht, rfl⟩
    refine ⟨⟨fun x hx y hy z hz ↦ ⟨hx.1.trans hz.1, fun h ↦ hy.2 ?_⟩⟩,
      a, ⟨le_rfl, fun h ↦ ?_⟩, fun x hx ↦ hx.1⟩
    · simp only [Set.mem_iUnion] at h ⊢
      exact h.imp fun r ⟨hr, h⟩ ↦ ⟨hr, le_trans h hz.2⟩
    · simp only [Set.mem_iUnion] at h
      obtain ⟨r, hr, h⟩ := h
      exact (ht hr).not_ge h

omit [Finite α] in
theorem IsCatena.inter (hs : IsCatena s) (ht : IsCatena t) (h : (s ∩ t).Nonempty) :
    IsCatena (s ∩ t) :=
  SimpleGraph.isPiSystem_induce_connected_iff.2
    (SimpleGraph.isAcyclic_hasse_of_predOrder α).isBlockGraph s hs t ht h

instance [DecidableLE α] [Fintype α] [DecidableEq α] (s : Finset α) :
    Decidable (IsCatena (s : Set α)) :=
  decidable_of_iff ((∀ a ∈ s, ∀ b ∈ s, ∀ c, a ≤ c → c ≤ b → c ∈ s) ∧ ∃ r ∈ s, ∀ v ∈ s, r ≤ v) <| by
    simp [isCatena_iff, Set.ordConnected_def, Set.subset_def, IsLeast, mem_lowerBounds]

/-- A tree has `∑ v, f v` catenae, where `f v`, the number of those with root `v`, is the product of
`f w + 1` over the dependents `w` of `v`: the catena leaves `w` out or goes on from it. -/
theorem card_isCatena [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] [DecidableLE α]
    {f : α → ℕ} (hf : ∀ v, f v = ∏ w with v ⋖ w, (f w + 1)) :
    #{s : Finset α | IsCatena (s : Set α)} = ∑ v, f v := by
  classical
  rw [← Order.card_ordConnected_exists_isLeast (f := f) hf]
  exact congrArg card (filter_congr fun s _ ↦ by rw [isCatena_iff])

omit [Finite α] [PredOrder α] in
/-- A tree has as many constituents as words. -/
theorem card_isConstituent [Fintype α] [DecidableEq α] [DecidableLE α]
    [DecidablePred fun s : Finset α ↦ IsConstituent (s : Set α)] :
    #{s : Finset α | IsConstituent (s : Set α)} = Fintype.card α := by
  classical
  refine (card_bij (fun v _ ↦ ({w | v ≤ w} : Finset α))
    (fun v _ ↦ mem_filter.2 ⟨mem_univ _, v, by ext; simp⟩) (fun v _ w _ h ↦ ?_) fun s hs ↦ ?_).symm
  · exact Set.Ici_injective (by ext x; simpa using Finset.ext_iff.1 h x)
  · obtain ⟨v, hv⟩ := (mem_filter.1 hs).2
    exact ⟨v, mem_univ v, by ext x; simpa using Set.ext_iff.1 hv x⟩

/-- A set of words is a catena exactly when one and only one of its words has no head in the set. -/
theorem isCatena_iff_existsUnique : IsCatena s ↔ ∃! v, v ∈ s ∧ ∀ u ∈ s, ¬ u ⋖ v := by
  rw [isCatena_iff]
  refine ⟨fun ⟨hs, r, hr, hrs⟩ ↦ ⟨r, ⟨hr, fun u hu h ↦ h.lt.not_ge (hrs hu)⟩, fun v ⟨hv, h⟩ ↦ ?_⟩,
    fun ⟨r, ⟨hr, _⟩, huniq⟩ ↦ ?_⟩
  · by_contra hne
    have hlt := (hrs hv).lt_of_ne' hne
    have hp := Order.pred_covBy_of_not_isMin hlt.not_isMin
    exact h _ (hs.out hr hv ⟨Order.le_pred_of_lt hlt, hp.le⟩) hp
  · have key : ∀ x ∈ s, r ≤ x ∧ ∀ y, r ≤ y → y ≤ x → y ∈ s := fun x ↦ by
      induction x using WellFoundedLT.induction with
      | _ x ih =>
      intro hx
      by_cases h : ∀ u ∈ s, ¬ u ⋖ x
      · obtain rfl := huniq x ⟨hx, h⟩
        exact ⟨le_rfl, fun y h₁ h₂ ↦ h₁.antisymm h₂ ▸ hx⟩
      · push Not at h
        obtain ⟨u, hu, hux⟩ := h
        obtain ⟨h₁, h₂⟩ := ih u hux.lt hu
        refine ⟨h₁.trans hux.le, fun y hy hyx ↦ ?_⟩
        obtain rfl | hyx := hyx.eq_or_lt
        exacts [hx, h₂ y hy (hux.pred_eq ▸ Order.le_pred_of_lt hyx)]
    exact ⟨⟨fun a ha b hb c hc ↦ (key b hb).2 c ((key a ha).1.trans hc.1) hc.2⟩,
      r, hr, fun x hx ↦ (key x hx).1⟩

/-- A set of words is a catena exactly when it holds one arc fewer than words. -/
theorem isCatena_iff_card_arcs [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)]
    {s : Finset α} : IsCatena (s : Set α) ↔
      #{a ∈ arcs α | a.1 ∈ s ∧ a.2 ∈ s} + 1 = #s := by
  have h : #{a ∈ arcs α | a.1 ∈ s ∧ a.2 ∈ s} =
      #{v ∈ s | ¬ ∀ u ∈ s, ¬ u ⋖ v} := by
    refine card_bij (fun a _ ↦ a.2) (fun a ha ↦ ?_) (fun a ha b hb e ↦ ?_) fun v hv ↦ ?_
    · simp only [mem_filter, mem_arcs] at ha ⊢
      exact ⟨ha.2.2, fun h ↦ h _ ha.2.1 ha.1⟩
    · simp only [mem_filter, mem_arcs] at ha hb
      exact Prod.ext (ha.1.pred_eq.symm.trans ((congrArg _ e).trans hb.1.pred_eq)) e
    · simp only [mem_filter, not_forall, not_not] at hv
      obtain ⟨hv, u, hu, huv⟩ := hv
      exact ⟨(u, v), by simp [hu, hv, huv], rfl⟩
  rw [isCatena_iff_existsUnique, h, ← card_filter_add_card_filter_not (s := s)
    (fun v ↦ ∀ u ∈ s, ¬ u ⋖ v), add_comm, Nat.add_right_cancel_iff, eq_comm, card_eq_one]
  simp [Finset.eq_singleton_iff_unique_mem, ExistsUnique]

end DependencyGrammar
