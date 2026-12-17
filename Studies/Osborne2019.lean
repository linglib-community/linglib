module

public import Linglib.Syntax.DependencyGrammar.Catena
public import Linglib.Syntax.DependencyGrammar.Stemma
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Osborne (2019): A Dependency Grammar of English

[osborne-2019] describes the words of a sentence by two orders, precedence and dominance. This file
formalizes the units of structure that the two orders define and the conditions that the book's
account of ellipsis states in terms of them.

A *string* is a set of words continuous with respect to precedence, and a *catena* one continuous
with respect to dominance. A *component* is both, and a *constituent* is a word together with all
the words it dominates. The book sets the number of units of each kind in a sentence against the
$2^n - 1$ combinations of its $n$ words. There are as many constituents as words. The number of
catenae is a sum over the words, in which the catenae with root $v$ number $∏ (f(w) + 1)$ over the
dependents $w$ of $v$, where $f(w)$ is the number with root $w$.

In an instance of ellipsis some words of a full structure are elided. A *remnant* is overt material
dominated by elided material. The book states two conditions: the elided words form a catena, and
every remnant is a constituent. The remnants of a catena are the yields of the words outside it
whose heads are inside it, so the first condition implies the second. The second holds exactly when
the elided words contain every word that lies between two of them in the order of dominance. The
conditions therefore coincide for elided words that have a root among them, and differ for others:
with *Insurance* and *possible* elided from *Insurance for everyone is possible*, the one remnant is
the constituent *for everyone*, and the elided words are not a catena.

## Implementation notes

The trees are unlabelled, with function words as heads, as the book draws them. Elided words are
nodes of the tree, as the book assumes.

Remnants are counted one by one in the book, *who* and *for what* being two. A remnant is here a
largest catena among the overt words that elided words dominate.

The components of *Counting the number of catenae can be tedious* are counted as the definition
gives them, *the number* included.

## TODO

* The acceptability of the book's ellipses, as example data paired with the two conditions.
* Risen and rising catenae, and the book's valency frames.

## References

* [osborne-2019]
-/

@[expose] public section

namespace Osborne2019

open DependencyGrammar Finset Relation
open Stemma (node leaf)

/-! ### Units of structure -/

section Units

variable {n : ℕ} {G : Digraph (Fin n)} {s : Set (Fin n)}

/-- A string is a nonempty set of words continuous with respect to precedence. -/
def IsString (s : Set (Fin n)) : Prop := s.Nonempty ∧ s.OrdConnected

instance (s : Finset (Fin n)) : Decidable (IsString (n := n) s) :=
  decidable_of_iff (s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ c, a ≤ c → c ≤ b → c ∈ s) <| by
    simp [IsString, Set.ordConnected_def, Set.subset_def]

/-- A component is a catena that is a string. -/
def IsComponent (G : Digraph (Fin n)) (s : Set (Fin n)) : Prop := G.IsCatena s ∧ IsString s

-- strings and catenae are the connected sets of the two orders
theorem isString_iff_connected : IsString s ↔ ((SimpleGraph.hasse (Fin n)).induce s).Connected :=
  SimpleGraph.induce_hasse_connected_iff_of_linearOrder.symm

-- in a projective tree every constituent is a component
theorem isComponent_of_isConstituent (hP : G.IsProjective) (h : G.IsConstituent s) :
    IsComponent G s := by
  refine ⟨h.isCatena, ?_⟩
  obtain ⟨v, rfl⟩ := h
  exact ⟨⟨v, .refl⟩, hP v⟩

end Units

/-! ### Counting units, section 4.4 -/

/-- The unlabelled digraph of a stemma. -/
abbrev tree (s : Stemma Unit String) : Digraph (Fin s.size) := s.toGraph.unlabelled

theorem isBranching_tree (s : Stemma Unit String) : (tree s).IsBranching :=
  s.isArborescence_toGraph.toIsBranching

/-- (6): *Catenae are everywhere*. -/
def everywhere : Stemma Unit String := node "are" [((), leaf "Catenae")] [((), leaf "everywhere")]

/-- (7): *Insurance for everyone is possible*. -/
def insurance : Stemma Unit String :=
  node "is" [((), node "Insurance" [] [((), node "for" [] [((), leaf "everyone")])])]
    [((), leaf "possible")]

/-- (8): *Counting the number of catenae can be tedious*. -/
def counting : Stemma Unit String :=
  node "can"
    [((), node "Counting" [] [((), node "number" [((), leaf "the")]
      [((), node "of" [] [((), leaf "catenae")])])])]
    [((), node "be" [] [((), leaf "tedious")])]

theorem card_isCatena_everywhere :
    #{s : Finset (Fin everywhere.size) | (tree everywhere).IsCatena s} = 6 :=
  ((isBranching_tree _).card_isCatena (f := ![1, 4, 1]) (by decide)).trans (by decide)

theorem card_isCatena_insurance :
    #{s : Finset (Fin insurance.size) | (tree insurance).IsCatena s} = 15 :=
  ((isBranching_tree _).card_isCatena (f := ![3, 2, 1, 8, 1]) (by decide)).trans (by decide)

/-- The eight words of *Counting the number of catenae can be tedious* form 44 catenae. -/
theorem card_isCatena_counting :
    #{s : Finset (Fin counting.size) | (tree counting).IsCatena s} = 44 :=
  ((isBranching_tree _).card_isCatena (f := ![7, 1, 6, 2, 1, 24, 2, 1]) (by decide)).trans
    (by decide)

theorem card_isConstituent_tree (s : Stemma Unit String) :
    #{t : Finset (Fin s.size) | (tree s).IsConstituent t} = s.size :=
  (isBranching_tree s).card_isConstituent.trans (Fintype.card_fin _)

instance (s : Stemma Unit String) (t : Finset (Fin s.size)) : Decidable (IsComponent (tree s) t) :=
  decidable_of_iff (#{a ∈ (tree s).arcs | a.1 ∈ t ∧ a.2 ∈ t} + 1 = #t ∧ IsString (n := s.size) t)
    (and_congr_left' (isBranching_tree s).isCatena_iff_card_arcs.symm)

theorem card_isComponent_insurance :
    #{s : Finset (Fin insurance.size) | IsComponent (tree insurance) s} = 11 := by
  decide

theorem card_isComponent_counting :
    #{s : Finset (Fin counting.size) | IsComponent (tree counting) s} = 23 := by
  decide

/-! ### Ellipsis, section 12.3 -/

section Ellipsis

variable {V : Type*} {G : Digraph V} {s t : Set V}

/-- The overt words dominated by a word of the elided set `s`. -/
def overtBelow (G : Digraph V) (s : Set V) : Set V := {v | v ∉ s ∧ ∃ u ∈ s, G.Reachable u v}

/-- A remnant of the ellipsis of `s` is a largest catena among the overt words that the elided words
dominate. -/
def IsRemnant (G : Digraph V) (s t : Set V) : Prop :=
  Maximal (fun t ↦ G.IsCatena t ∧ t ⊆ overtBelow G s) t

/-- The Remnant Condition: a remnant of ellipsis is a constituent. The Catena Condition on `s` is
`G.IsCatena s`. -/
def RemnantCondition (G : Digraph V) (s : Set V) : Prop := ∀ t, IsRemnant G s t → G.IsConstituent t

/-- The set `s` contains every word that lies between two of its words in the order of dominance. -/
def IsConvex (G : Digraph V) (s : Set V) : Prop :=
  ∀ ⦃u v w⦄, u ∈ s → w ∈ s → G.Reachable u v → G.Reachable v w → v ∈ s

theorem IsConvex.reachSet_subset (hs : IsConvex G s) {v : V} (hv : v ∈ overtBelow G s) :
    G.reachSet v ⊆ overtBelow G s := fun _ hw ↦
  let ⟨hvs, u, hu, huv⟩ := hv
  ⟨fun hws ↦ hvs (hs hu hws huv hw), u, hu, huv.trans hw⟩

variable [Finite V] (hB : G.IsBranching)
include hB

/-- When the elided words contain every word between two of them, the remnants are the yields of the
overt words with an elided head. -/
theorem isRemnant_iff (hs : IsConvex G s) :
    IsRemnant G s t ↔ ∃ u ∈ s, ∃ w ∉ s, G.Adj u w ∧ G.reachSet w = t := by
  constructor
  · rintro ⟨⟨hc, hts⟩, hmax⟩
    obtain ⟨-, r, hr, hrt⟩ := hB.isCatena_iff.1 hc
    have grow {v : V} (hv : v ∈ overtBelow G s) (hvr : G.Reachable v r) : G.reachSet v ⊆ t :=
      hmax ⟨G.isCatena_reachSet v, hs.reachSet_subset hv⟩ fun _ hx ↦ hvr.trans (hrt _ hx)
    obtain ⟨hrs, u, hu, hur⟩ := hts hr
    obtain rfl | ⟨p, hup, hpr⟩ := ReflTransGen.cases_tail hur
    · exact absurd hu hrs
    refine ⟨p, by_contra fun hp ↦ ?_, r, hrs, hpr, (grow (hts hr) .refl).antisymm hrt⟩
    exact hB.not_reachable_of_adj hpr (hrt p (grow ⟨hp, u, hu, hup⟩ (.single hpr) .refl))
  · rintro ⟨u, hu, w, hw, huw, rfl⟩
    refine ⟨⟨G.isCatena_reachSet w, hs.reachSet_subset ⟨hw, u, hu, .single huw⟩⟩,
      fun t ⟨hc, hts⟩ hwt x hx ↦ ?_⟩
    obtain ⟨ht, r, hr, hrt⟩ := hB.isCatena_iff.1 hc
    obtain rfl | ⟨p, hrp, hpw⟩ := ReflTransGen.cases_tail (hrt w (hwt .refl))
    · exact hrt x hx
    · obtain rfl := hB.leftUnique_adj hpw huw
      exact absurd hu (hts (ht hr (hwt .refl) hrp (.single hpw))).1

/-- Every remnant is a constituent exactly when the elided words contain every word that lies
between two of them in the order of dominance. -/
theorem remnantCondition_iff : RemnantCondition G s ↔ IsConvex G s := by
  refine ⟨fun h u v w hu hw huv hvw ↦ by_contra fun hv ↦ ?_, fun hs t ht ↦ ?_⟩
  · have hv' : G.IsCatena {v} ∧ {v} ⊆ overtBelow G s :=
      ⟨G.isCatena_singleton v, Set.singleton_subset_iff.2 ⟨hv, u, hu, huv⟩⟩
    obtain ⟨t, hvt, ht⟩ :=
      (Set.toFinite {t | G.IsCatena t ∧ t ⊆ overtBelow G s}).exists_le_maximal hv'
    obtain ⟨x, rfl⟩ := h t ht
    exact (ht.prop.2 ((hvt rfl : G.Reachable x v).trans hvw)).1 hw
  · obtain ⟨-, -, w, -, -, h⟩ := (isRemnant_iff hB hs).1 ht
    exact ⟨w, h⟩

/-- The elided words form a catena exactly when every remnant is a constituent and one of the elided
words dominates the others. -/
theorem isCatena_iff_remnantCondition : G.IsCatena s ↔
    RemnantCondition G s ∧ ∃ r ∈ s, ∀ v ∈ s, G.Reachable r v := by
  rw [remnantCondition_iff hB]
  exact hB.isCatena_iff

end Ellipsis

/-! ### The book's ellipses -/

instance (s : Stemma Unit String) (t : Finset (Fin s.size)) : Decidable (IsConvex (tree s) t) :=
  decidable_of_iff (∀ u ∈ t, ∀ w ∈ t, ∀ v, (tree s).Reachable u v → (tree s).Reachable v w → v ∈ t)
    ⟨fun h _ _ _ hu hw ↦ h _ hu _ hw _, fun h _ hu _ hw _ ↦ h hu hw⟩

/-- (8) of chapter 12: *Who is waiting for what?*, with *is waiting* elided. -/
def sluice : Stemma Unit String :=
  node "is" [((), leaf "Who")] [((), node "waiting" [] [((), node "for" [] [((), leaf "what")])])]

/-- (9) of chapter 12: *someone you know is waiting for me, too*, with *waiting for me* elided. -/
def vpEllipsis : Stemma Unit String :=
  node "is" [((), node "someone" [] [((), node "know" [((), leaf "you")] [])])]
    [((), node "waiting" [] [((), node "for" [] [((), leaf "me")])]), ((), leaf "too")]

/-- (4) of chapter 13: *They should study it*. -/
def fragment : Stemma Unit String :=
  node "should" [((), leaf "They")] [((), node "study" [] [((), leaf "it")])]

-- *is waiting* is a catena, and its remnants are *who* and *for what*
theorem isCatena_sluice :
    (tree sluice).IsCatena ({1, 2} : Finset (Fin sluice.size)) :=
  (isBranching_tree _).isCatena_iff_card_arcs.2 (by decide)

theorem isRemnant_sluice {t : Set (Fin sluice.size)} :
    IsRemnant (tree sluice) ({1, 2} : Finset (Fin sluice.size)) t ↔
      t = ({0} : Finset (Fin sluice.size)) ∨ t = ({3, 4} : Finset (Fin sluice.size)) := by
  have h₀ : (tree sluice).reachSet 0 = ({0} : Finset (Fin sluice.size)) := Set.ext (by decide)
  have h₃ : (tree sluice).reachSet 3 = ({3, 4} : Finset (Fin sluice.size)) := Set.ext (by decide)
  have h : ∀ w, (∃ u ∈ ({1, 2} : Finset (Fin sluice.size)),
      w ∉ ({1, 2} : Finset (Fin sluice.size)) ∧ (tree sluice).Adj u w) ↔ w = 0 ∨ w = 3 := by decide
  rw [isRemnant_iff (isBranching_tree _) (by decide), ← h₀, ← h₃]
  constructor
  · rintro ⟨u, hu, w, hw, huw, rfl⟩
    exact ((h w).1 ⟨u, hu, hw, huw⟩).imp (by rintro rfl; rfl) (by rintro rfl; rfl)
  · rintro (rfl | rfl)
    · obtain ⟨u, hu, hw, huw⟩ := (h 0).2 (.inl rfl)
      exact ⟨u, hu, 0, hw, huw, rfl⟩
    · obtain ⟨u, hu, hw, huw⟩ := (h 3).2 (.inr rfl)
      exact ⟨u, hu, 3, hw, huw, rfl⟩

-- the overt *someone you know is* and *too* are not dominated by *waiting for me*: no remnants
theorem overtBelow_vpEllipsis :
    overtBelow (tree vpEllipsis) ({4, 5, 6} : Finset (Fin vpEllipsis.size)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun v ⟨hv, u, hu, huv⟩ ↦
    (by decide : ∀ v, v ∉ ({4, 5, 6} : Finset (Fin vpEllipsis.size)) →
      ∀ u ∈ ({4, 5, 6} : Finset (Fin vpEllipsis.size)), ¬ (tree vpEllipsis).Reachable u v)
      v hv u hu huv

-- the answer fragment *study*, with *they should … it* elided, violates both conditions
theorem fragment_study :
    ¬ (tree fragment).IsCatena ({0, 1, 3} : Finset (Fin fragment.size)) ∧
      ¬ RemnantCondition (tree fragment) ({0, 1, 3} : Finset (Fin fragment.size)) :=
  ⟨fun h ↦ absurd ((isBranching_tree _).isCatena_iff_card_arcs.1 h) (by decide),
    fun h ↦ absurd ((remnantCondition_iff (isBranching_tree _)).1 h) (by decide)⟩

theorem fragment_study_it :
    (tree fragment).IsCatena ({0, 1} : Finset (Fin fragment.size)) :=
  (isBranching_tree _).isCatena_iff_card_arcs.2 (by decide)

/-- With *Insurance* and *possible* elided from *Insurance for everyone is possible*, every remnant
is a constituent and the elided words are not a catena. -/
theorem remnantCondition_insurance :
    RemnantCondition (tree insurance) ({0, 4} : Finset (Fin insurance.size)) ∧
      ¬ (tree insurance).IsCatena ({0, 4} : Finset (Fin insurance.size)) :=
  ⟨(remnantCondition_iff (isBranching_tree _)).2 (by decide),
    fun h ↦ absurd ((isBranching_tree _).isCatena_iff_card_arcs.1 h) (by decide)⟩

end Osborne2019
