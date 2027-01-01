module

public import Linglib.Morphology.DistributedMorphology.Neighborhood
public import Linglib.Morphology.Exponence.SubsetRule
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Vocabulary Insertion

A Vocabulary Item is a rule of the Subset Principle whose contexts are neighborhoods. It pairs an
exponent with its site, the finite set of positioned features the item mentions, `(0, f)` for a
feature it spells out at its own terminal and `(i, f)` for one it requires of the terminal at offset
`i`, its contextual environment `/ __ ]X]`. An item applies in a neighborhood that bears every
positioned feature of its site, so one item is more specific than another exactly when its site is
larger. Form and meaning share the type, an
alloseme being an item whose exponent is a denotation (`DistributedMorphology/Allosemy.lean`). The
items of List 2 compete for insertion at each terminal, and the Subset Principle picks the
applicable item whose site is largest. The competition is the shared exponence engine's selection
by specificity, so it inherits that engine's laws: deleting features changes the winner only if it
deletes one that the winning item mentions, and an antihomophonous vocabulary realizes no ABA
pattern across nested neighborhoods.

## Main definitions

* `DistributedMorphology.VocabularyItem`: a rule of exponence specified for a neighborhood;
  `fs ⟷ e` is the context-free item spelling out the finite set `fs`.
* `DistributedMorphology.Neighborhood.specificity`: the number of features on the focus terminal,
  then the number on the other terminals.
* `DistributedMorphology.winner?`, `DistributedMorphology.subsetPrinciple`: the Subset
  Principle's winning item and its exponent.

## Main statements

* `DistributedMorphology.Neighborhood.specificity_strictMono`: a larger neighborhood is more
  specific.
* `DistributedMorphology.winner?_isElsewhereWinner`: the winner is an Elsewhere winner of the
  shared core.
* `DistributedMorphology.winner?_eq_head?_applicable`: over a vocabulary listed by non-increasing
  specificity, the winner is the first applicable item.
* `DistributedMorphology.winner?_retreat`: deleting features from the neighborhood can only make
  the winner less specific, retreat to the general case.
* `DistributedMorphology.isContiguous_subsetPrinciple`: an antihomophonous vocabulary realizes
  contiguous patterns over neighborhoods ordered by inclusion.
* `DistributedMorphology.exists_not_isContextFree_of_subsetPrinciple_ne`: a terminal that gets
  different exponents in two environments is realized by a Vocabulary with a contextual item.

## References

* [halle-marantz-1993]
* [halle-1997]
* [mcginnis-2013]
* [arregi-nevins-2012]
* [noyer-1998]
-/

@[expose] public section

namespace DistributedMorphology

open Morphology

/-! ### Vocabulary Items -/

/-- A Vocabulary Item is a rule of exponence specified for a neighborhood, its site: the features it
spells out at offset `0` and those it requires of the terminals at other offsets. -/
abbrev VocabularyItem (F E : Type*) := SubsetRule (Neighborhood F) E

variable {F E : Type*}

/-- The context-free item spelling out the features `fs` at its own terminal. -/
def VocabularyItem.ofFeatures (fs : Finset F) (e : E) : VocabularyItem F E := ⟨.ofBundle 0 fs, e⟩

/-- `fs ⟷ e` is the context-free Vocabulary Item spelling out `fs` as `e`. -/
scoped infixr:25 " ⟷ " => VocabularyItem.ofFeatures

namespace VocabularyItem

variable {fs : Finset F} {e : E} {i : VocabularyItem F E} {n n' : Neighborhood F}

@[simp] theorem features_ofFeatures : (fs ⟷ e).features = .ofBundle 0 fs := rfl

@[simp] theorem exponent_ofFeatures : (fs ⟷ e).exponent = e := rfl

/-- An item is context-free when its site mentions its own terminal only, so that it has no
context of insertion. -/
def IsContextFree (i : VocabularyItem F E) : Prop := ∀ x ∈ i.features, x.1 = 0

theorem isContextFree_ofFeatures (fs : Finset F) (e : E) : (fs ⟷ e).IsContextFree :=
  fun _ hx ↦ (Neighborhood.mem_ofBundle.1 hx).1

/-- A context-free item applies by the terminal alone. -/
theorem IsContextFree.applies_iff_focus (hi : i.IsContextFree) : Applies i n ↔ Applies i n.focus :=
  ⟨fun h _ hx ↦ Neighborhood.mem_focus.2 ⟨h hx, hi _ hx⟩, fun h ↦ h.trans n.focus_subset⟩

theorem IsContextFree.applies_congr (hi : i.IsContextFree) (h : n.focus = n'.focus) :
    Applies i n ↔ Applies i n' := by
  rw [hi.applies_iff_focus, h, ← hi.applies_iff_focus]

end VocabularyItem

/-! ### Specificity -/

/-- The specificity of a neighborhood counts the features on the focus terminal, then those on the
others. As the score of an item's site it lets the terminal's features decide, since the Subset
Principle chooses the item matching most of them ([halle-1997]), and lets the context break ties
([mcginnis-2013]). -/
def Neighborhood.specificity (n : Neighborhood F) : ℕ ×ₗ ℕ :=
  toLex ((n.filter (·.1 = 0)).card, (n.filter (·.1 ≠ 0)).card)

theorem Neighborhood.specificity_strictMono :
    StrictMono (specificity : Neighborhood F → ℕ ×ₗ ℕ) := by
  classical
  intro n n' h
  have h₀ := Finset.filter_subset_filter (·.1 = 0) h.subset
  have h₁ := Finset.filter_subset_filter (·.1 ≠ 0) h.subset
  refine Prod.Lex.toLex_lt_toLex.mpr ((Finset.card_le_card h₀).lt_or_eq.imp id fun heq ↦
    ⟨heq, Finset.card_lt_card (h₁.ssubset_of_ne fun h₂ ↦ h.ne ?_)⟩)
  rw [← Finset.filter_union_filter_not_eq (·.1 = 0) n,
    ← Finset.filter_union_filter_not_eq (·.1 = 0) n',
    Finset.eq_of_subset_of_card_le h₀ heq.ge]
  exact congrArg (_ ∪ · : Finset _ → Finset _) h₂

/-! ### The Subset Principle -/

section SubsetPrinciple

variable [DecidableEq F] {items : RuleSet (VocabularyItem F E)}
  {n n' : Neighborhood F} {i i' : VocabularyItem F E} {e : E}

/-- The Subset Principle's winning item is the applicable item whose site has the greatest
`specificity`, the earliest under ties. -/
def winner? (items : RuleSet (VocabularyItem F E)) (n : Neighborhood F) :
    Option (VocabularyItem F E) :=
  items.selectBy (Neighborhood.specificity ∘ SubsetRule.features) n

/-- The **Subset Principle** yields the exponent of the most specific item whose site the
neighborhood contains, and `none` iff no item applies. -/
def subsetPrinciple (items : RuleSet (VocabularyItem F E)) (n : Neighborhood F) :
    Option E :=
  items.realize (Neighborhood.specificity ∘ SubsetRule.features) n

theorem subsetPrinciple_winner_mem (h : subsetPrinciple items n = some e) :
    ∃ i ∈ items, i.exponent = e ∧ Applies i n := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, RuleSet.selectMinimal_mem hi, rfl, RuleSet.selectMinimal_applies hi⟩

theorem winner?_isSome_iff : (winner? items n).isSome ↔ ∃ i ∈ items, Applies i n :=
  RuleSet.selectMinimal_isSome_iff

/-- On a vocabulary listed by non-increasing specificity, the winner is the first applicable
item. -/
theorem winner?_eq_head?_applicable
    (h : items.Pairwise fun i j ↦ j.features.specificity ≤ i.features.specificity) :
    winner? items n = (items.applicable n).head? :=
  RuleSet.selectBy_eq_head?_applicable h

theorem subsetPrinciple_eq_map_winner? :
    subsetPrinciple items n = (winner? items n).map (·.exponent) := rfl

theorem subsetPrinciple_eq_head?_applicable
    (h : items.Pairwise fun i j ↦ j.features.specificity ≤ i.features.specificity) :
    subsetPrinciple items n = ((items.applicable n).head?).map (·.exponent) := by
  rw [subsetPrinciple_eq_map_winner?, winner?_eq_head?_applicable h]

/-- A Vocabulary of context-free items inserts by the terminal alone. -/
theorem subsetPrinciple_factorsThrough_focus (h : ∀ i ∈ items, i.IsContextFree) :
    (subsetPrinciple items).FactorsThrough Neighborhood.focus :=
  RuleSet.realizeMinimal_factorsThrough fun i hi _ _ hf ↦ (h i hi).applies_congr hf

/-- Contextual allomorphy needs a contextual item: where one terminal gets different exponents in
two environments, some item's site mentions another terminal. -/
theorem exists_not_isContextFree_of_subsetPrinciple_ne (hf : n.focus = n'.focus)
    (hne : subsetPrinciple items n ≠ subsetPrinciple items n') :
    ∃ i ∈ items, ¬ i.IsContextFree := by
  by_contra! h
  exact hne (subsetPrinciple_factorsThrough_focus h hf)

/-- The winner is an Elsewhere winner of the shared core. -/
theorem winner?_isElsewhereWinner (h : winner? items n = some i) :
    items.IsElsewhereWinner applySet n i :=
  SubsetRule.selectBy_isElsewhereWinner Neighborhood.specificity_strictMono h

theorem winner?_eq_of_subset (hsub : n' ⊆ n) (h : winner? items n = some i) (hi : Applies i n') :
    winner? items n' = some i :=
  RuleSet.selectBy_eq_some_of_applies (fun r _ hr ↦ r.monotone_applies hsub hr) h hi

/-- **Retreat to the general case.** Deleting features from a neighborhood can only make the winner
weakly less specific, so Impoverishment that only deletes yields syncretism with a more general
exponent. Impoverishment followed by a redundancy rule, which inserts the unmarked value of a
deleted feature ([noyer-1998]), can also yield a more specific one. -/
theorem winner?_retreat (hsub : n' ⊆ n) (h' : winner? items n' = some i') :
    ∃ i, winner? items n = some i ∧ i'.features.specificity ≤ i.features.specificity := by
  have hi' : Applies i' n := i'.monotone_applies hsub (RuleSet.selectMinimal_applies h')
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
    (winner?_isSome_iff.mpr ⟨i', RuleSet.selectMinimal_mem h', hi'⟩)
  exact ⟨i, hi, RuleSet.le_of_selectBy_eq_some (f := Neighborhood.specificity ∘ SubsetRule.features)
    hi (RuleSet.selectMinimal_mem h') hi'⟩

/-- An antihomophonous vocabulary realizes no ABA pattern over neighborhoods ordered by inclusion:
an exponent inserted at two nested neighborhoods is inserted at every neighborhood between
them. -/
theorem isContiguous_subsetPrinciple (hv : items.Antihomophonous) :
    IsContiguous (subsetPrinciple items) :=
  SubsetRule.isContiguous_realize hv

end SubsetPrinciple

end DistributedMorphology
