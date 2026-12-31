/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Order.UpperLower.Basic
public import Linglib.Semantics.Reference.Definite.Use
public import Linglib.Syntax.Category.Determiner.Basic

/-!
# The strengths of an article

A definite article has one of two *strengths*. The weak article presupposes uniqueness and the
strong article familiarity. German contracts the weak article with a preposition, as in *vom*, and
not the strong one, as in *von dem*.

Each use of a definite calls for one of the two strengths, and an article *marks* a strength if it
has a use that calls for the strength. The weak article of German and Fering has the situational
uses and part-whole bridging, and the strong article has the anaphoric use and relational bridging.
English *the* marks both strengths and is *syncretic*.

## Main definitions

* `Definite.Strength`: the strength of a definite article.
* `Definite.Use.strength`: the strength that a use calls for.
* `Article.strengths`: the strengths an article marks.
* `Determiner.Entry.strengths`, `Determiner.Entry.IsSyncretic`: the strengths of an entry, and an
  entry that marks both.
* `Determiner.Inventory.strengths`, `Determiner.Inventory.IsSyncretic`: the strengths the entries
  of an inventory mark, and an inventory with a syncretic entry.

## Implementation notes

Uniqueness is ordered below familiarity, since the strong article narrows the weak one.

Whether an article has every use that its strengths call for is an empirical question about the
article. A demonstrative marks no strength, since whether a language's demonstrative is obligatory
in a definite use follows from a theory of competition between forms, as in Jenks's account of
Mandarin.

## References

* [schwarz-2009]
* [schwarz-2013]
* [jenks-2018]
* [moroney-2021]
* [patel-grosz-grosz-2017]
-/

@[expose] public section

/-! ### The strengths -/

namespace Definite

/-- A definite article's strength is uniqueness, which the weak article presupposes, or
familiarity, which the strong article presupposes ([schwarz-2009]). -/
inductive Strength where
  | uniqueness
  | familiarity
  deriving DecidableEq, Repr, Fintype

/-- The strong article is the weak article over a narrowed restrictor (`Definite.anaphoric`), so
the strengths form the chain uniqueness < familiarity. -/
instance : LinearOrder Strength := LinearOrder.lift' Strength.ctorIdx (by decide)

theorem Strength.isUpperSet_iff {s : Set Strength} :
    IsUpperSet s ↔ (.uniqueness ∈ s → .familiarity ∈ s) :=
  ⟨fun h hu ↦ h (by decide) hu, fun h a b hab ha ↦ by
    cases a <;> cases b
    exacts [ha, h ha, absurd hab (by decide), ha]⟩

/-- Part–whole bridging calls for the weak article and relational bridging for the strong one
([schwarz-2009]). -/
def Bridging.strength : Bridging → Strength
  | .partWhole  => .uniqueness
  | .relational => .familiarity

/-- The anaphoric use calls for the strong article, the situational uses for the weak one, and a
bridging use for the strength of its relation ([schwarz-2009], [schwarz-2013]). -/
def Use.strength : Use → Strength
  | .anaphoric => .familiarity
  | .immediateSituation | .largerSituation => .uniqueness
  | .bridging b => b.strength

end Definite

/-! ### The strengths that a determiner marks -/

/-- The strengths an article marks are those its uses call for. A syncretic article such as
English *the* marks both, and a weak or strong article marks one. -/
def Article.strengths (a : Article) : Finset Definite.Strength :=
  a.uses.image Definite.Use.strength

namespace Determiner

namespace Entry

variable (e : Entry)

/-- The strengths an entry marks are an article's; a demonstrative, quantifier, or possessive
marks none by its lexicon. -/
def strengths : Finset Definite.Strength := e.uses.image Definite.Use.strength

@[simp] theorem strengths_article (a : Article) : (article a).strengths = a.strengths := rfl

@[simp] theorem strengths_demonstrative (d : DemonstrativePronoun) :
    (demonstrative d).strengths = ∅ := rfl

@[simp] theorem strengths_quantifier (q : QuantificationalDeterminer) :
    (quantifier q).strengths = ∅ := rfl

@[simp] theorem strengths_possessive (p : PossessiveDeterminer) :
    (possessive p).strengths = ∅ := rfl

/-- An entry is syncretic when it marks both strengths, as English *the* does. -/
def IsSyncretic : Prop := e.strengths = Finset.univ

instance : Decidable e.IsSyncretic := inferInstanceAs (Decidable (_ = _))

end Entry

namespace Inventory

variable (ds : Inventory)

/-- The strengths an inventory marks are those its entries mark. -/
def strengths : Finset Definite.Strength := (ds.map Entry.strengths).toFinset.biUnion id

variable {ds} in
theorem mem_strengths {p : Definite.Strength} :
    p ∈ ds.strengths ↔ ∃ e ∈ ds, p ∈ e.strengths := by
  simp [strengths]

/-- An inventory is syncretic when a single entry marks both strengths. -/
def IsSyncretic : Prop := ∃ e ∈ ds, e.IsSyncretic

instance : Decidable ds.IsSyncretic := inferInstanceAs (Decidable (∃ e ∈ ds, e.IsSyncretic))

end Inventory

end Determiner
