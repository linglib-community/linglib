/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Image
public import Linglib.Semantics.Reference.Definiteness
public import Linglib.Semantics.Reference.Definite.Use
public import Linglib.Syntax.Category.Determiner.Quantificational
public import Linglib.Syntax.Category.Pronoun.Demonstrative
public import Linglib.Syntax.Number.Basic

/-!
# Determiners

A *determiner* is an article, a demonstrative, a quantificational determiner, or a possessive, and
the *inventory* of a language is a list of them.

The records hold what a descriptive grammar states of a form. An article records the degrees of
definiteness it marks, the number it selects, and the uses of a definite description it expones,
among the anaphoric use, the two situational uses, and the two bridging uses that Hawkins
distinguishes. A demonstrative is a demonstrative pronoun used before a noun, a proform whose
deictic content is the person feature value of the referents in whose vicinity it locates its
referent, [+speaker] for English *this*. A quantificational determiner records its readings.

## Main definitions

* `Article`, `PossessiveDeterminer`: the records of an article and of a possessive determiner. A
  demonstrative is a `DemonstrativePronoun`.
* `Determiner.Entry`: a determiner of one of the four kinds, with `Determiner.Entry.kind` and
  `Determiner.Entry.Selects`.
* `Determiner.Inventory`: the determiners of a language.

## Implementation notes

The records carry no denotation and no classification by a theory of definiteness. Articles,
demonstratives, and possessives denote definite descriptions, a determiner symbol denotes a
generalized quantifier, and the strengths of Schwarz are read off an article's uses; each is defined
in the semantics.

An inventory is a type synonym of `List Determiner.Entry` and not an abbreviation, so that its
operations resolve by dot notation; its membership is the list's.

## TODO

* Interrogative and indefinite determiners, *which* and the *some* of *some book*, are proforms of
  the determiner word class as demonstratives are, but an entry has no kind for them. English *some*
  is a quantificational determiner here and the determiner of an indefinite series in the language's
  series table.

## References

* [hawkins-1978]
-/

@[expose] public section

namespace Determiner

/-- An article is exponed by a dedicated morpheme or by a classifier construction. Whether the
form marks definiteness is a matter of the uses it expones, not of its exponent. -/
inductive Exponent where
  /-- A dedicated article morpheme, as English *the* and German *der*. -/
  | dedicatedMorpheme
  /-- A bare classifier phrase, as the Cantonese definite [Clf-N]. -/
  | classifierPhrase
  /-- A numeral-classifier phrase, as the Cantonese indefinite [jat-Clf-N]. -/
  | numeralClassifier
  deriving DecidableEq, Repr

end Determiner

/-! ### The specializations -/

/-- An article is the definite or indefinite determiner. -/
structure Article extends Determiner where
  /-- The degrees of definiteness of the nominals the article can mark: the definite degree for a
  definite article and both indefinite degrees for a plain indefinite one. -/
  definiteness : Finset Definiteness
  /-- The exponent of the article. -/
  exponent : Determiner.Exponent
  /-- The uses of a definite description the article expones, none for an indefinite. -/
  uses : Finset Definite.Use := ∅
  /-- The grammatical number the article selects, or none when it is number-neutral, as English
  *a* selects the singular. -/
  numberRestriction : Option Number := none
  deriving DecidableEq

/-- A possessive determiner denotes a definite through a possession relation. -/
structure PossessiveDeterminer extends Determiner
  deriving DecidableEq, Repr

namespace Determiner

/-! ### Entries -/

/-- An entry is a determiner of one of the four kinds. -/
inductive Entry where
  | article (a : Article)
  | demonstrative (d : DemonstrativePronoun)
  | quantifier (q : QuantificationalDeterminer)
  | possessive (p : PossessiveDeterminer)
  deriving DecidableEq

namespace Entry

/-- The kind of an entry. -/
inductive Kind where
  | article
  | demonstrative
  | quantifier
  | possessive
  deriving DecidableEq, Repr

/-- The kind of an entry. -/
def kind : Entry → Kind
  | .article _ => .article
  | .demonstrative _ => .demonstrative
  | .quantifier _ => .quantifier
  | .possessive _ => .possessive

/-- The degrees of definiteness an entry can mark are an article's; a demonstrative, quantifier,
or possessive marks none by its lexicon. -/
def definiteness : Entry → Finset Definiteness
  | .article a => a.definiteness
  | .demonstrative _ | .quantifier _ | .possessive _ => ∅

/-- The uses of a definite description an entry expones are an article's; a demonstrative,
quantifier, or possessive expones none by its lexicon. -/
def uses : Entry → Finset Definite.Use
  | .article a => a.uses
  | .demonstrative _ | .quantifier _ | .possessive _ => ∅

/-- The grammatical number an entry selects is an article's or a quantifier's restriction; a
demonstrative or possessive selects none. -/
def numberRestriction : Entry → Option Number
  | .article a => a.numberRestriction
  | .quantifier q => q.numberRestriction
  | .demonstrative _ | .possessive _ => none

variable (e : Entry)

/-- An entry applies to a nominal of number `num` when it selects that number or none. -/
def Selects (num : Number) : Prop := ∀ n ∈ e.numberRestriction, n = num

instance (num : Number) : Decidable (e.Selects num) :=
  inferInstanceAs (Decidable (∀ n ∈ e.numberRestriction, n = num))

end Entry

/-! ### Inventories -/

/-- A determiner inventory is the list of a language's determiners. -/
def Inventory := List Entry

namespace Inventory

instance : Membership Entry Inventory := inferInstanceAs (Membership Entry (List Entry))
instance : DecidableEq Inventory := inferInstanceAs (DecidableEq (List Entry))
instance (ds : Inventory) (p : Entry → Prop) [DecidablePred p] : Decidable (∃ e ∈ ds, p e) :=
  List.decidableBEx p ds
instance (ds : Inventory) (p : Entry → Prop) [DecidablePred p] : Decidable (∀ e ∈ ds, p e) :=
  List.decidableBAll p ds

end Inventory

end Determiner
