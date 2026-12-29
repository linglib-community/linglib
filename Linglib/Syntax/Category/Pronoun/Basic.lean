/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Nat
public import Linglib.Data.UD.UPOS
public import Linglib.Data.UD.Features
public import Linglib.Morphology.Inflection.Paradigm.Syncretism
public import Linglib.Morphology.Morph.Basic
public import Linglib.Syntax.Agreement.Features
public import Linglib.Syntax.Case.Basic
public import Linglib.Syntax.Number.Basic
public import Linglib.Syntax.Person.Defs

/-!
# Pronouns

A *pronoun* is an exponent together with the cells of the pronoun paradigm that it fills. A cell is
a bundle of a person, a clusivity, a number, a gender, and a case. Most forms fill one cell, and a
syncretic form several. German *Sie* fills the polite second person in both numbers.

The person, number, gender, and case of a pronoun are those that its cells share. Italian *le* fills
the third person singular feminine dative and the plural feminine accusative, so it is a third
person feminine with no number and no case.

The *strength* of a pronoun is its class in the typology of Cardinaletti and Starke, which orders
clitic, weak, and strong pronouns by structural deficiency.

## Main definitions

* `Pronoun.Strength`: the clitic, weak, and strong classes.
* `Pronoun`: an exponent and the cells it fills.
* `Pronoun.cell`: the features that the cells of a pronoun share.
* `Pronoun.ofTable`: the pronoun of a form in a table with labelled cells.

## Main results

* `Pronoun.cell_ofTable`: a pronoun of a table has the features that the labels of its cells share.

## Implementation notes

A pronoun has no denotation or pronoun type of its own. The kinds of pronoun extend it and supply
them. The cells are labels, and the referential categories they cover are defined separately.

A pronoun is its morphs in surface order, as an adposition and a complementizer are, and its form
is derived from them. A pronoun of one word is one free morph, a noun phrase of two parts such as
*each other* two, and a pronoun built by a marker on a base, as Russian *kto-nibud'* is, the base
with the marker as an affix. A morph bound to a host has a fixed side, so a clitic pronoun that
stands before a finite verb and after an infinitive is written as a free morph, and its class is
recorded as its strength.

## References

* [A. Cardinaletti and M. Starke, *The Typology of Structural Deficiency: A Case Study of the
  Three Classes of Pronouns* (1999)][cardinaletti-starke-1999]
* [H. Jung and K. Migdalski, *Toward a four-way pronoun hierarchy: A view from Slavic*
  (2022)][jung-migdalski-2022]
-/

@[expose] public section

/-! ### Structural deficiency -/

/-- The three pronoun classes of [cardinaletti-starke-1999], ordered by structural deficiency
with the most deficient least. The classes are distributional: stress does not define them. -/
inductive Pronoun.Strength where
  /-- A clitic is a deficient head, adjacent to the verb, clustering, and prosodically dependent,
  as Italian *lo* and French *le*. -/
  | clitic
  /-- A weak pronoun is a deficient phrase, confined to derived positions and not coordinable,
  yet a prosodic word, as German *es* and Italian dative *loro*. -/
  | weak
  /-- A strong pronoun is a phrase that is not deficient. It can be coordinated and modified and can
  stand in peripheral positions, as Italian and French *lui*. -/
  | strong
  deriving DecidableEq, Repr

namespace Pronoun.Strength

/-- The rank of a class in the deficiency order. -/
def toNat : Strength → ℕ
  | .clitic => 0
  | .weak => 1
  | .strong => 2

theorem toNat_injective : Function.Injective toNat := by
  intro a b h; cases a <;> cases b <;> simp_all [toNat]

instance : LinearOrder Strength := LinearOrder.lift' toNat toNat_injective

instance : BoundedOrder Strength where
  bot := .clitic
  bot_le s := by cases s <;> decide
  top := .strong
  le_top s := by cases s <;> decide

end Pronoun.Strength

/-! ### The pronoun -/

/-- A **pronoun** is an exponent with the cells of the paradigm that it fills. -/
@[ext]
structure Pronoun where
  /-- The exponent, in surface order, romanized, or orthographic. -/
  morphs : List Morphology.Morph
  /-- The cells of the pronoun paradigm the form fills, each with the features the paradigm
  labels it by: one for most forms, several for a syncretic one such as English *you*, none where
  they are unrecorded. Tagalog *tayo* fills an inclusive cell and *kami* an exclusive one, and
  English *we* a cell with no clusivity. -/
  cells : Finset Agreement.Features := ∅
  /-- The form in its native script. -/
  script : Option String := none
  /-- The strength class of the series the form belongs to, `none` where it is unrecorded or
  the series has no stable class ([jung-migdalski-2022]). -/
  strength : Option Pronoun.Strength := none

instance : DecidableEq Pronoun := fun _ _ ↦ decidable_of_iff _ Pronoun.ext_iff.symm

namespace Pronoun

variable (p : Pronoun)

/-- The surface form of the exponent in boundary notation. -/
def form : String := Morphology.Morph.surface p.morphs

/-- The features that the cells of a pronoun share. -/
def cell : Agreement.Features := .shared p.cells id

/-- The person that the cells of a pronoun share. -/
def person : Option Person := p.cell.person

/-- The clusivity that the cells of a pronoun share. -/
def clusivity : Option Clusivity := p.cell.clusivity

/-- The number that the cells of a pronoun share. Italian *si*, which is singular and plural, has
none. -/
def number : Option Number := p.cell .number

/-- The gender that the cells of a pronoun share. -/
def gender : Option UD.Gender := p.cell .gender

/-- The case that the cells of a pronoun share. English *you*, which does not distinguish the
nominative from the accusative, has none. -/
def case : Option Case := p.cell .case

/-- The cases of the cells of a pronoun. -/
def cases : Finset Case := p.cells.biUnion fun c ↦ (c .case).toFinset

/-! ### The pronouns of a table -/

section Table

variable {C : Type*} [Fintype C] (label : C → Agreement.Features) (table : C → Finset String)
  (f : String)

/-- The pronoun of the free word `f` of a table, whose cell `c` is labelled `label c`. It fills
every cell that the table gives it. -/
def ofTable : Pronoun :=
  { morphs := [.free f], cells := (Morphology.formCellsOf table f).image label }

@[simp] theorem form_ofTable : (ofTable label table f).form = f :=
  Morphology.Morph.surface_singleton _

@[simp] theorem cell_ofTable :
    (ofTable label table f).cell = .shared (Morphology.formCellsOf table f) label :=
  Agreement.Features.shared_image _ _

end Table

end Pronoun
