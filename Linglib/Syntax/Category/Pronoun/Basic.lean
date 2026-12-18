/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Nat
public import Linglib.Data.UD.UPOS
public import Linglib.Data.UD.Features
public import Linglib.Morphology.Inflection.Paradigm.Morphome
public import Linglib.Morphology.Morph.Basic
public import Linglib.Syntax.Feature.Agreement
public import Linglib.Syntax.Feature.Case.Basic
public import Linglib.Syntax.Feature.Number.Basic
public import Linglib.Syntax.Feature.Person.Defs

/-!
# Pronouns

This file defines the pronoun as a lexical object: a surface form with the cells of the pronoun
paradigm it fills. A cell is a bundle of a person, a clusivity, a number, a gender and a case, as a
grammar's table labels it. Most forms fill one cell, and a syncretic form several: German *Sie*
fills the polite second person in both numbers, and Italian *le* the third person singular feminine
dative and the plural feminine accusative. The person, number, gender and case of a pronoun are
those its cells share, so *le* is a third person feminine with no number and no case. The kinds
extend it, each in its own file: the personal, logophoric, reflexive and reciprocal pronouns, and
the proforms with their interrogative, indefinite and demonstrative kinds. A pronoun has no
denotation or pronoun type of its own; the kind supplies them. The cells are labels: the referential
categories they cover are in `Syntax/Category/Pronoun/Reference.lean`, and its token is in
`Syntax/Category/Pronoun/Word.lean`.

## Main definitions

* `Pronoun.Strength`: the clitic, weak and strong classes of Cardinaletti and Starke, a
  bounded linear order by structural deficiency.
* `Pronoun`: a form and the cells it fills, with its script form and the strength class of its
  series.
* `Pronoun.cell`: the features that the cells of a pronoun share, with `Pronoun.person`,
  `Pronoun.clusivity`, `Pronoun.number`, `Pronoun.gender` and `Pronoun.case` its values.
* `Pronoun.cases`: the cases of the cells of a pronoun.
* `Pronoun.morphs`: the exponent of a pronoun, its form as a single free morph.
* `Pronoun.ofTable label table f`: the pronoun of the form `f`, filling every cell that a table with
  labelled cells gives it.

## Main results

* `Pronoun.cell_ofTable`: a pronoun of a table has the features that the labels of its cells share.

## Implementation notes

A pronoun stores its form as a string, where an adposition or a complementizer stores its morphs
and derives its form from them. The exponent of a pronoun is therefore its form as one free morph,
which does not tell a clitic, a bound pronoun or a noun phrase of two parts from a free word.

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
  /-- A clitic is a deficient head, adjacent to the verb, clustering and prosodically dependent,
  as Italian *lo* and French *le*. -/
  | clitic
  /-- A weak pronoun is a deficient phrase, confined to derived positions and not coordinable,
  yet a prosodic word, as German *es* and Italian dative *loro*. -/
  | weak
  /-- A non-deficient phrase: coordinable, modifiable and free to stand in peripheral
  positions, as Italian and French *lui*. -/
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

/-- A pronoun is a surface form with the cells of the paradigm it fills, the core every pronoun
kind shares. -/
@[ext]
structure Pronoun where
  /-- The surface form, romanized or orthographic. -/
  form : String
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

/-- The features that the cells of a pronoun share. -/
def cell : Agreement.Features := .shared p.cells id

/-- The person that the cells of a pronoun share. -/
def person : Option Person := p.cell.person

/-- The clusivity that the cells of a pronoun share. -/
def clusivity : Option Clusivity := p.cell.clusivity

/-- The number that the cells of a pronoun share, none for Italian *si*, which is singular and
plural. -/
def number : Option Number := p.cell .number

/-- The gender that the cells of a pronoun share. -/
def gender : Option UD.Gender := p.cell .gender

/-- The case that the cells of a pronoun share, none for a form such as English *you* that does not
distinguish the nominative from the accusative. -/
def case : Option Case := p.cell .case

/-- The cases of the cells of a pronoun. -/
def cases : Finset Case := p.cells.biUnion fun c ↦ (c .case).toFinset

/-- The exponent of a pronoun is its form as a single free morph, the shape in which an inventory
of markers compares it with the other exponents of a language. -/
def morphs : List Morphology.Morph := [.free p.form]

/-! ### The pronouns of a table -/

section Table

variable {C : Type*} [Fintype C] (label : C → Agreement.Features) (table : C → Finset String)
  (f : String)

/-- The pronoun `f` of a table whose cell `c` is labelled `label c`, filling every cell the table
gives it. -/
def ofTable : Pronoun :=
  { form := f, cells := (Morphology.formCellsOf table f).image label }

@[simp] theorem cell_ofTable :
    (ofTable label table f).cell = .shared (Morphology.formCellsOf table f) label :=
  Agreement.Features.shared_image _ _

end Table

end Pronoun
