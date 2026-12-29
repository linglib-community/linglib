/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Category.Pronoun.Basic

/-!
# Personal pronouns

A personal pronoun is a pronoun with the labels it agrees as, by default the person, clusivity,
number, and gender that its cells share. Italian dative *gli*, which fills the third person singular
masculine and the third person plural, agrees as a third person with no number.

A polite pronoun departs from the default: Italian *Lei* fills the second person singular and
agrees as a third person feminine singular, and German *Sie* fills the second person, singular
and plural, and agrees as a third person plural. The labels a form agrees as are those it has
formally, the ones a verb, a clitic, or a reflexive takes from it when it stands alone. Not every
kind of agreement follows them. A predicative adjective has the gender of the addressee of *Lei*,
and the person of a coordination is resolved from what its conjuncts are used for, so *Lei* with a
third person conjunct takes a second person plural verb.

The entry states all of them as labels, as a grammar does; the referents a cell covers are in
`Syntax/Category/Pronoun/Reference.lean`.

## Main definitions

* `PersonalPronoun`: a pronoun with the labels it agrees as.
* `PersonalPronoun.forms I c`: the forms of the pronouns of `I` that fill a cell at least as
  specific as `c`.

## Implementation notes

A pronoun records only features whose values are shared across languages. Honorific grades are
not: each language has its own, ordered by the deference they present, and a form may serve
several, as Maithili *tõ* is both the nonhonorific and the mid-honorific second person. A language
file therefore states its grades as a type and its pronouns as a paradigm over them, a function from
grades to entries like the tables the grammars print. The grades a form serves are a preimage of
that function, its syncretisms the kernel, and paradigms are compared across languages by shape.

## References

* [L. J. Adamson and S. Zompì, *Polite Pronouns and the PCC* (2025)][adamson-zompi-2025]
* [P. Kumari and P. Chandra, *Honorificity Feature as an Enabler: Bridging the Person Gap*
  (2026)][kumari-chandra-2026]
-/

@[expose] public section

/-- A personal pronoun is a `Pronoun` with the labels it agrees as. -/
@[ext]
structure PersonalPronoun extends Pronoun where
  /-- The person, number, and gender the form has formally, those a verb, a clitic, or a
  reflexive takes from it, by default those its cells share. Italian *Lei*, used for the second
  person singular, is formally a third person feminine singular, and German *Sie*, used for the
  second person, a third person plural ([adamson-zompi-2025]). -/
  agreement : Agreement.Features := toPronoun.cell.index

instance : DecidableEq PersonalPronoun := fun _ _ ↦ decidable_of_iff _ PersonalPronoun.ext_iff.symm

namespace PersonalPronoun

/-! ### The forms of an inventory -/

section Forms

variable {I : Finset PersonalPronoun} {c : Agreement.Features} {f : String}

/-- The forms an inventory offers for a cell: those of the pronouns that fill a cell at least as
specific, so that a third person singular masculine form is a form for the third person
singular. A cell no pronoun fills gets `∅`. -/
def forms (I : Finset PersonalPronoun) (c : Agreement.Features) : Finset String :=
  (I.filter fun p ↦ ∃ b ∈ p.cells, c ≤ b).image (·.form)

theorem mem_forms : f ∈ forms I c ↔ ∃ p ∈ I, (∃ b ∈ p.cells, c ≤ b) ∧ p.form = f := by
  simp [forms, and_assoc]

end Forms

end PersonalPronoun
