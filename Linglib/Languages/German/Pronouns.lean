module

public import Linglib.Syntax.Category.Pronoun.Personal

/-!
# German pronouns

This file defines the personal pronouns of German in the nominative. The third person singular
distinguishes three genders and the plural none. Address distinguishes the familiar *du* and
*ihr* from the polite *Sie*, one form for a single addressee or several. *Sie* has the forms of
the third person plural *sie* in every case, takes third person plural verb forms and binds the
third person reflexive *sich*.

## Main definitions

* `German.Pronouns.personal`: the personal pronouns.

## Main results

* `German.Pronouns.shared_cells`: each pronoun is named by what its cells share.

## References

* [adamson-zompi-2025]
* [durrell-2011]
-/

@[expose] public section

namespace German.Pronouns

/-- The first person singular *ich*. -/
def ich : PersonalPronoun :=
  { form := "ich", person := some .first, number := some .singular, cases := {.nom} }

/-- The familiar second person singular *du*. -/
def du : PersonalPronoun :=
  { form := "du", person := some .second, number := some .singular, cases := {.nom} }

/-- The third person singular masculine *er*. -/
def er : PersonalPronoun :=
  { form := "er", person := some .third, number := some .singular, cases := {.nom},
    gender := some .Masc }

/-- The third person singular feminine *sie*. -/
def sie_sg : PersonalPronoun :=
  { form := "sie", person := some .third, number := some .singular, cases := {.nom},
    gender := some .Fem }

/-- The third person singular neuter *es*. -/
def es : PersonalPronoun :=
  { form := "es", person := some .third, number := some .singular, cases := {.nom},
    gender := some .Neut }

/-- The first person plural *wir*. -/
def wir : PersonalPronoun :=
  { form := "wir", person := some .first, number := some .plural, cases := {.nom} }

/-- The familiar second person plural *ihr*. -/
def ihr : PersonalPronoun :=
  { form := "ihr", person := some .second, number := some .plural, cases := {.nom} }

/-- The polite second person *Sie*, for one or several addressees, with third person plural
agreement. -/
def sie_formal : PersonalPronoun :=
  { form := "Sie", person := some .second, cases := {.nom},
    cells := {.personNumber .second .singular, .personNumber .second .plural},
    agreement := .personNumber .third .plural }

/-- The third person plural *sie*. -/
def sie_pl : PersonalPronoun :=
  { form := "sie", person := some .third, number := some .plural, cases := {.nom} }

/-- The personal pronouns. -/
def personal : Finset PersonalPronoun :=
  {ich, du, er, sie_sg, es, wir, ihr, sie_formal, sie_pl}

/-- Each pronoun is named by what the cells it is used for share. -/
theorem shared_cells : ∀ p ∈ personal, Agreement.Features.shared p.cells id = p.cell := by
  decide

end German.Pronouns
