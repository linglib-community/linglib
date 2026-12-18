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

## References

* [adamson-zompi-2025]
* [durrell-2011]
-/

@[expose] public section

namespace German.Pronouns

/-- The first person singular *ich*. -/
def ich : PersonalPronoun :=
  { morphs := [.free "ich"],
    cells := {.of (person := some .first) (number := some .singular) (case := some .nom)} }

/-- The familiar second person singular *du*. -/
def du : PersonalPronoun :=
  { morphs := [.free "du"],
    cells := {.of (person := some .second) (number := some .singular) (case := some .nom)} }

/-- The third person singular masculine *er*. -/
def er : PersonalPronoun :=
  { morphs := [.free "er"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Masc)
        (case := some .nom)} }

/-- The third person singular feminine *sie*. -/
def sie_sg : PersonalPronoun :=
  { morphs := [.free "sie"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Fem)
        (case := some .nom)} }

/-- The third person singular neuter *es*. -/
def es : PersonalPronoun :=
  { morphs := [.free "es"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Neut)
        (case := some .nom)} }

/-- The first person plural *wir*. -/
def wir : PersonalPronoun :=
  { morphs := [.free "wir"],
    cells := {.of (person := some .first) (number := some .plural) (case := some .nom)} }

/-- The familiar second person plural *ihr*. -/
def ihr : PersonalPronoun :=
  { morphs := [.free "ihr"],
    cells := {.of (person := some .second) (number := some .plural) (case := some .nom)} }

/-- The polite second person *Sie*, for one or several addressees, with third person plural
agreement. -/
def sie_formal : PersonalPronoun :=
  { morphs := [.free "Sie"],
    cells := {
      .of (person := some .second) (number := some .singular) (case := some .nom),
      .of (person := some .second) (number := some .plural) (case := some .nom)},
    agreement := .personNumber .third .plural }

/-- The third person plural *sie*. -/
def sie_pl : PersonalPronoun :=
  { morphs := [.free "sie"],
    cells := {.of (person := some .third) (number := some .plural) (case := some .nom)} }

/-- The personal pronouns. -/
def personal : Finset PersonalPronoun :=
  {ich, du, er, sie_sg, es, wir, ihr, sie_formal, sie_pl}

end German.Pronouns
