module

public import Linglib.Syntax.Category.Pronoun.Personal
public import Linglib.Syntax.Category.Pronoun.Demonstrative

/-!
# Spanish pronouns

The subject pronouns are *yo*, *tú*, *usted*, *él* and *ella* in the singular and *nosotros*,
*nosotras*, *vosotros*, *vosotras*, *ustedes*, *ellos* and *ellas* in the plural, with *vos* for
*tú* in some Latin-American countries. *Tú* and *vosotros* address familiars, *usted* and
*ustedes* others; *vosotros* is used in Spain only, and in Latin America *ustedes* is the plural of
*tú* as well as of *usted*. Descending from *Vuestra Merced* 'Your Grace', *usted* and *ustedes*
take third-person verb forms ([butt-benjamin-2019]). *Usted* is third person in its clitics and
reflexives as well, *yo la respeto (a usted)* 'I respect you', and it shows a person-case effect:
the accusative *la* of *se la presentaré a los estudiantes* 'I will introduce her to the
students' cannot refer to the addressee ([adamson-zompi-2025], after [rezac-2011]). The
demonstratives stand before a noun and alone, where they are traditionally spelt with an accent,
and locate their referent near the speaker (*este*), at any remove from the speaker (*ese*), and
away from both participants (*aquel*), which suggests distance and is rarely obligatory.

## References

* [adamson-zompi-2025]
* [butt-benjamin-2019]
* [rezac-2011]
-/

@[expose] public section

namespace Spanish

/-- The honorific grades of Spanish pronouns, lowest first. -/
inductive Grade where
  /-- The familiar grade, *tú*, *vos*, *vosotros* and *vosotras*. -/
  | familiar
  /-- The polite grade, *usted* and *ustedes*. -/
  | polite
  deriving DecidableEq, Fintype, Repr

instance : LinearOrder Grade := LinearOrder.lift' Grade.ctorIdx (by decide)

namespace Pronouns

/-- *yo* 'I'. -/
def yo : PersonalPronoun := { morphs := [.free "yo"], cells := {.personNumber .first .singular} }

/-- *tú* 'you', familiar. -/
def tu : PersonalPronoun := { morphs := [.free "tú"], cells := {.personNumber .second .singular} }

/-- *vos* 'you', familiar, in some Latin-American countries. -/
def vos : PersonalPronoun := { morphs := [.free "vos"], cells := {.personNumber .second .singular} }

/-- *usted* 'you', polite, with third-person agreement. -/
def usted : PersonalPronoun :=
  { morphs := [.free "usted"], cells := {.personNumber .second .singular},
    agreement := .personNumber .third .singular }

/-- *él* 'he, it'. -/
def el : PersonalPronoun :=
  { morphs := [.free "él"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Masc)} }

/-- *ella* 'she, it'. -/
def ella : PersonalPronoun :=
  { morphs := [.free "ella"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Fem)} }

/-- *nosotros* 'we', masculine or mixed. -/
def nosotros : PersonalPronoun :=
  { morphs := [.free "nosotros"],
    cells := {.of (person := some .first) (number := some .plural) (gender := some .Masc)} }

/-- *nosotras* 'we', feminine. -/
def nosotras : PersonalPronoun :=
  { morphs := [.free "nosotras"],
    cells := {.of (person := some .first) (number := some .plural) (gender := some .Fem)} }

/-- *vosotros* 'you', familiar plural, masculine or mixed, used in Spain. -/
def vosotros : PersonalPronoun :=
  { morphs := [.free "vosotros"],
    cells := {.of (person := some .second) (number := some .plural) (gender := some .Masc)} }

/-- *vosotras* 'you', familiar plural, feminine, used in Spain. -/
def vosotras : PersonalPronoun :=
  { morphs := [.free "vosotras"],
    cells := {.of (person := some .second) (number := some .plural) (gender := some .Fem)} }

/-- *ustedes* 'you', plural with third-person agreement: polite in Spain, the only plural of
address in Latin America. -/
def ustedes : PersonalPronoun :=
  { morphs := [.free "ustedes"], cells := {.personNumber .second .plural},
    agreement := .personNumber .third .plural }

/-- *ellos* 'they', masculine or mixed. -/
def ellos : PersonalPronoun :=
  { morphs := [.free "ellos"],
    cells := {.of (person := some .third) (number := some .plural) (gender := some .Masc)} }

/-- *ellas* 'they', feminine. -/
def ellas : PersonalPronoun :=
  { morphs := [.free "ellas"],
    cells := {.of (person := some .third) (number := some .plural) (gender := some .Fem)} }

/-- The pronouns for a single addressee at each grade, *vos* beside *tú* where it is used. -/
def addresseeSg : Grade → Finset PersonalPronoun
  | .familiar => {tu, vos}
  | .polite => {usted}

/-- The pronouns for several addressees at each grade in Spain, *vosotros* and *vosotras* by
gender at the familiar grade. -/
def addresseePl : Grade → Finset PersonalPronoun
  | .familiar => {vosotros, vosotras}
  | .polite => {ustedes}

/-- The subject pronouns. -/
def personal : Finset PersonalPronoun :=
  {yo, tu, vos, usted, el, ella, nosotros, nosotras, vosotros, vosotras, ustedes, ellos, ellas}

/-! ### Demonstratives -/

/-- *este* 'this', near to or associated with the speaker, before a noun and alone, where it is
traditionally spelt *éste* ([butt-benjamin-2019] §7.4.1). -/
def este : DemonstrativePronoun :=
  { morphs := [.free "este"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Masc)},
    ontology := {.determiner}, cats := {.DET, .PRON}, deixis := some ⟨.speaker, .plus⟩ }

/-- *ese* 'that', at any distance from the speaker, so that it can replace *aquel*; before a noun
and alone, where it is traditionally spelt *ése* ([butt-benjamin-2019] §7.4.1). -/
def ese : DemonstrativePronoun :=
  { morphs := [.free "ese"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Masc)},
    ontology := {.determiner}, cats := {.DET, .PRON}, deixis := some ⟨.speaker, .minus⟩ }

/-- *aquel* 'that over there', not used for things close to the hearer or the speaker; before a
noun and alone, where it is traditionally spelt *aquél* ([butt-benjamin-2019] §7.4.1). -/
def aquel : DemonstrativePronoun :=
  { morphs := [.free "aquel"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Masc)},
    ontology := {.determiner}, cats := {.DET, .PRON}, deixis := some ⟨.participant, .minus⟩ }

/-- The demonstratives, masculine singular. -/
def demonstratives : List DemonstrativePronoun := [este, ese, aquel]

end Pronouns

end Spanish
