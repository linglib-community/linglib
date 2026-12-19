module

public import Linglib.Syntax.Category.Pronoun.Interrogative
public import Linglib.Syntax.Category.Pronoun.Reflexive
public import Linglib.Languages.Hungarian.Case
public import Linglib.Morphology.Realization.Map

/-!
# Hungarian pronouns

This file defines the Hungarian interrogative pronouns *ki* 'who', *mi* 'what', *milyen* 'what
kind', *melyik* 'which', *hány* 'how many' and *mennyi* 'how much', and the interrogative
pro-adverbs *hol* 'where', *hova* 'to where', *honnan* 'from where', *mikor* 'when' and
*hogy(an)* 'how'. Each is recorded with the ontological category it asks about, and the three
pro-adverbs of place with the direction each distinguishes. They are the bases of the indefinite
series of `Hungarian.Indefinites`.

The reflexive is the possessive inflection of a stem *mag-*, one form for each person and
number, from *magam* 'myself' to *maguk* 'themselves', collected in
`Hungarian.Pronouns.reflexives`. Hungarian has no grammatical gender.

The distal demonstrative *az* 'that' doubles as the expletive correlate of a *hogy*-clause,
carrying the clause's case: its paradigm is `az`, with the stem-final consonant assimilating to
a consonant-initial suffix, *azzal* 'with that', and reducing before a postposition, *amiatt*
'because of that'.

## References

* [haspelmath-1997]
* [kenesei-vago-fenyvesi-1998]
* [rounds-2001]
-/

@[expose] public section

namespace Hungarian.Pronouns

/-- *ki* 'who' asks about a person. -/
def ki : InterrogativePronoun := { morphs := [.free "ki"], ontology := {.person} }

/-- *mi* 'what' asks about a thing. -/
def mi : InterrogativePronoun := { morphs := [.free "mi"], ontology := {.thing} }

/-- *milyen* 'what kind' asks about a property. -/
def milyen : InterrogativePronoun := { morphs := [.free "milyen"], ontology := {.property} }

/-- *hol* 'where' asks about a static place. -/
def hol : InterrogativePronoun := { morphs := [.free "hol"], ontology := {.place (some .place)} }

/-- *hova* 'to where' asks about a goal. -/
def hova : InterrogativePronoun := { morphs := [.free "hova"], ontology := {.place (some .goal)} }

/-- *honnan* 'from where' asks about a source. -/
def honnan : InterrogativePronoun :=
  { morphs := [.free "honnan"], ontology := {.place (some .source)} }

/-- *mikor* 'when' asks about a time. -/
def mikor : InterrogativePronoun := { morphs := [.free "mikor"], ontology := {.time} }

/-- *hogy(an)* 'how' asks about a manner. -/
def hogy : InterrogativePronoun := { morphs := [.free "hogy"], ontology := {.manner} }

/-- *hány* 'how many' asks about an amount. -/
def hány : InterrogativePronoun := { morphs := [.free "hány"], ontology := {.amount} }

/-- *mennyi* 'how much' asks about an amount. -/
def mennyi : InterrogativePronoun := { morphs := [.free "mennyi"], ontology := {.amount} }

/-- *melyik* 'which' is a determiner. -/
def melyik : InterrogativePronoun := { morphs := [.free "melyik"], ontology := {.determiner} }

/-! ### Reflexive pronouns -/

/-- *magam* 'myself'. -/
def magam : ReflexivePronoun :=
  { morphs := [.free "magam"], cells := {.personNumber .first .singular} }

/-- *magad* 'yourself'. -/
def magad : ReflexivePronoun :=
  { morphs := [.free "magad"], cells := {.personNumber .second .singular} }

/-- *maga* 'himself, herself, itself'. -/
def maga : ReflexivePronoun :=
  { morphs := [.free "maga"], cells := {.personNumber .third .singular} }

/-- *magunk* 'ourselves'. -/
def magunk : ReflexivePronoun :=
  { morphs := [.free "magunk"], cells := {.personNumber .first .plural} }

/-- *magatok* 'yourselves'. -/
def magatok : ReflexivePronoun :=
  { morphs := [.free "magatok"], cells := {.personNumber .second .plural} }

/-- *maguk* 'themselves'. -/
def maguk : ReflexivePronoun :=
  { morphs := [.free "maguk"], cells := {.personNumber .third .plural} }

/-- The reflexive paradigm. -/
def reflexives : Finset ReflexivePronoun := {magam, magad, maga, magunk, magatok, maguk}

/-! ### The demonstrative *az* -/

/-- The case paradigm of the distal demonstrative *az* 'that', on the cases its expletive use
shows: the stem-final *z* assimilates to a consonant-initial suffix, *azzal*, *annak*. -/
def az : Case → Option String
  | .nom => some "az"
  | .acc => some "azt"
  | .dat => some "annak"
  | .inst => some "azzal"
  | _ => none

/-- The demonstrative *az* realized at its cases, each form as its letters: the paradigm above as a
realization, so that a printed form is analysed by the cells it fills. -/
def azRealization : Morphology.Realization Unit Case (List Char) :=
  (Morphology.Realization.ofOption fun _ ↦ az).map String.toList

/-- *amiatt* 'because of that': the demonstrative with the postposition *miatt*, written together
with the reduced stem *a-*. -/
def amiatt : String := "amiatt"

end Hungarian.Pronouns
