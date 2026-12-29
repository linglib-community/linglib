module

public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# English indefinite pronouns

English prefixes *some-*, *any-*, and *no-* to the generic nouns *one*, *body*, and *thing* and to
the interrogative *where*, so that its series mix bases. The *some-* series is used for a referent
the speaker has in mind, for one the speaker presupposes but cannot identify, and for irrealis
non-specific reference, and reaches into questions and conditionals; the *any-* series takes over
from questions and conditionals through both negations and the comparative to free choice; the *no-*
series is confined to direct negation. The two longer series overlap in questions and conditionals
(*Did you see someone?*, *Did you see anyone?*). The members are those of Haspelmath's table, in
their usual spelling where he hyphenates (*some-body*).

## References

* [haspelmath-1997]
-/

@[expose] public section

namespace English.Indefinites

/-- *someone*, of the *some-* series. -/
def someone : IndefinitePronoun := { morphs := [.free "someone"], ontology := {.person} }

/-- *anyone*, of the *any-* series. -/
def anyone : IndefinitePronoun := { morphs := [.free "anyone"], ontology := {.person} }

/-- *anything*, of the *any-* series. -/
def anything : IndefinitePronoun := { morphs := [.free "anything"], ontology := {.thing} }

/-- *no one*, of the *no-* series. -/
def noOne : IndefinitePronoun := { morphs := [.free "no", .free "one"], ontology := {.person} }

/-! ### The series -/

/-- The *some-* series. -/
def someSeries : IndefinitePronoun.Series :=
  ⟨"some-", {{ morphs := [.free "somebody"], ontology := {.person} }, someone,
    { morphs := [.free "something"], ontology := {.thing} },
    { morphs := [.free "somewhere"], ontology := {.place} },
    { morphs := [.free "sometime"], ontology := {.time} },
    { morphs := [.free "somehow"], ontology := {.manner} },
    { morphs := [.free "some"], ontology := {.determiner} }}⟩

/-- The *any-* series. -/
def anySeries : IndefinitePronoun.Series :=
  ⟨"any-", {{ morphs := [.free "anybody"], ontology := {.person} }, anyone,
    anything,
    { morphs := [.free "anywhere"], ontology := {.place} },
    { morphs := [.free "anytime"], ontology := {.time} },
    { morphs := [.free "anyhow"], ontology := {.manner} },
    { morphs := [.free "any"], ontology := {.determiner} }}⟩

/-- The *no-* series, whose time and manner members are *never* and *no way*. -/
def noSeries : IndefinitePronoun.Series :=
  ⟨"no-", {{ morphs := [.free "nobody"], ontology := {.person} }, noOne,
    { morphs := [.free "nothing"], ontology := {.thing} },
    { morphs := [.free "nowhere"], ontology := {.place} },
    { morphs := [.free "never"], ontology := {.time} },
    { morphs := [.free "no", .free "way"], ontology := {.manner} },
    { morphs := [.free "no"], ontology := {.determiner} }}⟩

end English.Indefinites
