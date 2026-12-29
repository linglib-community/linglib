module

public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Italian indefinite pronouns

Italian has three major series of indefinite pronouns: the general *qualche*-series (*qualcuno*),
the negative *nessuno*-series, and the free-choice series in *-unque* (*chiunque*), the only
formally homogeneous one and built on the interrogatives. The members are those of Haspelmath's
table, which parenthesizes *mai* in the *nessuno*-series as no member of it; he elsewhere doubts
that *in nessun luogo* is grammaticalized. The n-word *nessuno* is also
`Italian.PolarityItems.nessuno`.

## References

* [haspelmath-1997]
-/

@[expose] public section

namespace Italian.Indefinites

/-- *qualcuno*, of the *qualche*-series. -/
def qualcuno : IndefinitePronoun := { morphs := [.free "qualcuno"], ontology := {.person} }

/-- *nessuno* 'no one', and 'no' before a noun, from the negation *nec* and *uno* 'one'. -/
def nessuno : IndefinitePronoun :=
  { morphs := [.free "nessuno"], ontology := {.person, .determiner} }

/-- *chiunque*, the interrogative *chi* with *-unque*. -/
def chiunque : IndefinitePronoun := { morphs := [.free "chiunque"], ontology := {.person} }

/-! ### The series -/

/-- The *qualche*-series. -/
def qualcheSeries : IndefinitePronoun.Series :=
  ⟨"qualche-", {qualcuno, { morphs := [.free "qualche", .free "cosa"], ontology := {.thing} },
    { morphs := [.free "qualcosa"], ontology := {.thing} },
    { morphs := [.free "in", .free "qualche", .free "luogo"], ontology := {.place} },
    { morphs := [.free "qualche", .free "volta"], ontology := {.time} },
    { morphs := [.free "in", .free "qualche", .free "modo"], ontology := {.manner} },
    { morphs := [.free "qualche"], ontology := {.determiner} }}⟩

/-- The *nessuno*-series. -/
def nessunoSeries : IndefinitePronoun.Series :=
  ⟨"nessuno", {nessuno, { morphs := [.free "niente"], ontology := {.thing} },
    { morphs := [.free "nulla"], ontology := {.thing} },
    { morphs := [.free "in", .free "nessun", .free "luogo"], ontology := {.place} }}⟩

/-- The *-unque* series, which has no member for a thing, a time, or a manner. -/
def unqueSeries : IndefinitePronoun.Series :=
  ⟨"-unque", {chiunque, { morphs := [.free "dovunque"], ontology := {.place} },
    { morphs := [.free "qualunque"], ontology := {.determiner} }}⟩

end Italian.Indefinites
