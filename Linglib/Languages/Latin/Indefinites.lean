module

public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Latin indefinite pronouns

Latin builds most of its indefinite pronouns on the interrogative *quis*: *quidam*, with the suffix
*-dam*, for a referent the speaker has in mind; *aliquis*, with the prefix *ali-*, for one the
speaker cannot identify, for irrealis non-specific reference and in questions and conditionals;
*quisquam*, with *-quam*, in the negative-polarity functions short of direct negation; and *quivis*,
with *-vis* 'you want' (and *quilibet*, with *-libet* 'it pleases'), for free choice. The negative
series, *nemo* 'nobody' from *ne* and *homo* 'man', is built on generic nouns and confined to direct
negation. In questions and conditionals the bare interrogative is commoner than *aliquis* where it
can lean on *si* or *num*. The members are those of Haspelmath's table, in their usual spelling
where he hyphenates (*ali-quis*); his dual determiners (*neuter*, *utervis*) are determiners here,
and the *-dam* series is the one his note to the table lists.

## References

* [haspelmath-1997]
-/

@[expose] public section

namespace Latin.Indefinites

/-- *quidam* 'somebody', and 'a certain' before a noun, the suffix *-dam* on the interrogative. -/
def quidam : IndefinitePronoun := { morphs := [.free "quidam"], ontology := {.person, .determiner} }

/-- *aliquis*, the prefix *ali-* on the interrogative. -/
def aliquis : IndefinitePronoun := { morphs := [.free "aliquis"], ontology := {.person} }

/-- *quisquam*, the suffix *-quam* on the interrogative. -/
def quisquam : IndefinitePronoun := { morphs := [.free "quisquam"], ontology := {.person} }

/-- *nemo* 'nobody', the negator on a generic noun. -/
def nemo : IndefinitePronoun := { morphs := [.free "nemo"], ontology := {.person} }

/-- *quivis*, the interrogative with *-vis* 'you want', a pronoun and a determiner. -/
def quivis : IndefinitePronoun := { morphs := [.free "quivis"], ontology := {.person, .determiner} }

/-! ### The series -/

/-- The *-dam* series of *quidam* 'somebody', *quiddam* 'something', and the determiner *quidam*
'a certain'. -/
def damSeries : IndefinitePronoun.Series :=
  ⟨"-dam", {quidam, { morphs := [.free "quiddam"], ontology := {.thing} }}⟩

/-- The *ali-* series. -/
def aliSeries : IndefinitePronoun.Series :=
  ⟨"ali-", {aliquis, { morphs := [.free "aliquid"], ontology := {.thing} },
    { morphs := [.free "alicubi"], ontology := {.place} },
    { morphs := [.free "aliquando"], ontology := {.time} },
    { morphs := [.free "aliqui"], ontology := {.determiner} }}⟩

/-- The *-quam* series. -/
def quamSeries : IndefinitePronoun.Series :=
  ⟨"-quam", {quisquam, { morphs := [.free "quidquam"], ontology := {.thing} },
    { morphs := [.free "usquam"], ontology := {.place} },
    { morphs := [.free "umquam"], ontology := {.time} },
    { morphs := [.free "ullus"], ontology := {.determiner} }}⟩

/-- The negative series. -/
def nSeries : IndefinitePronoun.Series :=
  ⟨"n-", {nemo, { morphs := [.free "nihil"], ontology := {.thing} },
    { morphs := [.free "nusquam"], ontology := {.place} },
    { morphs := [.free "numquam"], ontology := {.time} },
    { morphs := [.free "nullus"], ontology := {.determiner} },
    { morphs := [.free "neuter"], ontology := {.determiner} }}⟩

/-- The *-vis* series. -/
def visSeries : IndefinitePronoun.Series :=
  ⟨"-vis", {quivis, { morphs := [.free "quidvis"], ontology := {.thing} },
    { morphs := [.free "ubivis"], ontology := {.place} },
    { morphs := [.free "utervis"], ontology := {.determiner} }}⟩

end Latin.Indefinites
