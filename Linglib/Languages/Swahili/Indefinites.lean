module

public import Linglib.Languages.Swahili.Nouns
public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Swahili indefinite pronouns

Swahili has two major series of indefinite pronouns: generic nouns used as indefinites, as *mtu*
'person', and the free-choice and negative *CL-o CL-ote*, a noun with its gender prefix on *-o* and
on *-ote*, as in *mtu ye yote*. Haspelmath counts the generic nouns as a series for comparability,
though they may not be grammaticalized as pronouns. The members are those of Haspelmath's table,
without the determiner of the *CL-o CL-ote* series, which it gives only as the schema.

## References

* [haspelmath-1997]
-/

@[expose] public section

namespace Swahili.Indefinites

/-- The generic noun *mtu* 'person' used as an indefinite. -/
def mtu : IndefinitePronoun := { morphs := [.free Swahili.mtu.form], ontology := {.person} }

/-- *mtu ye yote*, *mtu* with *ye* and *yote*, its gender's forms of *-o* and *-ote*. -/
def mtuYeYote : IndefinitePronoun := { mtu with morphs := mtu.morphs ++ [.free "ye", .free "yote"] }

/-! ### The series -/

/-- The generic nouns used as indefinites. -/
def genericNounSeries : IndefinitePronoun.Series :=
  ⟨"generic noun", {mtu, { morphs := [.free "neno"], ontology := {.thing} },
    { morphs := [.free "kitu"], ontology := {.thing} },
    { morphs := [.free "mahali"], ontology := {.place} },
    { morphs := [.free "wakati"], ontology := {.time} },
    { morphs := [.suff "moja"], ontology := {.determiner} }}⟩

/-- The *CL-o CL-ote* series. -/
def oOteSeries : IndefinitePronoun.Series :=
  ⟨"CL-o CL-ote", {mtuYeYote,
    { morphs := [.free "kitu", .free "cho", .free "chote"], ontology := {.thing} },
    { morphs := [.free "neno", .free "lo", .free "lote"], ontology := {.thing} },
    { morphs := [.free "mahali", .free "po", .free "pote"], ontology := {.place} },
    { morphs := [.free "wakati", .free "wo", .free "wote"], ontology := {.time} },
    { morphs := [.free "kwa", .free "njia", .free "yo", .free "yote"], ontology := {.manner} },
    { morphs := [.free "vyo", .free "vyote"], ontology := {.manner} }}⟩

end Swahili.Indefinites
