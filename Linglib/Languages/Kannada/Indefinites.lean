module

public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Kannada indefinite pronouns

Kannada builds its indefinite pronouns by suffixing a particle to an interrogative pronoun, three
series on *yaaru* 'who': *yaar-oo* 'someone', with *-oo* 'or', for a referent the speaker
presupposes but cannot identify; *yaar-aadaruu* 'anyone', with *-aadaruu* 'even if it be', for
irrealis non-specific reference and in questions and conditionals; and *yaar-uu*, with *-uu* 'also,
even', under negation, in comparatives, and for free choice. No series is used for a referent the
speaker has in mind. The members are those of Haspelmath's table, as he segments them; both the
masculine and the feminine determiner of the *-oo* series are entered, and the determiner of the
*-uu* series is cited with its noun as *X*, as he cites it.

## References

* [degano-aloni-2025]
* [haspelmath-1997]
-/

@[expose] public section

namespace Kannada.Indefinites

/-- *yaar-oo* 'someone'. -/
def yaarOo : IndefinitePronoun := { morphs := [.free "yaar", .suff "oo"], ontology := {.person} }

/-- *yaar-aadaruu* 'anyone'. -/
def yaarAadaruu : IndefinitePronoun :=
  { morphs := [.free "yaar", .suff "aadaruu"], ontology := {.person} }

/-- *yaar-uu* 'anyone, no one'. -/
def yaarUu : IndefinitePronoun := { morphs := [.free "yaar", .suff "uu"], ontology := {.person} }

/-! ### The series -/

/-- The *-oo* series. -/
def ooSeries : IndefinitePronoun.Series :=
  ⟨"-oo", {yaarOo, { morphs := [.free "een", .suff "oo"], ontology := {.thing} },
    { morphs := [.free "elliy", .suff "oo"], ontology := {.place} },
    { morphs := [.free "yaavaagal", .suff "oo"], ontology := {.time} },
    { morphs := [.free "heeg", .suff "oo"], ontology := {.manner} },
    { morphs := [.free "eṣṭ", .suff "oo"], ontology := {.amount} },
    { morphs := [.free "yaava", .suff "n", .suff "oo"], ontology := {.determiner} },
    { morphs := [.free "yaava", .suff "ḷ", .suff "oo"], ontology := {.determiner} }}⟩

/-- The *-aadaruu* series. -/
def aadaruuSeries : IndefinitePronoun.Series :=
  ⟨"-aadaruu", {yaarAadaruu, { morphs := [.free "een", .suff "aadaruu"], ontology := {.thing} },
    { morphs := [.free "elliy", .suff "aadaruu"], ontology := {.place} },
    { morphs := [.free "yaavaagal", .suff "aadaruu"], ontology := {.time} },
    { morphs := [.free "heeg", .suff "aadaruu"], ontology := {.manner} },
    { morphs := [.free "eṣṭ", .suff "aadaruu"], ontology := {.amount} },
    { morphs := [.free "yaavanaadaruu"], ontology := {.determiner} }}⟩

/-- The *-uu* series. -/
def uuSeries : IndefinitePronoun.Series :=
  ⟨"-uu", {yaarUu, { morphs := [.free "een", .suff "uu"], ontology := {.thing} },
    { morphs := [.free "elliy", .suff "uu"], ontology := {.place} },
    { morphs := [.free "yaavaagal", .suff "uu"], ontology := {.time} },
    { morphs := [.free "heeg", .suff "uu"], ontology := {.manner} },
    { morphs := [.free "eṣṭ", .suff "uu"], ontology := {.amount} },
    { morphs := [.free "yaava", .free "X", .suff "uu"], ontology := {.determiner} }}⟩

end Kannada.Indefinites
