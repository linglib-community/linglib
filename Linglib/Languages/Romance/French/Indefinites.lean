module

public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# French indefinite pronouns

French has five major series of indefinite pronouns. These are the non-emphatic *quelque*-series,
as in *quelqu'un*, the negative polarity series of *personne*, the free-choice series with
*n'importe*, as in *n'importe qui*, and the two emphatic series with *que ce soit*, as in *qui que
ce soit*, and with *-conque*, as in *quiconque*. The members are those of Haspelmath's table,
written in their usual spelling where he hyphenates (*qui-conque*). The forms that the table
parenthesizes, *en quelque temps* and *en quelque sorte*, are left out. The *n'importe*- and
*que ce soit*-series, which Haspelmath derives regularly from the interrogatives, have the members
he prints. The negative words are also typed as polarity items, as `French.PolarityItems.personne`,
`French.PolarityItems.rien`, and `French.PolarityItems.jamais`.

## References

* [haspelmath-1997]
-/

@[expose] public section

namespace French.Indefinites

/-- *quelqu'un* 'someone', a member of the *quelque*-series. -/
def quelquUn : IndefinitePronoun := { morphs := [.free "quelqu'un"], ontology := {.person} }

/-- *personne* 'nobody, anybody', from the noun *personne* 'person'. -/
def personne : IndefinitePronoun := { morphs := [.free "personne"], ontology := {.person} }

/-- *rien* 'nothing, anything', from Latin *rem* 'thing'. -/
def rien : IndefinitePronoun := { morphs := [.free "rien"], ontology := {.thing} }

/-- *jamais* 'never, ever', from Latin *iam* 'already' together with *magis* 'more'. -/
def jamais : IndefinitePronoun := { morphs := [.free "jamais"], ontology := {.time} }

/-- *n'importe qui* 'anyone at all', which is the interrogative *qui* with *n'importe* 'it does
not matter'. -/
def nImporteQui : IndefinitePronoun :=
  { morphs := [.free "n'importe", .free "qui"], ontology := {.person} }

/-- *qui que ce soit* 'anyone', which is the interrogative *qui* with *que ce soit* 'that it
be'. -/
def quiQueCeSoit : IndefinitePronoun :=
  { morphs := [.free "qui", .free "que", .free "ce", .free "soit"], ontology := {.person} }

/-- *quiconque* 'anyone', which is the interrogative *qui* with *-conque*. -/
def quiconque : IndefinitePronoun := { morphs := [.free "quiconque"], ontology := {.person} }

/-! ### The series -/

/-- The *quelque*-series. -/
def quelqueSeries : IndefinitePronoun.Series :=
  ⟨"quelque-", {quelquUn, { morphs := [.free "quelque", .free "chose"], ontology := {.thing} },
    { morphs := [.free "quelque", .free "part"], ontology := {.place} },
    { morphs := [.free "quelque"], ontology := {.determiner} }}⟩

/-- The *personne*-series. -/
def personneSeries : IndefinitePronoun.Series :=
  ⟨"personne", {personne, rien, { morphs := [.free "nulle", .free "part"], ontology := {.place} },
    jamais,
    { morphs := [.free "aucunement"], ontology := {.manner} },
    { morphs := [.free "aucun"], ontology := {.determiner} }}⟩

/-- The *n'importe*-series. -/
def nImporteSeries : IndefinitePronoun.Series :=
  ⟨"n'importe", {nImporteQui, { morphs := [.free "n'importe", .free "quoi"], ontology := {.thing} },
    { morphs := [.free "n'importe", .free "quel"], ontology := {.determiner} }}⟩

/-- The *que ce soit*-series, whose determiner is the discontinuous *quelque … que ce soit*. -/
def queCeSoitSeries : IndefinitePronoun.Series :=
  ⟨"que ce soit", {quiQueCeSoit,
    { morphs := [.free "quoi", .free "que", .free "ce", .free "soit"], ontology := {.thing} },
    { morphs := [.free "quelque", .free "…", .free "que", .free "ce", .free "soit"],
      ontology := {.determiner} }}⟩

/-- The *-conque*-series. -/
def conqueSeries : IndefinitePronoun.Series :=
  ⟨"-conque", {quiconque, { morphs := [.free "quelconque"], ontology := {.determiner} }}⟩

end French.Indefinites
