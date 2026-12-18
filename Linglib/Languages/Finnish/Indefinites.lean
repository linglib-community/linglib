module

public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Finnish indefinite pronouns

Finnish has three main series of indefinite pronouns: the non-emphatic *-kin*-series, based on the
relative pronouns (*joku*), and two series derived from the interrogatives, the mainly negative
*-kaan*-series (*kukaan*) and the free-choice series with *hyvänsä* (*kuka hyvänsä*), which has the
equivalent *tahansa*. *Eräs* 'a certain' is counted a series of its own. The members are those of
Haspelmath's table, in their usual spelling where he hyphenates (*kuka-an*), with *mitenkään* for
his *miten-kaan*; his dual determiners (*jompikumpi*) are determiners here. *Kukaan* and *kuka
hyvänsä* are also `Finnish.PolarityItems.kukaan` and `Finnish.PolarityItems.kukaHyvänsä`.

## References

* [haspelmath-1997]
-/

@[expose] public section

namespace Finnish.Indefinites

/-- The determiner *eräs* 'a certain'. -/
def eräs : IndefinitePronoun := { morphs := [.free "eräs"], ontology := {.determiner} }

/-- *joku*, of the *-kin*-series, a compound of the roots *jo-* and *ku-* without the suffix. -/
def joku : IndefinitePronoun := { morphs := [.free "joku"], ontology := {.person} }

/-- *kukaan*, the interrogative *kuka* with *-kaan*. -/
def kukaan : IndefinitePronoun := { morphs := [.free "kukaan"], ontology := {.person} }

/-- *kuka hyvänsä*, the interrogative *kuka* with *hyvänsä*. -/
def kukaHyvänsä : IndefinitePronoun :=
  { morphs := [.free "kuka", .free "hyvänsä"], ontology := {.person} }

/-! ### The series -/

/-- The series of *eräs*. -/
def eräsSeries : IndefinitePronoun.Series := ⟨"eräs", {eräs}⟩

/-- The *-kin*-series. -/
def kinSeries : IndefinitePronoun.Series :=
  ⟨"-kin", {joku, { morphs := [.free "jokin"], ontology := {.thing} },
    { morphs := [.free "jotakin"], ontology := {.thing} },
    { morphs := [.free "jossakin"], ontology := {.place} },
    { morphs := [.free "jolloinkin"], ontology := {.time} },
    { morphs := [.free "jotenkin"], ontology := {.manner} },
    { morphs := [.free "jompikumpi"], ontology := {.determiner} }}⟩

/-- The *-kaan*-series. -/
def kaanSeries : IndefinitePronoun.Series :=
  ⟨"-kaan", {kukaan, { morphs := [.free "mikään"], ontology := {.thing} },
    { morphs := [.free "missään"], ontology := {.place} },
    { morphs := [.free "milloinkaan"], ontology := {.time} },
    { morphs := [.free "mitenkään"], ontology := {.manner} },
    { morphs := [.free "kumpikaan"], ontology := {.determiner} }}⟩

/-- The *hyvänsä*-series. -/
def hyvänsäSeries : IndefinitePronoun.Series :=
  ⟨"hyvänsä", {kukaHyvänsä, { morphs := [.free "mikä", .free "hyvänsä"], ontology := {.thing} },
    { morphs := [.free "missä", .free "hyvänsä"], ontology := {.place} },
    { morphs := [.free "milloin", .free "hyvänsä"], ontology := {.time} },
    { morphs := [.free "miten", .free "hyvänsä"], ontology := {.manner} },
    { morphs := [.free "kumpi", .free "hyvänsä"], ontology := {.determiner} }}⟩

end Finnish.Indefinites
