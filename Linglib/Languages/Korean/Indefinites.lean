module

public import Linglib.Languages.Korean.Pronouns
public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Korean indefinite pronouns

Korean uses its bare interrogatives as indefinites, as *nwukwu* 'who' for 'someone': they are
the quexistentials of `Korean.Pronouns`. Its series are built on them with a particle: the
general *-nka*-series and the free-choice *-na*- and *-tunci*-series (*nwukwu-nka*, *nwukwu-na*,
*nwukwu-tunci*). The particles *-na* and *-tunci* follow a vowel directly and a consonant with
*i*, as *mues-ina*, and with an adnominal interrogative they stand on its noun, cited as *…*.
The negative *-to*-series is built on the determiner *amu* with a generic noun (*amu
(salam)-to*). Beside it is an incomplete *-to*-series on the interrogatives, which has *nwukwu-to*
'nobody' but no *mues-to* 'nothing'. Haspelmath does not distinguish the indefinites on the
interrogatives from those on *amu*, which do not differ in distribution, so the *-to* series has a
member of each. The members are those of Haspelmath's table, with *amu salam-to* for his *amu
(salam)-to*, and the determiner frame of *amu* is cited with its noun as *X*, as he cites it. The
*amu*-members of the *-na*- and *-tunci*-series, which his table omits as analogous to those of the
*-to*-series, are not entered.

## Main definitions

* `Korean.Indefinites.nka`, `na`, `tunci`: the particles, each taking an interrogative to its
  indefinite.
* `Korean.Indefinites.amuTo`: the *-to*-indefinite of *amu* with a generic noun.
* `Korean.Indefinites.nkaSeries` and the like: the series.

## Main results

* `Korean.Indefinites.isQuexistential`: each interrogative is a quexistential.
* `Korean.Indefinites.forms_toSeries_person`, `forms_toSeries_thing`: the *-to*-series has a
  person member on the interrogative and on *amu*, and a thing member on *amu* alone.
* `Korean.Indefinites.forms_nkaSeries_eq_empty_iff`: the *-nka*-series lacks a member for a
  property and for a determiner.

## Implementation notes

The thing and place members of the *-nka*-series are entered in the forms cited, *mue-nka* and
*eti-sunka*, which the particle does not give on *mues* and *eti*.

## References

* [haspelmath-1997]
-/

@[expose] public section

namespace Korean.Indefinites

/-! ### The particles -/

/-- A particle on a base, directly after a vowel and with *i* after a consonant, as *nwukwu-na*
beside *mues-ina*. In the Yale romanization a base ends in a vowel when its last letter is a
vowel letter or the *y* of *ay*, *ey* and the like. -/
def link (particle base : String) : String :=
  base ++ (if base.toList.getLast?.any (· ∈ ['a', 'e', 'i', 'o', 'u', 'y']) then "-" else "-i") ++
    particle

/-- A particle with an adnominal interrogative stands on the noun, cited as *…*. -/
def onNoun (particle : String) : ProForm → IndefinitePronoun :=
  IndefinitePronoun.ofProForm (· ++ " …-" ++ particle)

/-- The particle *-nka* on an interrogative. -/
def nka : ProForm → IndefinitePronoun := IndefinitePronoun.ofProForm (· ++ "-nka")

/-- The particle *-na* on an interrogative. -/
def na : ProForm → IndefinitePronoun := IndefinitePronoun.ofProForm (link "na")

/-- The particle *-tunci* on an interrogative. -/
def tunci : ProForm → IndefinitePronoun := IndefinitePronoun.ofProForm (link "tunci")

/-- The determiner *amu* with a generic noun of an ontological category and *-to*. -/
def amuTo (noun : String) (c : ProForm.OntologicalCategory) : IndefinitePronoun :=
  { form := "amu " ++ noun ++ "-to", ontology := {c} }

/-! ### The person row -/

/-- Bare *nwukwu* 'who' used as an indefinite. -/
def nwukwu : IndefinitePronoun := ⟨Pronouns.nwukwu⟩

/-- *nwukwu-nka*, the interrogative with *-nka*. -/
def nwukwuNka : IndefinitePronoun := nka Pronouns.nwukwu

/-- *nwukwu-to* 'nobody', the interrogative with *-to* 'also'. -/
def nwukwuTo : IndefinitePronoun :=
  { IndefinitePronoun.ofProForm (· ++ "-to") Pronouns.nwukwu with script := some "누구도" }

/-- *amu salam-to* 'nobody', the determiner *amu* with the generic noun *salam*, which may be
omitted, and *-to*. -/
def amuSalamTo : IndefinitePronoun := amuTo "salam" .person

/-- *nwukwu-na*, the interrogative with *-na*. -/
def nwukwuNa : IndefinitePronoun := { na Pronouns.nwukwu with script := some "누구나" }

/-- *nwukwu-tunci*, the interrogative with *-tunci*. -/
def nwukwuTunci : IndefinitePronoun := tunci Pronouns.nwukwu

/-! ### The series -/

/-- The bare interrogatives used as indefinites. -/
def interrogativeSeries : IndefinitePronoun.Series :=
  ⟨"bare interrogative", Pronouns.quexistentials.image (⟨·⟩)⟩

/-- The *-nka*-series. -/
def nkaSeries : IndefinitePronoun.Series :=
  ⟨"-nka", {nwukwuNka, { nka Pronouns.mues with form := "mue-nka" },
    { nka Pronouns.eti with form := "eti-sunka" }, nka Pronouns.encey}⟩

/-- The *-to*-series, on the interrogatives and on *amu*. -/
def toSeries : IndefinitePronoun.Series :=
  ⟨"-to", {nwukwuTo, amuSalamTo, amuTo "kes" .thing, amuTo "kos" .place, amuTo "ttay" .time,
    amuTo "X" .determiner}⟩

/-- The *-na*-series. -/
def naSeries : IndefinitePronoun.Series :=
  ⟨"-na", {nwukwuNa, na Pronouns.mues, onNoun "na" Pronouns.etten, na Pronouns.eti,
    na Pronouns.encey, onNoun "na" Pronouns.enu}⟩

/-- The *-tunci*-series. -/
def tunciSeries : IndefinitePronoun.Series :=
  ⟨"-tunci", {nwukwuTunci, tunci Pronouns.mues, onNoun "tunci" Pronouns.etten,
    tunci Pronouns.eti, tunci Pronouns.encey, onNoun "tunci" Pronouns.enu}⟩

/-! ### Results -/

/-- Each interrogative is a quexistential: it is an interrogative and, bare, an indefinite. -/
theorem isQuexistential :
    ∀ p ∈ Pronouns.quexistentials,
      p.IsQuexistential Pronouns.interrogatives interrogativeSeries.members :=
  fun _ hp ↦ ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩

/-- The *-to*-series has a person member on the interrogative and one on *amu*. -/
theorem forms_toSeries_person : toSeries.forms .person = {"nwukwu-to", "amu salam-to"} := by
  decide

/-- The *-to*-series has a thing member on *amu* and none on the interrogative. -/
theorem forms_toSeries_thing : toSeries.forms .thing = {"amu kes-to"} := by
  decide

/-- The *-nka*-series has no member for a property or for a determiner. -/
theorem forms_nkaSeries_eq_empty_iff :
    ∀ c ∈ ({.person, .thing, .property, .place, .time, .determiner} :
        Finset ProForm.OntologicalCategory),
      nkaSeries.forms c = ∅ ↔ c = .property ∨ c = .determiner := by
  decide

end Korean.Indefinites
