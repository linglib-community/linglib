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
def link (particle : String) (base : List Morphology.Morph) : List Morphology.Morph :=
  base ++ [.suff ((if (Morphology.Morph.surface base).toList.getLast?.any
    (· ∈ ['a', 'e', 'i', 'o', 'u', 'y']) then "" else "i") ++ particle)]

/-- A particle with an adnominal interrogative stands on the noun, cited as *…*. -/
def onNoun (particle : String) : ProForm → IndefinitePronoun :=
  IndefinitePronoun.ofProForm (· ++ [.free "…", .suff particle])

/-- The particle *-nka* on an interrogative. -/
def nka : ProForm → IndefinitePronoun := IndefinitePronoun.ofProForm (· ++ [.suff "nka"])

/-- The particle *-na* on an interrogative. -/
def na : ProForm → IndefinitePronoun := IndefinitePronoun.ofProForm (link "na")

/-- The particle *-tunci* on an interrogative. -/
def tunci : ProForm → IndefinitePronoun := IndefinitePronoun.ofProForm (link "tunci")

/-- The determiner *amu* with a generic noun of an ontological category and *-to*. -/
def amuTo (noun : String) (c : ProForm.OntologicalCategory) : IndefinitePronoun :=
  { morphs := [.free "amu", .free noun, .suff "to"], ontology := {c} }

/-! ### The person row -/

/-- Bare *nwukwu* 'who' used as a general indefinite, from the specific functions through indirect
negation. It is not a polarity item. -/
def nwukwu : IndefinitePronoun := ⟨Pronouns.nwukwu⟩

/-- *nwukwu-nka*, the interrogative with *-nka*. -/
def nwukwuNka : IndefinitePronoun := nka Pronouns.nwukwu

/-- *nwukwu-to* 'anybody', 'nobody', the interrogative with the additive particle *-to* 'also', used
under indirect negation, under direct negation with a negated verb, as in *Ku sonye-nun nwukwu-to an
po-ass-ta* 'The girl did not see anybody', and in the standard of comparison ([haspelmath-1997]
Fig. A.39, (A292)–(A294)). -/
def nwukwuTo : IndefinitePronoun :=
  { IndefinitePronoun.ofProForm (· ++ [.suff "to"]) Pronouns.nwukwu with script := some "누구도" }

/-- *amu salam-to* 'nobody', the determiner *amu* with the generic noun *salam*, which may be
omitted, and *-to*. -/
def amuSalamTo : IndefinitePronoun := amuTo "salam" .person

/-- *nwukwu-na* 'anybody', the interrogative with *-na*, the free-choice item of *Nwukwu-na i
muncey-lul phul swu-iss-ta* 'Anybody can solve this problem' ([haspelmath-1997] (A291)). *-na* is
the adversative mood of the copula and also means 'or'; it is not an additive particle. -/
def nwukwuNa : IndefinitePronoun := { na Pronouns.nwukwu with script := some "누구나" }

/-- *nwukwu-tunci*, the interrogative with *-tunci*. -/
def nwukwuTunci : IndefinitePronoun := tunci Pronouns.nwukwu

/-! ### The series -/

/-- The bare interrogatives used as indefinites. -/
def interrogativeSeries : IndefinitePronoun.Series :=
  .ofMarker "bare interrogative" (⟨·⟩) Pronouns.quexistentials

/-- The *-nka*-series. -/
def nkaSeries : IndefinitePronoun.Series :=
  ⟨"-nka", {nwukwuNka, { nka Pronouns.mues with morphs := [.free "mue", .suff "nka"] },
    { nka Pronouns.eti with morphs := [.free "eti", .suff "sunka"] }, nka Pronouns.encey}⟩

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
  fun _ ↦ ProForm.isQuexistential_of_mem

/-- The *-to*-series has a person member on the interrogative and one on *amu*. -/
example : toSeries.forms .person = {"nwukwu-to", "amu salam-to"} := by
  decide

/-- The *-to*-series has a thing member on *amu* and none on the interrogative. -/
example : toSeries.forms .thing = {"amu kes-to"} := by
  decide

/-- The *-nka*-series has no member for a property or for a determiner. -/
example :
    ∀ c ∈ ({.person, .thing, .property, .place, .time, .determiner} :
        Finset ProForm.OntologicalCategory),
      nkaSeries.forms c = ∅ ↔ c = .property ∨ c = .determiner := by
  decide

end Korean.Indefinites
