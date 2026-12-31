module

public import Linglib.Languages.Mandarin.Nouns
public import Linglib.Languages.Mandarin.Pronouns
public import Linglib.Syntax.Category.Pronoun.Indefinite

/-!
# Mandarin indefinite pronouns

Mandarin uses its bare interrogatives, the quexistentials of `Mandarin.Pronouns`, as indefinites,
as *shéi* 'who' for 'someone, anyone', and
derives two series from them with *dōu* and *yě* 'even, also; every, all', *shéi dōu* and *shéi yě*.
Generic nouns such as *rén* 'person' are also used as indefinites, and the determiner *rènhé* 'any'
can be counted a series of its own. The members are those of Haspelmath's table, the bare
interrogatives being its interrogative column, and the generic-noun series is entered with *rén*,
the one generic noun he names; the series are named as he names them.

The bare interrogatives are indefinites in the non-specific non-emphatic functions, from irrealis
through direct negation, and not in specific contexts that lack an element of uncertainty. The
emphatic *dōu* and *yě* series are interchangeable, restricted to direct negation, and preverbal
only. *Rènhé*, used mainly with *dōu*, covers indirect and direct negation, the comparative, and
free choice (Haspelmath, Fig. A.36).

## References

* [haspelmath-1997]
* [li-1992]
* [li-thompson-1981]
-/

@[expose] public section

namespace Mandarin.Indefinites

/-- The generic noun *rén* 'person' used as an indefinite. -/
def ren : IndefinitePronoun :=
  { morphs := [.free Nouns.ren.form], script := some Nouns.ren.hanzi, ontology := {.person} }

/-- Bare *shéi* 'who' used as an indefinite, in questions, as in *Shéi xǐhuan tā ma?* 'Does anyone
like him?' ([haspelmath-1997] A266a), and degraded under direct negation, *?Tā bù xǐhuan shéi*
(A267c, after [li-1992] p. 150), where the emphatic series is used. -/
def shei : IndefinitePronoun := ⟨Pronouns.shei⟩

/-- Bare *shénme* 'what' used as an indefinite, with the span of *shéi* and perfect under direct
negation, *Tā bù xǐhuan shénme* 'He does not like anything' ([haspelmath-1997] A267b). It is also
used in the irrealis imperative *Chī diǎn shénme zài zǒu ba!* 'Please eat a little something before
you leave' (A264, [li-1992] p. 152) and in conditionals (A266b). -/
def shenme : IndefinitePronoun := ⟨Pronouns.shenme⟩

/-- *shéi dōu*, the interrogative with *dōu*, as in *Tā shéi-dōu bù xìnren* 'She doesn't trust
anyone' ([li-thompson-1981] p. 528). Without negation the same formation is 'everyone', and
[haspelmath-1997] (p. 309) leaves open whether the negated uses are indefinites or wide-scope
universals. -/
def sheiDou : IndefinitePronoun :=
  { morphs := [.free "shéi", .free "dōu"], script := some "谁都", ontology := {.person} }

/-- *shéi yě*, the interrogative with *yě*. -/
def sheiYe : IndefinitePronoun :=
  { morphs := [.free "shéi", .free "yě"], script := some "谁也", ontology := {.person} }

/-- The determiner *rènhé* 'any'. It gives free choice under modals, as in *Rènhé shíhou nǐ dōu kěyǐ
lái* 'You can come anytime' ([haspelmath-1997] A270), and occurs in comparatives (A271, a *bǐ*
NP-comparative), under direct negation (A272), and under superordinate negation (A273).
Etymologically it is *rèn* 'allow; appoint' with the old interrogative *hé* 'what' (A.36.2). -/
def renhe : IndefinitePronoun :=
  { morphs := [.free "rènhé"], script := some "任何", ontology := {.determiner} }

/-! ### The series -/

/-- The generic nouns used as indefinites. -/
def genericNounSeries : IndefinitePronoun.Series := ⟨"generic noun", {ren}⟩

/-- The bare interrogatives used as indefinites. -/
def interrogativeSeries : IndefinitePronoun.Series :=
  .ofMarker "bare interrogative" (⟨·⟩) Pronouns.quexistentials

/-- The *dōu* series. -/
def douSeries : IndefinitePronoun.Series :=
  ⟨"dōu", {sheiDou, { morphs := [.free "shénme", .free "dōu"], ontology := {.thing} },
    { morphs := [.free "shénme", .free "dìfang", .free "dōu"], ontology := {.place} },
    { morphs := [.free "něi", .free "…", .free "dōu"], ontology := {.determiner} }}⟩

/-- The *yě* series. -/
def yeSeries : IndefinitePronoun.Series :=
  ⟨"yě", {sheiYe, { morphs := [.free "shénme", .free "yě"], ontology := {.thing} },
    { morphs := [.free "shénme", .free "dìfang", .free "yě"], ontology := {.place} }}⟩

/-- The series of the determiner *rènhé*. -/
def renheSeries : IndefinitePronoun.Series := ⟨"rènhé", {renhe}⟩

/-- Each interrogative is a quexistential: it is an interrogative and, bare, an indefinite. -/
theorem isQuexistential :
    ∀ p ∈ Pronouns.quexistentials,
      p.IsQuexistential Pronouns.interrogatives interrogativeSeries.members :=
  fun _ ↦ ProForm.isQuexistential_of_mem

end Mandarin.Indefinites
