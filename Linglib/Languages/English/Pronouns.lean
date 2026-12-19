module

public import Linglib.Syntax.Category.Pronoun.Personal
public import Linglib.Syntax.Category.Pronoun.Demonstrative
public import Linglib.Syntax.Category.Pronoun.Interrogative
public import Linglib.Syntax.Category.Pronoun.Reciprocal
public import Linglib.Syntax.Category.Pronoun.Reflexive
public import Linglib.Syntax.Category.Pronoun.Reference

/-!
# English pronouns

This file defines the English personal, reflexive, reciprocal, interrogative and demonstrative
pronouns.

The personal pronouns distinguish a nominative from an accusative form, except *you* and *it*,
and distinguish gender in the third person singular only. *You* serves one addressee or several,
and *we* makes no clusivity distinction. *They* and *them* serve a single referent as well as
several; singular *they* bears no gender feature, where *he*, *she* and *it* each bear one. Every
personal pronoun has a reflexive in *-self* or *-selves*, singular *they* having *themself*
beside *themselves*. The reciprocals *each other* and *one another* are two-part noun phrases
rather than dedicated pronouns. The interrogatives ask about a person, a thing, a place, a time
or a manner, or choose among the referents of a noun. The demonstratives contrast a proximal with
a distal form in each number, and each stands before a noun and alone.

## Main definitions

* `English.Pronouns.personal` — the personal pronoun inventory
* `English.Pronouns.paradigm` — its forms for each referential category
* `English.Pronouns.reflexives`, `English.Pronouns.reciprocals`,
  `English.Pronouns.interrogatives`, `English.Pronouns.demonstratives` — the other series

## Main results

* `English.Pronouns.third_singular_of_gender` — gender is marked in the third person singular only
* `English.Pronouns.paradigm_addressee`, `English.Pronouns.paradigm_speakerAddressee`,
  `English.Pronouns.paradigm_others_subset` — the forms do not distinguish the number of
  addressees or clusivity, and the plural third person forms also serve a single referent
* `English.Pronouns.exists_reflexive` — every personal pronoun has a reflexive with its person,
  number and gender

## References

* [L. Konnelly and E. Cowper, *Gender diversity and morphosyntax: An account of singular
  they* (2020)][konnelly-cowper-2020]
* [J. E. Arnold, *Two kinds of singular they: A usage-based model* (2026)][arnold-2026]
* [M. Balhorn, *The rise of epicene they* (2004)][balhorn-2004]
-/

@[expose] public section

namespace English.Pronouns

/-! ### Personal pronouns -/

/-- The first person singular nominative *I*. -/
def i : PersonalPronoun :=
  { morphs := [.free "I"],
    cells := {.of (person := some .first) (number := some .singular) (case := some .nom)} }

/-- The first person singular accusative *me*. -/
def me : PersonalPronoun :=
  { morphs := [.free "me"],
    cells := {.of (person := some .first) (number := some .singular) (case := some .acc)} }

/-- The first person plural nominative *we*. -/
def we : PersonalPronoun :=
  { morphs := [.free "we"],
    cells := {.of (person := some .first) (number := some .plural) (case := some .nom)} }

/-- The first person plural accusative *us*. -/
def us : PersonalPronoun :=
  { morphs := [.free "us"],
    cells := {.of (person := some .first) (number := some .plural) (case := some .acc)} }

/-- The second person singular *you*, one form for both cases. -/
def you : PersonalPronoun :=
  { morphs := [.free "you"],
    cells := {
      .of (person := some .second) (number := some .singular) (case := some .nom),
      .of (person := some .second) (number := some .singular) (case := some .acc)} }

/-- The second person plural *you*, one form for both cases. -/
def you_pl : PersonalPronoun :=
  { morphs := [.free "you"],
    cells := {
      .of (person := some .second) (number := some .plural) (case := some .nom),
      .of (person := some .second) (number := some .plural) (case := some .acc)} }

/-- The third person singular masculine nominative *he*. -/
def he : PersonalPronoun :=
  { morphs := [.free "he"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Masc)
        (case := some .nom)} }

/-- The third person singular masculine accusative *him*. -/
def him : PersonalPronoun :=
  { morphs := [.free "him"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Masc)
        (case := some .acc)} }

/-- The third person singular feminine nominative *she*. -/
def she : PersonalPronoun :=
  { morphs := [.free "she"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Fem)
        (case := some .nom)} }

/-- The third person singular feminine accusative *her*. -/
def her : PersonalPronoun :=
  { morphs := [.free "her"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Fem)
        (case := some .acc)} }

/-- The third person singular neuter *it*, one form for both cases. -/
def it : PersonalPronoun :=
  { morphs := [.free "it"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Neut)
        (case := some .nom),
      .of (person := some .third) (number := some .singular) (gender := some .Neut)
        (case := some .acc)} }

/-- The third person plural nominative *they*. -/
def they : PersonalPronoun :=
  { morphs := [.free "they"],
    cells := {.of (person := some .third) (number := some .plural) (case := some .nom)} }

/-- The third person plural accusative *them*. -/
def them : PersonalPronoun :=
  { morphs := [.free "them"],
    cells := {.of (person := some .third) (number := some .plural) (case := some .acc)} }

/-- Singular *they* in the nominative, for a referent of unknown or unspecified gender and for
a person whose pronoun it is ([balhorn-2004], [arnold-2026]). It bears no gender feature
([konnelly-cowper-2020]). -/
def they_sg : PersonalPronoun :=
  { morphs := [.free "they"],
    cells := {.of (person := some .third) (number := some .singular) (case := some .nom)} }

/-- Singular *they* in the accusative. -/
def them_sg : PersonalPronoun :=
  { morphs := [.free "them"],
    cells := {.of (person := some .third) (number := some .singular) (case := some .acc)} }

/-- The personal pronoun inventory. -/
def personal : Finset PersonalPronoun :=
  {i, me, we, us, you, you_pl, he, him, she, her, it, they, them, they_sg, them_sg}

/-- Gender is marked in the third person singular only. -/
theorem third_singular_of_gender :
    ∀ p ∈ personal, p.gender.isSome → p.person = some .third ∧ p.number = some .singular := by
  decide

/-- The forms of each referential category. -/
def paradigm : Person.Category → Finset String := PersonalPronoun.paradigm personal

/-- *You* does not distinguish one addressee from several. -/
theorem paradigm_addressee : paradigm .addressee = paradigm .addresseeOthers := by
  decide +kernel

/-- *We* does not distinguish a group with the addressee from one without. -/
theorem paradigm_speakerAddressee : paradigm .speakerAddressee = paradigm .speakerOthers := by
  decide +kernel

/-- The forms for several others, *they* and *them*, also serve a single other. -/
theorem paradigm_others_subset : paradigm .others ⊆ paradigm .other := by
  decide +kernel

/-! ### Genitive pronouns

The genitive forms are pronouns, the subjects of the noun phrases they introduce, as Universal
Dependencies tags them; `English.Determiners.my` records *my* as a determiner instead. -/

/-- The first person singular genitive *my*. -/
def my : PersonalPronoun :=
  { morphs := [.free "my"],
    cells := {.of (person := some .first) (number := some .singular) (case := some .gen)} }

/-- The third person singular masculine genitive *his*. -/
def his : PersonalPronoun :=
  { morphs := [.free "his"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Masc)
        (case := some .gen)} }

/-- The third person plural genitive *their*. -/
def their : PersonalPronoun :=
  { morphs := [.free "their"],
    cells := {.of (person := some .third) (number := some .plural) (case := some .gen)} }

/-! ### Reflexive pronouns -/

/-- The reflexive of a personal pronoun, with the person, number and gender of its cells. -/
def reflexive (p : PersonalPronoun) (form : String) : ReflexivePronoun :=
  { morphs := [.free form], cells := p.cells.image Agreement.Features.index }

/-- The first person singular reflexive *myself*. -/
def myself : ReflexivePronoun := reflexive me "myself"

/-- The second person singular reflexive *yourself*. -/
def yourself : ReflexivePronoun := reflexive you "yourself"

/-- The third person singular masculine reflexive *himself*. -/
def himself : ReflexivePronoun := reflexive him "himself"

/-- The third person singular feminine reflexive *herself*. -/
def herself : ReflexivePronoun := reflexive her "herself"

/-- The third person singular neuter reflexive *itself*. -/
def itself : ReflexivePronoun := reflexive it "itself"

/-- The first person plural reflexive *ourselves*. -/
def ourselves : ReflexivePronoun := reflexive us "ourselves"

/-- The second person plural reflexive *yourselves*. -/
def yourselves : ReflexivePronoun := reflexive you_pl "yourselves"

/-- The third person plural reflexive *themselves*. -/
def themselves : ReflexivePronoun := reflexive them "themselves"

/-- The reflexive *themself* of singular *they*. -/
def themself : ReflexivePronoun := reflexive them_sg "themself"

/-- The reflexive pronoun inventory. -/
def reflexives : Finset ReflexivePronoun :=
  {myself, yourself, himself, herself, itself, ourselves, yourselves, themselves, themself}

/-- Every personal pronoun has a reflexive with its person, number and gender. -/
theorem exists_reflexive :
    ∀ p ∈ personal, ∃ r ∈ reflexives,
      r.person = p.person ∧ r.number = p.number ∧ r.gender = p.gender := by
  decide

/-! ### Reciprocal pronouns -/

/-- The reciprocal *each other*, a two-part noun phrase, plural as its antecedent is. -/
def eachOther : ReciprocalPronoun :=
  { morphs := [.free "each", .free "other"], cells := {.of (number := some .plural)},
    strategy := .bipartiteNP }

/-- The reciprocal *one another*, a two-part noun phrase, plural as its antecedent is. -/
def oneAnother : ReciprocalPronoun :=
  { morphs := [.free "one", .free "another"], cells := {.of (number := some .plural)},
    strategy := .bipartiteNP }

/-- The reciprocal pronoun inventory. -/
def reciprocals : Finset ReciprocalPronoun := {eachOther, oneAnother}

/-! ### Interrogative pronouns -/

/-- The interrogative *who*, for persons. -/
def who : InterrogativePronoun := { morphs := [.free "who"], ontology := {.person} }

/-- The accusative *whom* of *who*. -/
def whom : InterrogativePronoun :=
  { morphs := [.free "whom"], cells := {.of (case := some .acc)}, ontology := {.person} }

/-- The interrogative *what*, for things. -/
def what : InterrogativePronoun := { morphs := [.free "what"], ontology := {.thing} }

/-- The interrogative *where*, for places. -/
def where_ : InterrogativePronoun := { morphs := [.free "where"], ontology := {.place} }

/-- The interrogative *when*, for times. -/
def when_ : InterrogativePronoun := { morphs := [.free "when"], ontology := {.time} }

/-- The interrogative *how*, for manners. -/
def how : InterrogativePronoun := { morphs := [.free "how"], ontology := {.manner} }

/-- The interrogative *which*, a determiner, for a choice among the referents of its noun. -/
def which : InterrogativePronoun := { morphs := [.free "which"], ontology := {.determiner} }

/-- The interrogative pronoun inventory. -/
def interrogatives : Finset InterrogativePronoun := {who, whom, what, where_, when_, how, which}

/-! ### Demonstratives -/

/-- The singular proximal demonstrative *this*, a determiner before a noun and a pronoun alone. -/
def this_ : DemonstrativePronoun :=
  { morphs := [.free "this"], cells := {.personNumber .third .singular}, ontology := {.determiner},
    cats := {.DET, .PRON}, deixis := some ⟨.speaker, .plus⟩ }

/-- The singular distal demonstrative *that*. -/
def that_ : DemonstrativePronoun :=
  { morphs := [.free "that"], cells := {.personNumber .third .singular}, ontology := {.determiner},
    cats := {.DET, .PRON}, deixis := some ⟨.speaker, .minus⟩ }

/-- The plural proximal demonstrative *these*. -/
def these : DemonstrativePronoun :=
  { morphs := [.free "these"], cells := {.personNumber .third .plural}, ontology := {.determiner},
    cats := {.DET, .PRON}, deixis := some ⟨.speaker, .plus⟩ }

/-- The plural distal demonstrative *those*. -/
def those : DemonstrativePronoun :=
  { morphs := [.free "those"], cells := {.personNumber .third .plural}, ontology := {.determiner},
    cats := {.DET, .PRON}, deixis := some ⟨.speaker, .minus⟩ }

/-- The demonstratives, each a determiner before a noun and a pronoun alone. -/
def demonstratives : List DemonstrativePronoun := [this_, that_, these, those]

end English.Pronouns
