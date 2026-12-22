module

public import Linglib.Languages.HindiUrdu.Agreement
public import Linglib.Syntax.Category.Pronoun.Interrogative
public import Linglib.Syntax.Category.Pronoun.Personal

/-!
# Hindi-Urdu pronouns

A Hindi-Urdu pronoun has a direct and an oblique form, as a noun does, and a postposition follows
its oblique, *mujh-se* 'from me' beside *laRke-se* 'from the boy'. It departs from the rule with
three postpositions. The first and second persons take *ne* on the direct form, *mãĩ-ne*, and the
plurals of the other pronouns on a form of their own, *unhõ-ne*. With *ko* there is one word beside
the regular two, *mujhe* and *mujh-ko* (Spencer (8), (20); Greaves §§165, 173, 183). With *kaa* the
first and second persons have a possessive adjective instead, *meraa* 'my' (Greaves §169). Each
pronoun is therefore a `HindiUrdu.Nominal` that lists these forms. The polite *aap* lists none,
being "subject to no inflectional changes" (Greaves §177).

There is no third person pronoun apart from the demonstratives, proximate *yah* and remote *vah*
(Greaves §173). Apart from their direct forms, these, the relative *jo* and the interrogative *kaun*
'who' differ only in their initial (Greaves §§182–183).

Address distinguishes the intimate *tuu*, the familiar *tum* and the polite *aap*. *Tum* and *aap*
are plural in agreement for one addressee as for several, *tum* with the second person and *aap*
with the third, and *ye* and *ve* serve for one respected person in the same way (Snell §§1.1, 2.4;
Greaves §§174, 177).

## Main definitions

* `HindiUrdu.Pronouns.Inflection`: the nominals of the pronouns, listed as
  `HindiUrdu.Pronouns.nominals`.
* `HindiUrdu.Pronouns.Row`, `HindiUrdu.Pronouns.table`: the rows of the personal pronouns, and the
  words of each by case.
* `HindiUrdu.Pronouns.personal`: the personal pronouns, one for each word of the table.
* `HindiUrdu.Pronouns.addresseeSg`, `HindiUrdu.Pronouns.addresseePl`: the second person at each
  grade.

## Main results

* `HindiUrdu.Pronouns.exists_marking_ne_iff`: some pronoun is irregular with a postposition exactly
  when the postposition marks a grammatical function, an argument or the possessor.
* `HindiUrdu.Pronouns.exists_marking_nontrivial_iff`: only *ko* has two forms with a pronoun.
* `HindiUrdu.Pronouns.marking_participant_kaa`: a possessive is a declined modifier, with the
  endings of *kaa* and of the adjective.
* `HindiUrdu.Pronouns.Row.agreement_factorsThrough`: rows with one pronoun have one agreement.
* `HindiUrdu.Pronouns.Row.person_agreement_ne_iff`: *aap* alone agrees as another person than the
  one it is used for.

## Implementation notes

* A word that stands for a pronoun and a postposition together is Spencer's portmanteau of the two
  (§6), so it is listed with the postposition and is not a further case form of the pronoun. Its
  comparative case values are read off the postposition, by `HindiUrdu.Nominal.words`.
* Spencer's tables leave out the possessives and *aap*, which are Greaves's.
* Left out are the words for a pronoun and the particle *hii*, as *mujhii* (Spencer (21)), and the
  use of the forms in *-hõ* with other postpositions, as *unhõ-se* (Greaves §173). Left out too is
  *kyaa* 'what', which Spencer gives the oblique of *kaun* (20) and Greaves calls indeclinable
  (§187).

## References

* [greaves-1921]
* [snell-2009]
* [spencer-2005]
-/

@[expose] public section

namespace HindiUrdu

/-- The honorific grades of Hindi-Urdu pronouns, lowest first. -/
inductive Grade where
  /-- The intimate grade, *tuu*. -/
  | intimate
  /-- The familiar grade, *tum*. -/
  | familiar
  /-- The polite grade, *aap*. -/
  | polite
  deriving DecidableEq, Fintype, Repr

instance : LinearOrder Grade := LinearOrder.lift' Grade.ctorIdx (by decide)

namespace Pronouns

open Adpositions
open HindiUrdu.Agreement (Cell declined ending)
open _root_.Agreement (Features)

/-! ### Inflection -/

namespace Inflection

/-- A first or second person pronoun by its direct and oblique forms, its word with *ko* and the
stem of its possessive. *Ne* follows the direct form. -/
def participant (direct oblique object possessive : String) : Nominal where
  direct := direct
  oblique := oblique
  listed := [
    (ne, {.free direct :: ne.morphs}),
    (ko, {.free oblique :: ko.morphs, [.free object]}),
    (kaa, {[.free (possessive ++ "aa")]})]

/-- The singular of a demonstrative, relative or interrogative pronoun by its direct form and the
initial of the others. -/
def singularOf (direct initial : String) : Nominal where
  direct := direct
  oblique := initial ++ "s"
  listed := [(ko, {.free (initial ++ "s") :: ko.morphs, [.free (initial ++ "se")]})]

/-- The plural of a demonstrative, relative or interrogative pronoun by its direct form and the
initial of the others. *Ne* follows a form in *-hõ*. -/
def pluralOf (direct initial : String) : Nominal where
  direct := direct
  oblique := initial ++ "n"
  listed := [
    (ne, {.free (initial ++ "nhõ") :: ne.morphs}),
    (ko, {.free (initial ++ "n") :: ko.morphs, [.free (initial ++ "nhẽ")]})]

/-- *mãĩ* 'I' ([spencer-2005] (20), [greaves-1921] §165). -/
def maii : Nominal :=
  participant (direct := "mãĩ") (oblique := "mujh") (object := "mujhe") (possessive := "mer")

/-- *tuu*, the intimate 'you' ([spencer-2005] (20), [greaves-1921] §165). -/
def tuu : Nominal :=
  participant (direct := "tuu") (oblique := "tujh") (object := "tujhe") (possessive := "ter")

/-- *ham* 'we' ([spencer-2005] (20), [greaves-1921] §165). -/
def ham : Nominal :=
  participant (direct := "ham") (oblique := "ham") (object := "hamẽ") (possessive := "hamaar")

/-- *tum*, the familiar 'you' ([spencer-2005] (20), [greaves-1921] §165). -/
def tum : Nominal :=
  participant (direct := "tum") (oblique := "tum") (object := "tumhẽ") (possessive := "tumhaar")

/-- *aap*, the polite 'you', which has one form throughout ([greaves-1921] §177). -/
def aap : Nominal := { direct := "aap", oblique := "aap" }

/-- *yah* 'this' ([spencer-2005] (20), [greaves-1921] §173). -/
def yah : Nominal := singularOf "yah" "i"

/-- *ye* 'these' ([spencer-2005] (20), [greaves-1921] §173). -/
def ye : Nominal := pluralOf "ye" "i"

/-- *vah* 'that' ([spencer-2005] (20), [greaves-1921] §173). -/
def vah : Nominal := singularOf "vah" "u"

/-- *ve* 'those' ([spencer-2005] (20), [greaves-1921] §173). -/
def ve : Nominal := pluralOf "ve" "u"

/-- The relative *jo*, singular ([spencer-2005] (20), [greaves-1921] §183). -/
def jo : Nominal := singularOf "jo" "ji"

/-- The relative *jo*, plural ([spencer-2005] (20), [greaves-1921] §183). -/
def joPl : Nominal := pluralOf "jo" "ji"

/-- The interrogative *kaun* 'who', singular ([spencer-2005] (20), [greaves-1921] §183). -/
def kaun : Nominal := singularOf "kaun" "ki"

/-- The interrogative *kaun* 'who', plural ([spencer-2005] (20), [greaves-1921] §183). -/
def kaunPl : Nominal := pluralOf "kaun" "ki"

end Inflection

/-- The nominals of the pronouns. -/
def nominals : List Nominal :=
  open Inflection in [maii, tuu, ham, tum, aap, yah, ye, vah, ve, jo, joPl, kaun, kaunPl]

/-- Some pronoun is irregular with a simple postposition exactly when the postposition marks a
grammatical function: with *ne*, *ko* and *kaa*, which mark the arguments and the possessor, and
not with *se*, *mẽ*, *par* or *tak*. -/
theorem exists_marking_ne_iff : ∀ p ∈ inventory,
    (∃ n ∈ nominals, Nominal.marking.realize n p ≠ {n.phrase p}) ↔
      ∃ f ∈ p.functions, f.kind = .grammatical := by
  decide +kernel

/-- *Ko* is the one simple postposition with which a pronoun has two forms. -/
theorem exists_marking_nontrivial_iff : ∀ p ∈ inventory,
    (∃ n ∈ nominals, (Nominal.marking.realize n p).Nontrivial) ↔ p = ko := by
  decide +kernel

/-- The possessive of a first or second person pronoun is the declined modifier on its stem, in the
masculine singular direct, the form in which *kaa* is recorded. -/
theorem marking_participant_kaa (direct oblique object possessive : String) (x : Cell)
    (hg : x .gender = .masculine) (hn : (x .number : Number) = .singular)
    (hc : x .case = .direct) :
    Nominal.marking.realize (Inflection.participant direct oblique object possessive) kaa =
      {[.free ((declined possessive).form x)]} := by
  have h : ∀ n : Agreement.numberSystem, (n : Number) = .singular →
      ending .masculine n .direct = "aa" := by decide
  have h' : (declined possessive).form x = possessive ++ "aa" := by
    simp only [declined, hg, hc, h _ hn]
  rw [h']
  rfl

/-! ### The personal pronouns -/

/-- The two series of demonstratives. -/
inductive Series where
  /-- The proximate series, *yah* and *ye*. -/
  | proximate
  /-- The remote series, *vah* and *ve*. -/
  | remote
  deriving DecidableEq, Fintype, Repr

/-- The rows of the personal pronouns. -/
inductive Row where
  /-- The speaker. -/
  | speaker
  /-- The speaker with others. -/
  | speakers
  /-- One addressee, by grade. -/
  | addressee (g : Grade)
  /-- Several addressees, by grade. -/
  | addressees (g : Grade)
  /-- One third party, by series and grade. -/
  | other (s : Series) (g : Grade)
  /-- Several third parties, by series. -/
  | others (s : Series)
  deriving DecidableEq, Fintype, Repr

namespace Row

open Inflection in
/-- The nominal of a row. *Tum* is the plural of *tuu*, and in the third person only the polite
grade is distinguished, by the plural. -/
def nominal : Row → Nominal
  | speaker => maii
  | speakers => ham
  | addressee .intimate => tuu
  | addressee .familiar | addressees .intimate | addressees .familiar => tum
  | addressee .polite | addressees .polite => aap
  | other .proximate .polite | others .proximate => ye
  | other .remote .polite | others .remote => ve
  | other .proximate _ => yah
  | other .remote _ => vah

/-- The person and number of a row. -/
def features : Row → Features
  | speaker => .personNumber .first .singular
  | speakers => .personNumber .first .plural
  | addressee _ => .personNumber .second .singular
  | addressees _ => .personNumber .second .plural
  | other _ _ => .personNumber .third .singular
  | others _ => .personNumber .third .plural

/-- The person and number that the pronoun of a row agrees as: *tum ho* 'you are', with the second
person plural, but *aap haĩ* 'you are' as *ve haĩ* 'they are' ([snell-2009] §1.1). -/
def agreement : Row → Features
  | addressee .familiar => .personNumber .second .plural
  | addressee .polite | addressees .polite | other _ .polite => .personNumber .third .plural
  | r => r.features

/-- Rows with one pronoun have one agreement, so that *tum*, *aap*, *ye* and *ve* agree alike for
one referent and for several. -/
theorem agreement_factorsThrough : agreement.FactorsThrough nominal := by
  intro x y
  revert x y
  decide +kernel

/-- A pronoun agrees as another person than the one it is used for exactly when it is *aap*. -/
theorem person_agreement_ne_iff (x : Row) :
    x.agreement.person ≠ x.features.person ↔ x.nominal = Inflection.aap := by
  revert x
  decide +kernel

end Row

/-- The words of each row by comparative case value. -/
def table (x : Row × _root_.Case) : Finset String := x.1.nominal.words x.2

/-- The pronoun `f`, filling every cell the table gives it. -/
def entry (f : String) : PersonalPronoun where
  toPronoun := .ofTable (fun x : Row × _root_.Case ↦ x.1.features.set .case x.2) table f
  agreement := .shared (Morphology.formCellsOf table f) (·.1.agreement)

/-- The personal pronouns, one for each word of the table. -/
def personal : Finset PersonalPronoun := (Finset.univ.biUnion table).image entry

/-- *mãĩ* 'I'. -/
def maii : PersonalPronoun := entry "mãĩ"

/-- *tuu* 'you', intimate. -/
def tuu : PersonalPronoun := entry "tuu"

/-- *ham* 'we', direct and oblique. -/
def ham : PersonalPronoun := entry "ham"

/-- *tum* 'you', familiar, direct and oblique. -/
def tum : PersonalPronoun := entry "tum"

/-- *aap* 'you', polite, direct and oblique. -/
def aap : PersonalPronoun := entry "aap"

/-- The second person singular at each grade. -/
def addresseeSg : Grade → PersonalPronoun
  | .intimate => tuu
  | .familiar => tum
  | .polite => aap

/-- The second person plural at each grade. *Tum* is the plural of *tuu*. -/
def addresseePl : Grade → PersonalPronoun
  | .intimate | .familiar => tum
  | .polite => aap

/-! ### The interrogative pronoun -/

/-- *kaun* 'who'. -/
def kaun : InterrogativePronoun := { morphs := [.free "kaun"], ontology := {.person} }

end Pronouns

end HindiUrdu
