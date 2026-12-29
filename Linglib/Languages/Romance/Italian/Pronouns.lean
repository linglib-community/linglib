module

public import Linglib.Syntax.Category.Pronoun.Personal
public import Linglib.Syntax.Category.Pronoun.Reflexive
public import Mathlib.Data.Fintype.Prod

/-!
# Italian pronouns

Italian has a *tonic* series of personal pronouns and an *atonic* series of object pronouns. The
tonic first and second person singular distinguish the subject forms *io* and *tu* from the
non-subject forms *me* and *te*. The tonic second person distinguishes familiar *tu* and *voi* from
polite *Lei*, which agrees as a third person feminine singular, and the archaic polite plural
*Loro*, which agrees as a third person plural.

The atonic first and second persons, *mi*, *ti*, *ci*, and *vi*, have one form each for direct
object, indirect object, and reflexive use. Only the third person distinguishes the three. The
atonic forms are clitics except the plural dative *loro*, which Cardinaletti and Starke class as
weak.

## Main definitions

* `Italian.Pronouns.personal`: the tonic series.
* `Italian.Pronouns.atonic`: the atonic object pronouns by person, number, gender, and case.
* `Italian.Pronouns.accusative`, `Italian.Pronouns.dative`, `Italian.Pronouns.reflexive`: the atonic
  series.

## Main results

* `Italian.Pronouns.atonic_acc_eq_atonic_dat_iff`: the accusative and the dative differ in the third
  person alone.
* `Italian.Pronouns.phiCompat_si_iff`: reflexive *si* agrees with whatever agrees as a third person.
* `Italian.Pronouns.strength_eq_weak_iff`: dative *loro* is the only atonic form that is not a
  clitic.

## Implementation notes

An atonic pronoun is a form with every cell the tables give it, so *mi* is one clitic with the
accusative and the dative of the first person singular, as Table 6.A gives it, and *le* one clitic
with a singular dative and a plural accusative cell. The variants *me*, *te*, *glie*, *ce*, and
*ve* that clitics take before another clitic (§6.2) are not recorded.

## References

* [adamson-zompi-2025]
* [maiden-robustelli-2007]
* [cardinaletti-starke-1999]
-/

@[expose] public section

namespace Italian

/-- The honorific grades of Italian pronouns, lowest first. -/
inductive Grade where
  /-- The familiar grade, *tu* and *voi*. -/
  | familiar
  /-- The polite grade, *Lei* and *Loro*. -/
  | polite
  deriving DecidableEq, Fintype, Repr

instance : LinearOrder Grade := LinearOrder.lift' Grade.ctorIdx (by decide)

namespace Pronouns

/-! ### The tonic series -/

/-- *io*, the first person singular subject form. -/
def io : PersonalPronoun :=
  { morphs := [.free "io"], cells := {.personNumber .first .singular}, strength := some .strong }

/-- *tu*, the familiar second person singular subject form. -/
def tu : PersonalPronoun :=
  { morphs := [.free "tu"], cells := {.personNumber .second .singular}, strength := some .strong }

/-- *me*, the first person singular non-subject form
([maiden-robustelli-2007] §6.19, p. 114). -/
def me_tonic : PersonalPronoun :=
  { morphs := [.free "me"], cells := {.personNumber .first .singular}, strength := some .strong }

/-- *te*, the familiar second person singular non-subject form
([maiden-robustelli-2007] §6.19, p. 114). -/
def te_tonic : PersonalPronoun :=
  { morphs := [.free "te"], cells := {.personNumber .second .singular}, strength := some .strong }

/-- The polite second person singular *Lei*, the V form. It agrees as a third person feminine
singular, patterns with the feminine singular clitics and binds the third-person reflexive *si*,
but it denotes the addressee, so it triggers PCC and Fancy Constraint effects and second person
plural resolved agreement in coordination ([adamson-zompi-2025]). -/
def lei_formal : PersonalPronoun :=
  { morphs := [.free "Lei"], cells := {.personNumber .second .singular}, strength := some .strong,
    agreement := (Agreement.Features.personNumber .third .singular).set .gender .Fem }

/-- *lui*, third person singular masculine. -/
def lui : PersonalPronoun :=
  { morphs := [.free "lui"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Masc)},
    strength := some .strong }

/-- *lei*, third person singular feminine. -/
def lei : PersonalPronoun :=
  { morphs := [.free "lei"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Fem)},
    strength := some .strong }

/-- *noi*, first person plural. -/
def noi : PersonalPronoun :=
  { morphs := [.free "noi"], cells := {.personNumber .first .plural}, strength := some .strong }

/-- *voi*, the familiar second person plural, also general in modern Italian. -/
def voi : PersonalPronoun :=
  { morphs := [.free "voi"], cells := {.personNumber .second .plural}, strength := some .strong }

/-- The polite second person plural *Loro*, archaic and largely replaced by *voi*. Like *Lei* it
is identical in form to the third person pronoun and takes third person plural verb forms
([maiden-robustelli-2007]), and it denotes the addressees. -/
def loro_formal : PersonalPronoun :=
  { morphs := [.free "Loro"], cells := {.personNumber .second .plural}, strength := some .strong,
    agreement := .personNumber .third .plural }

/-- *loro*, third person plural. -/
def loro : PersonalPronoun :=
  { morphs := [.free "loro"], cells := {.personNumber .third .plural}, strength := some .strong }

/-- Polite *Lei* agrees as a feminine, as third person *lei* does. -/
theorem gender_lei_formal :
    lei_formal.gender = none ∧ lei.gender = some .Fem ∧
      lei_formal.agreement .gender = lei.agreement .gender := by
  decide

/-- The second person singular at each grade. -/
def addresseeSg : Grade → PersonalPronoun
  | .familiar => tu
  | .polite => lei_formal

/-- The second person plural at each grade. -/
def addresseePl : Grade → PersonalPronoun
  | .familiar => voi
  | .polite => loro_formal

/-- The strong-pronoun inventory. -/
def personal : Finset PersonalPronoun :=
  {io, me_tonic, tu, te_tonic, lei_formal, lui, lei, noi, voi, loro_formal, loro}

/-! ### The atonic series -/

/-- The rows of the atonic pronouns: a person and number each, and in the third person a gender. -/
inductive Row where
  | sg1 | sg2 | sg3m | sg3f | pl1 | pl2 | pl3m | pl3f
  deriving DecidableEq, Fintype, Repr

/-- The person of a row. -/
def Row.person : Row → Person
  | .sg1 | .pl1 => .first
  | .sg2 | .pl2 => .second
  | .sg3m | .sg3f | .pl3m | .pl3f => .third

/-- The number of a row. -/
def Row.number : Row → Number
  | .sg1 | .sg2 | .sg3m | .sg3f => .singular
  | .pl1 | .pl2 | .pl3m | .pl3f => .plural

/-- The gender of a row, marked in the third person alone. -/
def Row.gender : Row → Option UD.Gender
  | .sg3m | .pl3m => some .Masc
  | .sg3f | .pl3f => some .Fem
  | _ => none

/-- The person, number, and gender of a row. -/
def Row.features (r : Row) : Agreement.Features :=
  .of (person := r.person) (number := r.number) (gender := r.gender)

/-- The cases of the atonic pronouns. -/
inductive Case where
  /-- The accusative, the direct object. -/
  | acc
  /-- The dative, the indirect object. -/
  | dat
  deriving DecidableEq, Fintype, Repr

/-- The comparative value of a case. -/
def Case.label : Case → _root_.Case
  | acc => .acc
  | dat => .dat

/-- The atonic pronouns of each cell ([maiden-robustelli-2007] Tables 6.A and 6.B, pp. 95–96).
The third person plural dative is formal *loro* or everyday *gli* (§6.7, p. 102). -/
def atonic : Row × Case → Finset String
  | (.sg1, _) => {"mi"}
  | (.sg2, _) => {"ti"}
  | (.sg3m, .acc) => {"lo"}
  | (.sg3f, .acc) => {"la"}
  | (.sg3m, .dat) => {"gli"}
  | (.sg3f, .dat) => {"le"}
  | (.pl1, _) => {"ci"}
  | (.pl2, _) => {"vi"}
  | (.pl3m, .acc) => {"li"}
  | (.pl3f, .acc) => {"le"}
  | (.pl3m, .dat) | (.pl3f, .dat) => {"loro", "gli"}

/-- The clitic `f`, filling every cell the table gives it. -/
def clitic (f : String) : PersonalPronoun :=
  { toPronoun := { Pronoun.ofTable (fun c ↦ c.1.features.set .case c.2.label) atonic f with
      strength := some .clitic } }

/-- *mi*, first person singular. -/
def mi : PersonalPronoun := clitic "mi"

/-- *ti*, second person singular. -/
def ti : PersonalPronoun := clitic "ti"

/-- *ci*, first person plural. -/
def ci : PersonalPronoun := clitic "ci"

/-- *vi*, second person plural. -/
def vi : PersonalPronoun := clitic "vi"

/-- *lo*, third person singular masculine accusative. -/
def lo : PersonalPronoun := clitic "lo"

/-- *la*, third person singular feminine accusative. -/
def la : PersonalPronoun := clitic "la"

/-- *li*, third person plural masculine accusative. -/
def li : PersonalPronoun := clitic "li"

/-- *gli*, third person singular masculine dative and third person plural dative. -/
def gli : PersonalPronoun := clitic "gli"

/-- *le*, third person singular feminine dative and third person plural feminine accusative. -/
def le : PersonalPronoun := clitic "le"

/-- *loro*, third person plural dative, a weak pronoun that follows the verb. -/
def loro_dat : PersonalPronoun := { clitic "loro" with strength := some .weak }

/-- The accusative series. -/
def accusative : Finset PersonalPronoun := {mi, ti, lo, la, ci, vi, li, le}

/-- The dative series. -/
def dative : Finset PersonalPronoun := {mi, ti, gli, le, ci, vi, loro_dat}

theorem forms_accusative_dative :
    accusative.image (·.form) = Finset.univ.biUnion (fun r ↦ atonic (r, .acc)) ∧
      dative.image (·.form) = Finset.univ.biUnion (fun r ↦ atonic (r, .dat)) := by
  decide

/-! ### The reflexive series -/

/-- The reflexive forms of each row: the first and second person forms "also function as reflexive
pronouns", and the third person has *si* (Tables 6.A and 6.B, p. 96). -/
def reflexiveForms : Row → Finset String
  | .sg1 => {"mi"}
  | .sg2 => {"ti"}
  | .pl1 => {"ci"}
  | .pl2 => {"vi"}
  | _ => {"si"}

/-- The reflexive clitic `f`, with the rows it fills. -/
def reflexiveOf (f : String) : ReflexivePronoun :=
  ⟨{ Pronoun.ofTable Row.features reflexiveForms f with strength := some .clitic }⟩

/-- *mi*, first person singular reflexive. -/
def mi_refl : ReflexivePronoun := reflexiveOf "mi"

/-- *ti*, second person singular reflexive. -/
def ti_refl : ReflexivePronoun := reflexiveOf "ti"

/-- *si*, third person reflexive of either number. -/
def si : ReflexivePronoun := reflexiveOf "si"

/-- *ci*, first person plural reflexive. -/
def ci_refl : ReflexivePronoun := reflexiveOf "ci"

/-- *vi*, second person plural reflexive. -/
def vi_refl : ReflexivePronoun := reflexiveOf "vi"

/-- The reflexive series. -/
def reflexive : Finset ReflexivePronoun := (Finset.univ.biUnion reflexiveForms).image reflexiveOf

/-- The reflexive *si* agrees in φ-features with the tonic pronouns that agree as a third person,
polite *Lei* and *Loro* among them ([adamson-zompi-2025]). -/
theorem phiCompat_si_iff {p : PersonalPronoun} (hp : p ∈ personal) :
    si.cell.PhiCompat p.agreement ↔ p.agreement.person = some .third := by
  revert p; decide +kernel

/-! ### Syncretism and strength -/

/-- The accusative and the dative of a row are the same if and only if the row is not in the third
person ([maiden-robustelli-2007] Tables 6.A and 6.B). -/
theorem atonic_acc_eq_atonic_dat_iff (r : Row) :
    atonic (r, .acc) = atonic (r, .dat) ↔ r.person ≠ .third := by
  cases r <;> decide

/-- The atonic forms of a row are its reflexive forms if and only if the row is not in the third
person ([maiden-robustelli-2007] p. 96). -/
theorem atonic_eq_reflexiveForms_iff (r : Row) (k : Case) :
    atonic (r, k) = reflexiveForms r ↔ r.person ≠ .third := by
  cases r <;> cases k <;> decide

/-- Dative *loro* is the only atonic object form that is weak rather than a clitic. -/
theorem strength_eq_weak_iff {p : PersonalPronoun} (hp : p ∈ accusative ∪ dative) :
    p.strength = some .weak ↔ p = loro_dat := by
  revert p; decide +kernel

end Pronouns

end Italian
