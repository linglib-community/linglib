module

public import Linglib.Syntax.Category.Pronoun.Personal
public import Linglib.Syntax.Category.Pronoun.Reference

/-!
# Dutch pronouns

This file defines the strong subject pronouns of Dutch. The third person singular distinguishes
three genders and the plural none; *wij* makes no clusivity distinction. The second person
distinguishes the familiar *jij* and *jullie* from the polite *u*, a single form for one
addressee or several that takes singular agreement. The impersonal *men* 'one' is a subject form
with third person singular agreement.

## Main definitions

* `Dutch.Pronouns.personal`: the strong subject pronouns.
* `Dutch.Pronouns.men`: the impersonal pronoun.
* `Dutch.Pronouns.addresseeSg`, `Dutch.Pronouns.addresseePl`: the pronouns of address at each
  grade.

## Main results

* `Dutch.Pronouns.addressee_number`, `Dutch.Pronouns.u_referential`: the polite grade does not
  distinguish one addressee from several, and *u* denotes what the two familiar forms denote
  together.

## References

* [ackema-neeleman-2018]
-/

@[expose] public section

namespace Dutch

/-- The honorific grades of Dutch pronouns, lowest first. -/
inductive Grade where
  /-- The familiar grade, *jij* and *jullie*. -/
  | familiar
  /-- The polite grade, *u*. -/
  | polite
  deriving DecidableEq, Fintype, Repr

instance : LinearOrder Grade := LinearOrder.lift' Grade.ctorIdx (by decide)

namespace Pronouns

/-- The first person singular *ik*. -/
def ik : PersonalPronoun :=
  { morphs := [.free "ik"],
    cells := {.of (person := some .first) (number := some .singular) (case := some .nom)},
    strength := some .strong }

/-- The familiar second person singular *jij*. -/
def jij : PersonalPronoun :=
  { morphs := [.free "jij"],
    cells := {.of (person := some .second) (number := some .singular) (case := some .nom)},
    strength := some .strong }

/-- The polite second person *u*, for one or several addressees, with singular agreement. -/
def u : PersonalPronoun :=
  { morphs := [.free "u"], cells := {.personNumber .second .singular,
    .personNumber .second .plural},
    strength := some .strong, agreement := .personNumber .second .singular }

/-- The third person singular masculine *hij*. -/
def hij : PersonalPronoun :=
  { morphs := [.free "hij"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Masc)
        (case := some .nom)}, strength := some .strong }

/-- The third person singular feminine *zij*. -/
def zij_sg : PersonalPronoun :=
  { morphs := [.free "zij"],
    cells := {
      .of (person := some .third) (number := some .singular) (gender := some .Fem)
        (case := some .nom)}, strength := some .strong }

/-- The third person singular neuter *het*. -/
def het : PersonalPronoun :=
  { morphs := [.free "het"],
    cells := {.of (person := some .third) (number := some .singular) (gender := some .Neut)},
    strength := some .strong }

/-- The first person plural *wij*. -/
def wij : PersonalPronoun :=
  { morphs := [.free "wij"],
    cells := {.of (person := some .first) (number := some .plural) (case := some .nom)},
    strength := some .strong }

/-- The familiar second person plural *jullie*. -/
def jullie : PersonalPronoun :=
  { morphs := [.free "jullie"], cells := {.personNumber .second .plural}, strength := some .strong }

/-- The third person plural *zij*. -/
def zij_pl : PersonalPronoun :=
  { morphs := [.free "zij"],
    cells := {.of (person := some .third) (number := some .plural) (case := some .nom)},
    strength := some .strong }

/-- The impersonal *men* 'one', a subject form with third person singular agreement. -/
def men : Pronoun :=
  { morphs := [.free "men"],
    cells := {.of (person := some .third) (number := some .singular) (case := some .nom)} }

/-- The pronoun for a single addressee at each grade. -/
def addresseeSg : Grade → PersonalPronoun
  | .familiar => jij
  | .polite => u

/-- The pronoun for several addressees at each grade. -/
def addresseePl : Grade → PersonalPronoun
  | .familiar => jullie
  | .polite => u

/-- The strong subject pronouns. -/
def personal : Finset PersonalPronoun := {ik, jij, u, hij, zij_sg, het, wij, jullie, zij_pl}

/-- The familiar grade distinguishes one addressee from several, and the polite grade does not. -/
theorem addressee_number :
    addresseeSg .familiar ≠ addresseePl .familiar ∧ addresseeSg .polite = addresseePl .polite := by
  decide

/-- The polite form denotes exactly what the two familiar forms denote between them. -/
theorem u_referential : u.referential = jij.referential ∪ jullie.referential := by decide

end Pronouns

end Dutch
