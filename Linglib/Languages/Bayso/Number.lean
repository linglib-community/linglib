module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Syntax.Category.Noun.Basic
public import Linglib.Syntax.Feature.Number.Basic

/-!
# Bayso noun number

Bayso nouns have a general form outside the number system, non-committal as to how many,
and within the system a singular, a paucal for two to about six, and a plural, each with its
own suffix; nouns fall into two genders. An agreeing verb has three forms only, labelled
from the pronouns, which distinguish a masculine and a feminine singular and one plural:
general and singular nouns take their gender's form, paucal nouns the plural form, and
plural nouns the masculine one, as Hayward, Corbett and Hayward, and Corbett describe.

## References

* [R. J. Hayward, *Bayso revisited: some preliminary linguistic observations, II*
  (1979)][hayward-1979]
* [G. G. Corbett, R. J. Hayward, *Gender and number in Bayso* (1987)][corbett-hayward-1987]
* [G. G. Corbett, *Number* (2000)][corbett-2000]
-/

@[expose] public section

namespace Bayso

/-- The two genders. -/
inductive Gender where
  | masc
  | fem
  deriving DecidableEq, Repr, Fintype

/-- The numbers a Bayso noun has a form for. Pronouns distinguish the singular and the plural
alone, `Number.SgPl`. -/
inductive Number where
  /-- The general, outside the number system and non-committal as to how many. -/
  | general
  /-- The singular. -/
  | singular
  /-- The paucal, for two to about six. -/
  | paucal
  /-- The plural. -/
  | plural
  deriving DecidableEq, Repr, Fintype

/-- The comparative value of a number. -/
def Number.label : Number → _root_.Number
  | general => .general
  | singular => .singular
  | paucal => .paucal
  | plural => .plural

/-- The three forms of an agreeing verb, labelled from the pronouns that take them:
*hudure* 'slept' masculine, *hudurte* feminine, *hudureene* plural. -/
inductive Concord where
  | masc
  | fem
  | plural
  deriving DecidableEq, Repr, Fintype

/-- A pronoun takes its gender's concord in the singular and the plural concord in the plural. -/
def Gender.pronounConcord : Gender → _root_.Number.SgPl → Concord
  | .masc, .singular => .masc
  | .fem, .singular => .fem
  | _, .plural => .plural

/-- A noun takes its gender's concord in the general and the singular, the plural concord in the
paucal, and the masculine concord in the plural. -/
def Gender.concord : Gender → Number → Concord
  | .masc, .general | .masc, .singular => .masc
  | .fem, .general | .fem, .singular => .fem
  | _, .paucal => .plural
  | _, .plural => .masc

@[simp] theorem Gender.concord_general (g : Gender) : g.concord .general = g.concord .singular := by
  cases g <;> rfl

@[simp] theorem Gender.concord_paucal (g : Gender) : g.concord .paucal = .plural := by
  cases g <;> rfl

@[simp] theorem Gender.concord_plural (g : Gender) : g.concord .plural = .masc := by
  cases g <;> rfl

/-- A noun with its four number forms; the citation form is the general one. -/
structure Noun extends GenderedNoun Gender where
  /-- The singular form. -/
  singular : String
  /-- The paucal form. -/
  paucal : String
  /-- The plural form. -/
  plural : String
  deriving DecidableEq, Repr

/-- *lúban* 'lion'. -/
def luban : Noun :=
  { form := "lúban", gloss := "lion", gender := .masc, singular := "lubántiti",
    paucal := "lubanjaa", plural := "lubanjool" }

/-- *kimbír* 'bird'. -/
def kimbir : Noun :=
  { form := "kimbír", gloss := "bird", gender := .fem, singular := "kimbírtiti",
    paucal := "kimbirjaa", plural := "kimbirjool" }

/-- The nouns the sources cite. -/
def allNouns : List Noun := [luban, kimbir]

/-- The form of a noun in each number. -/
def Noun.formAt (n : Noun) : Number → String
  | .general => n.form
  | .singular => n.singular
  | .paucal => n.paucal
  | .plural => n.plural

end Bayso
