module

public import Linglib.Syntax.Agreement.Target
public import Linglib.Languages.German.Adjectives

/-!
# German agreement targets

This file defines the German adjective as an agreement target, by its ending in each cell, and
derives what it inflects for.

A cell gives a person, a number, a gender and a case, German adjectives distinguishing no
definiteness of their own. The attributive adjective takes the strong or the weak endings
according to the determiner before it, and with either set it inflects for gender, number and
case. The predicative adjective has no ending and inflects for nothing.

## Implementation notes

The choice between the strong and the weak endings depends on the determiner of the noun phrase
and not on a value of the controller, so the two sets are two targets and not one target with a
further dimension.

## References

* [durrell-2011]
-/

@[expose] public section

namespace German.Agreement

open _root_.Agreement Function
open Number (SgPl)

/-! ### Cells -/

/-- The values German distinguishes in each dimension are the three persons, the singular and the
plural, the three genders and the four cases, and it distinguishes no definiteness. -/
abbrev Value := Values SgPl Gender.Value Case

/-- The gender and number of a cell, gender being distinguished in the singular alone. -/
def genderNumber (x : Cell Value) : GenderNumber :=
  match x .number with
  | .singular => .sg (x .gender)
  | .plural => .pl

/-! ### The adjective -/

/-- The adjective with the strong endings, used attributively, inflects for gender, number and
case. -/
def strongAdjective : Target Value String where
  positions := {.attributive}
  form x := Adjectives.strong (genderNumber x) (x .case)
  inflection := {.gender, .number, .case}

/-- The adjective with the weak endings, used attributively, inflects for gender, number and
case. -/
def weakAdjective : Target Value String where
  positions := {.attributive}
  form x := Adjectives.weak (genderNumber x) (x .case)
  inflection := {.gender, .number, .case}

/-- The predicative adjective has no ending and inflects for nothing. -/
def predicativeAdjective : Target Value String where
  positions := {.predicate}
  form _ := ""
  inflection := ∅

end German.Agreement
