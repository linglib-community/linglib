module

public import Linglib.Syntax.Agreement.Target
public import Linglib.Languages.Dutch.Adjectives

/-!
# Dutch agreement targets

This file defines the Dutch adjective as an agreement target, by whether it takes the ending
*-e* in each cell, and derives what it inflects for.

A cell gives a person, a number, a gender and a definiteness, Dutch adjectives distinguishing no
case. The attributive adjective takes the ending unless its noun phrase is indefinite and its
head noun neuter and not plural, so it inflects for definiteness, gender and number. The
predicative adjective has no ending and inflects for nothing.

## References

* [broekhuis-corver-2026d]
-/

@[expose] public section

namespace Dutch.Agreement

open _root_.Agreement Function
open Number (SgPl)

/-! ### Cells -/

/-- The values Dutch distinguishes in each dimension are the three persons, the singular and the
plural, the common gender and the neuter, and the definiteness of the noun phrase, and it
distinguishes no case. -/
abbrev Value := Values SgPl Gender.Value Unit Definiteness

/-! ### The adjective -/

/-- The attributive ending, the schwa written *-e*, or none. -/
inductive Ending where
  | schwa
  | zero
  deriving DecidableEq, Repr, Fintype

/-- The ending of an attributive adjective that declines. -/
def ending (d : Definiteness) (g : Gender.Value) (n : Number) : Ending :=
  if Adjectives.TakesEnding d g n then .schwa else .zero

theorem ending_eq_schwa_iff {d : Definiteness} {g : Gender.Value} {n : Number} :
    ending d g n = .schwa ↔ Adjectives.TakesEnding d g n := by
  simp [ending]

/-- The attributive adjective inflects for definiteness, gender and number. -/
def attributiveAdjective : Target Value Ending where
  positions := {.attributive}
  form x := ending (x .definiteness) (x .gender) (x .number)
  inflection := {.definiteness, .gender, .number}
  mem_inflection := by decide +kernel

/-- The predicative adjective has no ending and inflects for nothing. -/
def predicativeAdjective : Target Value Ending where
  positions := {.predicate}
  form _ := .zero
  inflection := ∅
  mem_inflection := by decide +kernel

end Dutch.Agreement
