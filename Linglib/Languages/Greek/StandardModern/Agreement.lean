module

public import Linglib.Syntax.Agreement.Target
public import Linglib.Languages.Greek.StandardModern.Case
public import Linglib.Languages.Greek.StandardModern.Gender

/-!
# Modern Greek agreement targets

This file defines the Modern Greek adjective as an agreement target, by its ending in each cell,
and derives what it inflects for.

A cell gives a person, a number, a gender and a case, Greek adjectives distinguishing no
definiteness. The commonest type of adjective, that of *ómorfos* 'beautiful', has in the masculine
the endings of the masculine nouns in *-os*, in the feminine those of the feminine nouns in *-i*
and in the neuter those of the neuter nouns in *-o*. An adjective modifies a noun attributively
or predicatively, and in either use it agrees in gender, number and case, so the one target
occurs at both positions.

## Implementation notes

The endings are written in the transliteration of `Greek.StandardModern.Declension`, in which
the feminine singular *-η* and the masculine plural *-οι* are both *-i*.

## References

* [holton-mackridge-philippaki-warburton-spyropoulos-2012]
-/

@[expose] public section

namespace Greek.StandardModern.Agreement

open _root_.Agreement Function
open Number (SgPl)

/-! ### Cells -/

/-- The values Modern Greek distinguishes in each dimension are the three persons, the singular
and the plural, the three genders and the four cases, and it distinguishes no definiteness. -/
abbrev Value := Values SgPl Gender.Value Case

/-! ### The adjective -/

/-- The ending of an adjective in *-os*, *-i*, *-o* such as *ómorfos* 'beautiful', by gender,
number and case. -/
def adjectiveEnding : Gender.Value → SgPl → Case → String
  | .masculine, .singular, .nom => "-os"
  | .masculine, .singular, .acc => "-o"
  | .masculine, .singular, .gen => "-u"
  | .masculine, .singular, .voc => "-e"
  | .feminine, .singular, .gen => "-is"
  | .feminine, .singular, _ => "-i"
  | .neuter, .singular, .gen => "-u"
  | .neuter, .singular, _ => "-o"
  | _, .plural, .gen => "-on"
  | .masculine, .plural, .acc => "-us"
  | .masculine, .plural, _ => "-i"
  | .feminine, .plural, _ => "-es"
  | .neuter, .plural, _ => "-a"

/-- The adjective, used attributively and predicatively, inflects for gender, number and
case. -/
def adjective : Target Value String where
  positions := {.attributive, .predicate}
  form x := adjectiveEnding (x .gender) (x .number) (x .case)
  inflection := {.gender, .number, .case}

end Greek.StandardModern.Agreement
