module

public import Linglib.Syntax.Agreement.Target

/-!
# Persian agreement targets

This file defines the Persian adjective as an agreement target. Neither an attributive nor a
predicative adjective shows any form of agreement, so the adjective has one form in every cell
and inflects for nothing.

## References

* [mahootian-1997]
-/

@[expose] public section

namespace Farsi.Agreement

open _root_.Agreement

/-- The values Persian distinguishes in each dimension are the three persons and the singular
and the plural, and it distinguishes no gender, no case and no definiteness. -/
abbrev Value := Values Number.SgPl

/-- The adjective, used attributively and predicatively, has no ending and inflects for
nothing. -/
def adjective : Target Value String where
  positions := {.attributive, .predicate}
  form _ := ""
  inflection := ∅

end Farsi.Agreement
