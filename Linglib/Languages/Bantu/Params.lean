module

public import Mathlib.Tactic.DeriveFintype

/-!
# Bantu noun classes

The noun classes of the Bantu languages have a comparative numbering, and a language pairs its
singular and plural classes into genders (Carstens).

## References

* [carstens-1991]
-/

@[expose] public section

namespace Bantu

/-- A noun class, one of classes 1 to 18 of the comparative Bantu numbering. -/
inductive NounClass where
  | cl1 | cl2 | cl3 | cl4 | cl5 | cl6 | cl7 | cl8 | cl9 | cl10 | cl11 | cl12 | cl13 | cl14
  | cl15 | cl16 | cl17 | cl18
  deriving DecidableEq, Repr, Fintype

/-- The class a numeral names. -/
def NounClass.ofNumeral? (s : String) : Option NounClass :=
  [("1", cl1), ("2", cl2), ("3", cl3), ("4", cl4), ("5", cl5), ("6", cl6), ("7", cl7), ("8", cl8),
    ("9", cl9), ("10", cl10), ("11", cl11), ("12", cl12), ("13", cl13), ("14", cl14),
    ("15", cl15), ("16", cl16), ("17", cl17), ("18", cl18)].lookup s

end Bantu
