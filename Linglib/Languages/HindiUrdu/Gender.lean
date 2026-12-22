module

public import Mathlib.Tactic.DeriveFintype

/-!
# Hindi-Urdu gender

Hindi-Urdu has two genders, the masculine and the feminine.

## References

* [mohanan-1994]
-/

@[expose] public section

namespace HindiUrdu.Gender

/-- The two genders ([mohanan-1994] p. 62). -/
inductive Value where
  | masculine
  | feminine
  deriving DecidableEq, Repr, Fintype

end HindiUrdu.Gender
