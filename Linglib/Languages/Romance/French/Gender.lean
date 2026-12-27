module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Semantics.Reference.Gender

/-!
# French gender

French has two genders, the masculine and the feminine, shown by the agreement of articles and
adjectives with the noun: *un grand garçon* 'a big boy' and *un grand jardin* 'a big garden'
beside *une grande femme* 'a big woman' and *une grande fleur* 'a big flower'.

## References

* [corbett-1991]
-/

@[expose] public section

namespace French.Gender

/-- The two genders. -/
inductive Value where
  | masculine
  | feminine
  deriving DecidableEq, Repr, Fintype

/-- Male humans are masculine and female humans feminine. -/
def Value.ofReferentGender : ReferentGender → Value
  | .male => .masculine
  | .female => .feminine

/-- Nouns denoting people of both sexes are masculine, as *les Américains* 'the Americans' is. -/
def Value.mixed : Value := .masculine

end French.Gender
