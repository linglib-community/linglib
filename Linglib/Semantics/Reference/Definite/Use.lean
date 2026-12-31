module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# The uses of a definite description

A definite description has several *uses*. In the *anaphoric* use its referent was mentioned
before, as in *I bought a book and the book is long*. In the *immediate situation* use the referent
is in the situation of the utterance, as in *pass me the salt*, and in the *larger situation* use it
is known to a community, as in *the prime minister*. In the *bridging* use it is related to a
referent mentioned before, as in *I opened the fridge and the crisper was empty*.

## Main definitions

* `Definite.Use`: the uses of a definite description.
* `Definite.Bridging`: the relations of a bridging use.

## Implementation notes

The uses are Hawkins's, and the division of bridging by its relation is Schwarz's.

## References

* [hawkins-1978]
* [schwarz-2009]
* [schwarz-2013]
-/

@[expose] public section

namespace Definite

/-- A bridging relation is part–whole, as from a fridge to its crisper, or relational, as from a
play to its author ([schwarz-2013]). -/
inductive Bridging where
  | partWhole
  | relational
  deriving DecidableEq, Repr, Fintype

/-- A use of a definite description is one of [hawkins-1978]'s, with bridging split by its relation.
A covarying use is not a further use, since uses of every kind covary under quantification
([schwarz-2009]). -/
inductive Use where
  | anaphoric
  | immediateSituation
  | largerSituation
  | bridging (b : Bridging)
  deriving DecidableEq, Repr, Fintype

end Definite
