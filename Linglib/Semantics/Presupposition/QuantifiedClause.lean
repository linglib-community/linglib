module

public import Linglib.Semantics.Presupposition.Formula
public import Linglib.Semantics.Presupposition.QuantifiedLocalContext

/-!
# Quantified clauses

A quantified clause `(Q R. S)` is a quantifier on the tree of numbers with a restrictor and a
nuclear scope, formulas of the propositional fragment whose atoms denote sets of world–individual
pairs. Its truth set is that of the nuclear scope's quantified sentence, with the restrictor and
the scope read off the formulas' denotations.

## Main definitions

* `QuantifiedClause`: a quantifier with a restrictor and a nuclear scope.
* `QuantifiedClause.truth I c`: the truth set of a clause.

## Implementation notes

A clause is the root of its sentence, so a sentence holds one quantifier, whose arguments are
propositional.

## References

* [schlenker-2009]
* [van-benthem-1984]
-/

@[expose] public section

namespace Presupposition

open Quantifier

variable {Atom W E : Type*}

/-- A quantified clause `(Q R. S)`: a quantifier with a restrictor and a nuclear scope, formulas
whose atoms denote sets of world–individual pairs. -/
structure QuantifiedClause (Atom : Type*) where
  /-- The quantifier. -/
  quantifier : NumberTree
  /-- The restrictor. -/
  restrictor : Formula Atom
  /-- The nuclear scope. -/
  scope : Formula Atom

/-- The truth set of a clause. -/
def QuantifiedClause.truth (I : Atom → Set (W × E)) (c : QuantifiedClause Atom) : Set W :=
  scopeTruth c.quantifier (fun w ↦ Prod.mk w ⁻¹' c.restrictor.truth I) (c.scope.truth I)

end Presupposition
