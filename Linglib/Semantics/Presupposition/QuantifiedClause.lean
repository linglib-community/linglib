/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Formula
public import Linglib.Semantics.Presupposition.LocalContext.Quantified

/-!
# Quantified clauses

A quantified clause `(Q R. S)` consists of a quantifier `Q` on the tree of numbers, a restrictor `R`
and a nuclear scope `S`. The restrictor and the scope are formulas of the propositional fragment
whose atoms denote sets of world–individual pairs, so they contain no quantifiers.

## Main definitions

* `QuantifiedClause`: a quantifier with a restrictor and a nuclear scope.
* `QuantifiedClause.truth`: the set of worlds where a quantified clause is true.

## References

* [schlenker-2009]
* [van-benthem-1984]
-/

@[expose] public section

namespace Presupposition

open Quantifier

variable {Atom W E : Type*}

/-- A quantified clause `(Q R. S)` is a quantifier with a restrictor and a nuclear scope. -/
structure QuantifiedClause (Atom : Type*) where
  /-- The quantifier. -/
  quantifier : NumberTree
  /-- The restrictor. -/
  restrictor : Formula Atom
  /-- The nuclear scope. -/
  scope : Formula Atom

/-- The set of worlds where a quantified clause is true under the interpretation `I` of its atoms.
-/
def QuantifiedClause.truth (I : Atom → Set (W × E)) (c : QuantifiedClause Atom) : Set W :=
  scopeTruth c.quantifier (fun w ↦ Prod.mk w ⁻¹' c.restrictor.truth I) (c.scope.truth I)

end Presupposition
