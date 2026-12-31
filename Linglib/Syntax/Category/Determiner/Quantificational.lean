/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Quantifier.Symbol
public import Linglib.Syntax.Number.Basic
public import Mathlib.Data.Finset.Image

/-!
# Quantificational determiners

A *quantificational determiner*, such as *every* or *most*, relates the set its noun denotes to the
set the rest of the sentence denotes. Its record holds the determiner symbols that name its
readings, the grammatical number it selects, and whether it takes mass nouns.

## Main definitions

* `Determiner`: the base record, a surface form, which the record of each kind of determiner
  extends.
* `QuantificationalDeterminer`: the record of a quantificational determiner.

## Implementation notes

The record names readings by determiner symbols and carries no denotation. The symbols denote
generalized quantifiers.

## References

* [barwise-cooper-1981]
-/

@[expose] public section

/-- A determiner has a surface form, a representative morpheme, or a construction label. The
specializations extend it. -/
structure Determiner where
  /-- The surface form. -/
  form : String
  deriving DecidableEq, Repr

/-- A quantificational determiner records its readings, the determiner symbols whose
denotations it may have, and what its denotation leaves open, the grammatical number it selects
and whether it selects mass nouns, since synonymous determiners such as *every* and *all* differ
there. Everything a reading fixes, its force, monotonicity, strength, and conservativity, is a
theorem about the reading. -/
structure QuantificationalDeterminer extends Determiner where
  /-- The readings available for the determiner, empty when its standard is left to context. -/
  readings : Finset Quantifier.Det.Symbol := ∅
  /-- The grammatical number the determiner selects, or none when it is number-neutral. -/
  numberRestriction : Option Number := none
  /-- The determiner selects mass nouns. -/
  selectsMass : Bool := false
  deriving DecidableEq

