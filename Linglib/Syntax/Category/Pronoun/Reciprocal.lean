/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Category.Pronoun.Basic
public import Linglib.Syntax.Reciprocal

/-!
# Reciprocal pronouns

A reciprocal pronoun is a pronoun that expresses reciprocity in an argument position, as English
*each other*, Hungarian *egymás*, and Japanese *otagai* do. It realizes one of the nominal
strategies of the typology of reciprocal constructions: a noun phrase of two parts, a free
reciprocal pronoun or a bound one. A reciprocal marked on the predicate, by an affix, an auxiliary,
or a clitic, is not a pronoun and is a marker only.

## Main definitions

* `ReciprocalPronoun`: a pronoun with the nominal strategy it realizes.
* `ReciprocalPronoun.toMarker`: the reciprocal marker of the pronoun, its exponent with its
  strategy.

## References

* [R. Nordlinger, *The Typology of Reciprocal Constructions* (2023)][nordlinger-2023]
* [N. Evans, *Reciprocal Constructions: Towards a Structural Typology* (2008)][evans-2008]
-/

@[expose] public section

/-- A reciprocal pronoun is a `Pronoun` that expresses reciprocity in an argument position, with
the nominal strategy it realizes. -/
@[ext]
structure ReciprocalPronoun extends Pronoun where
  /-- The strategy: a free reciprocal pronoun (*egymás*, *otagai*), a bound one, or a noun phrase
  of two parts (*each other*). -/
  strategy : Reciprocal.Strategy := .recipPronoun
  /-- The strategy marks an argument position. -/
  isNominal_strategy : strategy.IsNominal := by decide

namespace ReciprocalPronoun

instance : DecidableEq ReciprocalPronoun :=
  fun _ _ ↦ decidable_of_iff _ ReciprocalPronoun.ext_iff.symm

/-- The reciprocal marker of a pronoun is its exponent with its strategy. -/
@[simps]
def toMarker (p : ReciprocalPronoun) : Reciprocal.Marker :=
  { morphs := p.morphs, script := p.script, strategy := p.strategy }

end ReciprocalPronoun
