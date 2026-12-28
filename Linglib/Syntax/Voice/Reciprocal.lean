/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Reciprocal
public import Linglib.Syntax.Voice.Basic

/-!
# The voice of a reciprocal strategy

A reciprocal strategy that marks the predicate, or a fused multipredicate structure, realizes the
reciprocal voice, which cumulates two participants in the subject and derives an intransitive
construction. A strategy that marks an argument position leaves the verb's frame intact and
realizes no voice. The strategy so fixes a default for the valency of the construction.

## Main definitions

* `Reciprocal.Strategy.voice`: the voice a strategy realizes, if it realizes one.
* `Reciprocal.Strategy.defaultValency`: the valency of the frame that voice derives.

## Main results

* `Reciprocal.Strategy.defaultValency_eq_bivalent_iff`: the strategies that are bivalent by
  default are those that mark an argument position.

## References

* [creissels-2024]
* [maslova-2008]
* [hurst-2012]
-/

@[expose] public section

namespace Reciprocal

open Voice in
/-- Every strategy marking the predicate or a multipredicate structure realizes the cumulating
`Voice.reciprocal`; argument strategies leave the frame intact and realize no voice. -/
def Strategy.voice (s : Strategy) : Option Voice :=
  if s.IsNominal then none else some reciprocal

/-- Default valency, derived from the transitivity of the realized voice's derived frame; a
tendency that languages may override ([maslova-2008], [hurst-2012]). -/
def Strategy.defaultValency (s : Strategy) : Valency :=
  match s.voice with
  | some a => if a.derived.IsTransitive then .bivalent else .monovalent
  | none => .bivalent

theorem Strategy.defaultValency_eq_bivalent_iff (s : Strategy) :
    s.defaultValency = .bivalent ↔ s.IsNominal := by
  cases s <;> decide

theorem Strategy.defaultValency_eq_monovalent_iff (s : Strategy) :
    s.defaultValency = .monovalent ↔ ¬ s.IsNominal := by
  cases s <;> decide

end Reciprocal
