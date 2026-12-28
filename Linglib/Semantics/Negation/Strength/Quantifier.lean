/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Basic
public import Linglib.Semantics.Quantifier.Defs

/-!
# Strengths of negation of determiners

A determiner is right anti-additive if it distributes over unions in its scope, turning them into
intersections, and left anti-additive if it does so in its restrictor. These are the anti-additive
strength of negation in each argument.

## Main results

* `Quantifier.Det.rightAntiAdditive_iff_hasStrength`
* `Quantifier.Det.leftAntiAdditive_iff_hasStrength`

## References

* [peters-westerstahl-2006]
* [zwarts-1998]
-/

@[expose] public section

namespace Quantifier.Det

open Negation

variable {α : Type*} {d : Det α}

/-- A determiner is right anti-additive iff its scope is an anti-additive context at every
restrictor. -/
theorem rightAntiAdditive_iff_hasStrength :
    d.RightAntiAdditive ↔ ∀ A, HasStrength (d A) .antiAdditive :=
  ⟨fun h A B B' ↦ propext (h A B B'), fun h A B B' ↦ Iff.of_eq (h A B B')⟩

/-- A determiner is left anti-additive iff its restrictor is an anti-additive context at every
scope. -/
theorem leftAntiAdditive_iff_hasStrength :
    d.LeftAntiAdditive ↔ ∀ B, HasStrength (d · B) .antiAdditive :=
  ⟨fun h B A A' ↦ propext (h A A' B), fun h A A' B ↦ Iff.of_eq (h B A A')⟩

end Quantifier.Det
