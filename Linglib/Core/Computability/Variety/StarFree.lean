/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.Variety.StarFree`.
-/
module

public import Linglib.Core.Algebra.Group.Aperiodic
public import Linglib.Core.Computability.StarFree
public import Linglib.Core.Computability.Variety.Basic

/-!
# The variety of star-free languages

The finite aperiodic monoids form a pseudovariety, and its languages are the star-free languages.

## Main definitions

* `Monoid.aperiodicVariety`: the pseudovariety of finite aperiodic monoids.

## Main results

* `Monoid.mem_languages_aperiodicVariety`: the languages of the aperiodic pseudovariety are the
  star-free languages.

## References

* [schutzenberger-1965]
* [pin-mfa]
-/

@[expose] public section

universe u

namespace Monoid

/-- The pseudovariety of finite aperiodic monoids. -/
def aperiodicVariety : Pseudovariety.{u} :=
  .ofPred @IsAperiodic (fun hf h ↦ h.of_injective hf) (fun hf h ↦ h.of_surjective hf)
    (fun hM hN ↦ hM.prod hN) IsAperiodic.of_subsingleton

@[simp] theorem mem_aperiodicVariety {M : Type u} [Monoid M] :
    aperiodicVariety.mem M ↔ Finite M ∧ IsAperiodic M := Iff.rfl

/-- The languages of the pseudovariety of aperiodic monoids are the star-free languages. -/
theorem mem_languages_aperiodicVariety {α : Type u} {L : Language α} :
    L ∈ aperiodicVariety.languages α ↔ L.IsStarFree := Iff.rfl

end Monoid
