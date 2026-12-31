/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.UpperLower.Basic
public import Linglib.Semantics.Reference.Definite.Use
public import Linglib.Semantics.Reference.Definite.Description

/-!
# The strengths of a definite

A definite article has one of two *strengths*. The weak article presupposes uniqueness and the
strong article familiarity. German contracts the weak article with a preposition, as in *vom*, and
not the strong one, as in *von dem*.

Each use of a definite calls for one of the two strengths. The situational uses and part-whole
bridging call for the weak article, and the anaphoric use and relational bridging for the strong
one.

## Main definitions

* `Definite.Strength`: the strength of a definite article.
* `Definite.Use.strength`: the strength that a use calls for.
* `Definite.ofStrength`: the definite that an article of a given strength denotes.

## Implementation notes

Uniqueness is ordered below familiarity, since the strong article narrows the weak one.

## References

* [schwarz-2009]
* [schwarz-2013]
* [moroney-2021]
* [patel-grosz-grosz-2017]
-/

@[expose] public section

/-! ### The strengths -/

namespace Definite

/-- A definite article's strength is uniqueness, which the weak article presupposes, or
familiarity, which the strong article presupposes ([schwarz-2009]). -/
inductive Strength where
  | uniqueness
  | familiarity
  deriving DecidableEq, Repr, Fintype

/-- The strong article is the weak article over a narrowed restrictor (`Definite.anaphoric`), so
the strengths form the chain uniqueness < familiarity. -/
instance : LinearOrder Strength := LinearOrder.lift' Strength.ctorIdx (by decide)

theorem Strength.isUpperSet_iff {s : Set Strength} :
    IsUpperSet s ↔ (.uniqueness ∈ s → .familiarity ∈ s) :=
  ⟨fun h hu ↦ h (by decide) hu, fun h a b hab ha ↦ by
    cases a <;> cases b
    exacts [ha, h ha, absurd hab (by decide), ha]⟩

/-- Part–whole bridging calls for the weak article and relational bridging for the strong one
([schwarz-2009]). -/
def Bridging.strength : Bridging → Strength
  | .partWhole  => .uniqueness
  | .relational => .familiarity

/-- The anaphoric use calls for the strong article, the situational uses for the weak one, and a
bridging use for the strength of its relation ([schwarz-2009], [schwarz-2013]). -/
def Use.strength : Use → Strength
  | .anaphoric => .familiarity
  | .immediateSituation | .largerSituation => .uniqueness
  | .bridging b => b.strength

end Definite

/-! ### The definite of a strength -/

namespace Definite

variable {ι E W : Type*} {R : (ι → E) → W → Set E}

/-- An article strength realizes the maximal definite over a restrictor for uniqueness, which on
a restrictor of atoms is the uniqueness definite, and the anaphoric definite for familiarity,
`idx` being the anaphoric index. -/
noncomputable def ofStrength [PartialOrder E] (p : Strength) (R : (ι → E) → W → Set E)
    (idx : ι) : Definite (ι → E) W E :=
  match p with
  | .uniqueness => maximal R
  | .familiarity => anaphoric R idx

@[simp] theorem ofStrength_uniqueness [PartialOrder E] (idx : ι) :
    ofStrength .uniqueness R idx = maximal R := rfl

@[simp] theorem ofStrength_familiarity [PartialOrder E] (idx : ι) :
    ofStrength .familiarity R idx = anaphoric R idx := rfl

end Definite
