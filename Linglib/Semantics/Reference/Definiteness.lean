module

public import Mathlib.Order.Atoms
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Definiteness

The *definiteness* of a nominal places it on a scale on which a definite is above a specific
indefinite, which is above a non-specific one. *She is looking for a dog* has a specific reading, on
which there is a particular dog, and a non-specific one.

A definite article has one of two *strengths*. The weak article presupposes uniqueness and the
strong article familiarity. German contracts the weak article with a preposition, as in *vom*, and
not the strong one, as in *von dem*. A use of a definite calls for one of the two strengths.

## Main definitions

* `Definiteness`: the definiteness scale.
* `Definite.Strength`: the strength of a definite article.
* `Definite.Use`, `Definite.Bridging`: the uses of a definite description and the bridging
  relations.

## Implementation notes

The scale is the one that Comrie, Aissen, and Haspelmath share, and its definites are the cut
`Set.Ici .definite`. Farkas and Brasoveanu take specificity to be stability of reference across
alternatives. The strengths are Schwarz's, and uniqueness is ordered below familiarity since the
strong article narrows the weak one. The uses follow Hawkins and Schwarz.

## References

* [aissen-2003]
* [comrie-1989]
* [farkas-brasoveanu-2020]
* [haspelmath-2021]
* [schwarz-2009]
* [schwarz-2013]
* [hawkins-1978]
* [jenks-2018]
* [moroney-2021]
* [patel-grosz-grosz-2017]
-/

@[expose] public section

/-- The definiteness of a nominal ranks a definite above a specific indefinite above a
non-specific indefinite, the definiteness scale of [haspelmath-2021] and that of [aissen-2003]
without its pronoun and proper-name rungs; definite against indefinite is its cut at the
definites. A specific indefinite has stable reference across the alternatives a language's marking
tracks, scopal, epistemic, or partitive; [farkas-brasoveanu-2020] leave open where each kind sits
on the scale, so a consumer states which it means. -/
inductive Definiteness where
  | nonSpecific
  | specific
  | definite
  deriving DecidableEq, Repr, Fintype

namespace Definiteness

/-- The rank on the scale, 0 for a non-specific indefinite up to 2 for a definite. -/
def rank : Definiteness → ℕ
  | .nonSpecific => 0
  | .specific => 1
  | .definite => 2

instance : LinearOrder Definiteness := LinearOrder.lift' rank (by decide)

end Definiteness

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

/-- A bridging relation is part–whole, as from a fridge to its crisper, or relational, as from a
play to its author ([schwarz-2013]). -/
inductive Bridging where
  | partWhole
  | relational
  deriving DecidableEq, Repr, Fintype

/-- Part–whole bridging calls for the weak article and relational bridging for the strong one
([schwarz-2009]). -/
def Bridging.strength : Bridging → Strength
  | .partWhole  => .uniqueness
  | .relational => .familiarity

/-- A use of a definite description is one of [hawkins-1978]'s, with bridging split by its relation.
A covarying use is not a further use, since uses of every kind covary under quantification
([schwarz-2009]). -/
inductive Use where
  | anaphoric
  | immediateSituation
  | largerSituation
  | bridging (b : Bridging)
  deriving DecidableEq, Repr, Fintype

/-- The anaphoric use calls for the strong article, the situational uses for the weak one, and a
bridging use for the strength of its relation ([schwarz-2009], [schwarz-2013]). -/
def Use.strength : Use → Strength
  | .anaphoric => .familiarity
  | .immediateSituation | .largerSituation => .uniqueness
  | .bridging b => b.strength

end Definite
