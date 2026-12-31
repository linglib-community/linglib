module

public import Mathlib.Order.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Animacy

The *animacy* of a referent places it on a scale on which humans are above the other animates, which
are above the inanimates. Many languages mark a noun differently by its place on the scale. In
Sinhalese only a direct object that refers to an animate can take a case marker, and in Kannada the
plural is obligatory for humans and optional for the rest.

## Main definitions

* `Animacy`: the animacy scale.

## Implementation notes

The scale is the one that Comrie, Aissen, and Corbett share, and the animates of a two-way
distinction are its cut `Set.Ici .animate`. The hierarchies that typologists call by the same name
also rank pronouns above nouns and one person above another. Comrie concludes that such a hierarchy
reflects several parameters, of which animacy in the literal sense is one. That parameter alone is
defined here, and a wider hierarchy is built from it together with a scale of person or of
definiteness.

## References

* [aissen-2003]
* [comrie-1989]
* [corbett-2000]
-/

@[expose] public section

/-- The animacy of a referent ranks the human above the non-human animate above the inanimate. -/
inductive Animacy where
  | inanimate
  /-- A non-human animate, Comrie's *animal*. -/
  | animate
  | human
  deriving DecidableEq, Repr, Fintype

instance : LinearOrder Animacy := LinearOrder.lift' Animacy.ctorIdx (by decide)
