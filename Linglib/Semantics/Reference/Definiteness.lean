module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Definiteness

The *definiteness* of a nominal places it on a scale on which a definite is above a specific
indefinite, which is above a non-specific one. *She is looking for a dog* has a specific reading, on
which there is a particular dog, and a non-specific one.

## Main definitions

* `Definiteness`: the definiteness scale.

## Implementation notes

The scale is the one that Comrie, Aissen, and Haspelmath share, and its definites are the cut
`Set.Ici .definite`. Farkas and Brasoveanu take specificity to be stability of reference across
alternatives.

## References

* [aissen-2003]
* [comrie-1989]
* [farkas-brasoveanu-2020]
* [haspelmath-2021]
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
