/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Algebra.FreeCommMagma

/-!
# Syntactic objects

A syntactic object is a lexical item or the Merge `{x, y}` of two syntactic objects, where
`{x, y} = {y, x}`. Marcolli, Chomsky, and Berwick define the syntactic objects as the free
nonassociative commutative magma on the lexical items and syntactic features, with Merge as its
product. Here `SyntacticObject α` is that magma on any leaves `α`, and Merge is `*`, also written
in braces.

## Main definitions

* `Minimalist.SyntacticObject`: the syntactic objects on some leaves.

## Implementation notes

* The leaves are a parameter with no default, so these files do not import the lexicon. A file
  about lexical items takes the leaves to be `Minimalist.LexicalItem.Token`.
* The type is an abbreviation, so the API of `FreeCommMagma` applies to it directly: a map out of
  it is determined by its values on the leaves, and relabelling leaves is `FreeCommMagma.map`.
* Lean reads `{a, b}` as `insert a {b}`, so with `{b} = b` the braces `{a, {b, c}}` are
  `a * (b * c)`. The braces `{b}` of a single object are therefore `b` itself, and the Merge of `b`
  with itself is `{b, b}`, for which Marcolli, Chomsky, and Berwick also write `{b}`. The reading of
  the braces as sets is `SyntacticObject/SetFormation.lean`.
* No leaf is set apart as a trace. What a moved term leaves behind is a parameter of Merge in
  `Workspace/Merge.lean`: nothing, a trace chosen among the leaves, or a copy. Where it is a copy,
  the occurrences of the term are the copies of `PlanarSyntacticObject/Copy.lean`.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

/-- The syntactic objects on the leaves `α`, the free commutative magma on them. -/
abbrev SyntacticObject (α : Type*) :=
  FreeCommMagma α

variable {α : Type*}

namespace SyntacticObject

/-- A leaf, the object of one item. -/
abbrev leaf (a : α) : SyntacticObject α := FreeCommMagma.of a

instance : Coe α (SyntacticObject α) := ⟨leaf⟩

instance : Singleton (SyntacticObject α) (SyntacticObject α) := ⟨id⟩

instance : Insert (SyntacticObject α) (SyntacticObject α) := ⟨(· * ·)⟩

@[simp] theorem insert_def (l r : SyntacticObject α) : ({l, r} : SyntacticObject α) = l * r := rfl

end SyntacticObject

end Minimalist
