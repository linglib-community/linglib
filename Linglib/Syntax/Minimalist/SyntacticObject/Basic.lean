/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Algebra.FreeCommMagma

/-!
# Syntactic objects

Marcolli, Chomsky and Berwick define the syntactic objects as the free nonassociative commutative
magma on the lexical items and syntactic features, with Merge as its product, and the planar
syntactic objects as the free magma on the same set. Here `SyntacticObject α` and
`PlanarSyntacticObject α` are those two magmas on any leaves `α`, Merge is `*`, also written in
braces, and forgetting the order of daughters is the projection from the second to the first. It
has no section that commutes with Merge.

## Main definitions

* `Minimalist.SyntacticObject`: the syntactic objects on some leaves.
* `Minimalist.PlanarSyntacticObject`: the syntactic objects with an order of daughters.
* `Minimalist.PlanarSyntacticObject.toSyntacticObject`: forgetting the order.

## Main results

* `Minimalist.PlanarSyntacticObject.isEmpty_mulHom`: no homomorphism of magmas goes from syntactic
  objects to planar ones.

## Implementation notes

* The leaves are a parameter with no default, so these files do not import the lexicon. A file
  about lexical items takes the leaves to be `Minimalist.LexicalItem.Token`.
* The two types are abbreviations, so the API of `FreeMagma` and `FreeCommMagma` applies to them
  directly: a map out of either is determined by its values on the leaves, and relabelling leaves
  is `FreeCommMagma.map`.
* Lean reads `{a, b}` as `insert a {b}`, so with `{b} = b` the braces `{a, {b, c}}` are
  `a * (b * c)`.
* No leaf is a trace. A term that has moved occurs at each place it has been, and its
  occurrences are the copies of `SyntacticObject/Position.lean`.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

/-- The planar syntactic objects on the leaves `α`, the free magma on them:
[marcolli-chomsky-berwick-2025] §1.12's planar syntactic objects. -/
abbrev PlanarSyntacticObject (α : Type*) :=
  FreeMagma α

/-- The syntactic objects on the leaves `α`, the free commutative magma on them. -/
abbrev SyntacticObject (α : Type*) :=
  FreeCommMagma α

variable {α : Type*}

namespace PlanarSyntacticObject

/-- A leaf, the object of one item. -/
abbrev leaf (a : α) : PlanarSyntacticObject α := FreeMagma.of a

instance : Coe α (PlanarSyntacticObject α) := ⟨leaf⟩

instance : Singleton (PlanarSyntacticObject α) (PlanarSyntacticObject α) := ⟨id⟩

instance : Insert (PlanarSyntacticObject α) (PlanarSyntacticObject α) := ⟨(· * ·)⟩

@[simp] theorem singleton_def (p : PlanarSyntacticObject α) : ({p} : PlanarSyntacticObject α) = p :=
  rfl

@[simp] theorem insert_def (l r : PlanarSyntacticObject α) :
    (insert l r : PlanarSyntacticObject α) = l * r := rfl

/-- Forgetting the order is the quotient map to the syntactic object. -/
@[coe] def toSyntacticObject (p : PlanarSyntacticObject α) : SyntacticObject α :=
  FreeMagma.toFreeCommMagma p

instance : Coe (PlanarSyntacticObject α) (SyntacticObject α) := ⟨toSyntacticObject⟩

@[simp] theorem toSyntacticObject_of (a : α) :
    toSyntacticObject (FreeMagma.of a : PlanarSyntacticObject α) = FreeCommMagma.of a := rfl

@[simp] theorem toSyntacticObject_mul (l r : PlanarSyntacticObject α) :
    toSyntacticObject (l * r) = toSyntacticObject l * toSyntacticObject r :=
  map_mul FreeMagma.toFreeCommMagma l r

theorem toSyntacticObject_surjective :
    Function.Surjective (toSyntacticObject : PlanarSyntacticObject α → SyntacticObject α) :=
  FreeMagma.toFreeCommMagma_surjective

/-- No magma homomorphism maps syntactic objects to planar ones, so no choice of an order of
daughters commutes with Merge. -/
theorem isEmpty_mulHom [Nonempty α] : IsEmpty (SyntacticObject α →ₙ* PlanarSyntacticObject α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨fun φ ↦ ?_⟩
  let x : SyntacticObject α := FreeCommMagma.of a
  have h : φ x * (φ x * φ x) = φ x * φ x * φ x := by
    simpa only [map_mul] using congrArg φ (mul_comm x (x * x))
  injection h with h _
  have hlen : (φ x).length = (φ x).length + (φ x).length := congrArg FreeMagma.length h
  have := (φ x).length_pos
  omega

end PlanarSyntacticObject

namespace SyntacticObject

/-- A leaf, the object of one item. -/
abbrev leaf (a : α) : SyntacticObject α := FreeCommMagma.of a

theorem leaf_injective : Function.Injective (leaf : α → SyntacticObject α) :=
  FreeCommMagma.of_injective

instance : Coe α (SyntacticObject α) := ⟨leaf⟩

instance : Singleton (SyntacticObject α) (SyntacticObject α) := ⟨id⟩

instance : Insert (SyntacticObject α) (SyntacticObject α) := ⟨(· * ·)⟩

@[simp] theorem insert_def (l r : SyntacticObject α) : ({l, r} : SyntacticObject α) = l * r := rfl

end SyntacticObject

end Minimalist
