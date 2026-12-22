/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BoundedOrder.Lattice

/-!
# The knowledge order

A set of truth values can carry two orders. In the *truth order* `a ≤ b` means that `b` is at least
as true as `a`, and in the *knowledge order* `a ≤ₖ b` means that `b` says at least as much as `a`.
Belnap's four values record whether a sentence has been told true and whether it has been told
false; told neither lies below told true in both orders, and lies above told false in truth and
below it in knowledge. A type with two lattice orders is Fitting's pre-bilattice, and Ginsberg's
bilattices also have a negation.

This file defines the type synonym `Know B`, which carries the knowledge order of `B`, and the
corresponding relation and operations on `B`. It also gives the knowledge orders of `Know B`, of
`Bᵒᵈ` and of function types.

## Main definitions

* `Bilattice.Know B`: a type synonym of `B` carrying the knowledge order.
* `a ≤ₖ b`: the knowledge order as a relation on `B`.
* `a ⊓ₖ b`, `a ⊔ₖ b`: the meet and join of the knowledge order as operations on `B`.

## Implementation notes

As with `OrderDual`, one should not use the definitional equality of `B` and `Know B`, but insert
the coercions `toKnow : B ≃ Know B` and `ofKnow : Know B ≃ B`.

No relation between the two orders is assumed here, and the knowledge order need not be a lattice:
that of Kleene's three values has meets and no joins.

## References

* [belnap-1977]
* [fitting-1994]
* [ginsberg-1988]
-/

@[expose] public section

variable {B : Type*}

namespace Bilattice

/-- `Know B` is a type synonym of `B` carrying the knowledge order. -/
def Know (B : Type*) : Type _ := B

/-- `toKnow` is the identity function to the `Know` of a type. -/
def toKnow : B ≃ Know B := Equiv.refl B

/-- `ofKnow` is the identity function from the `Know` of a type. -/
def ofKnow : Know B ≃ B := Equiv.refl B

@[simp] theorem toKnow_ofKnow (x : Know B) : toKnow (ofKnow x) = x := rfl
@[simp] theorem ofKnow_toKnow (x : B) : ofKnow (toKnow x) = x := rfl

instance [DecidableEq B] : DecidableEq (Know B) := inferInstanceAs (DecidableEq B)

/-! ### The relation and operations on `B` -/

section LE

/-- `a ≤ₖ b` means that `b` is at least as informative as `a`. -/
def kLE [LE (Know B)] (x y : B) : Prop := toKnow x ≤ toKnow y

@[inherit_doc] scoped infix:50 " ≤ₖ " => kLE

theorem kLE_def [LE (Know B)] {x y : B} : x ≤ₖ y ↔ toKnow x ≤ toKnow y := Iff.rfl

instance [LE (Know B)] [DecidableLE (Know B)] : DecidableRel (kLE (B := B)) :=
  fun x y ↦ inferInstanceAs (Decidable (toKnow x ≤ toKnow y))

@[refl] theorem kLE_refl [Preorder (Know B)] (x : B) : x ≤ₖ x := le_rfl

theorem kLE_trans [Preorder (Know B)] {x y z : B} (h₁ : x ≤ₖ y) (h₂ : y ≤ₖ z) : x ≤ₖ z :=
  le_trans h₁ h₂

instance [Preorder (Know B)] : Trans (kLE (B := B)) (kLE (B := B)) (kLE (B := B)) := ⟨kLE_trans⟩

theorem kLE_antisymm [PartialOrder (Know B)] {x y : B} (h₁ : x ≤ₖ y) (h₂ : y ≤ₖ x) : x = y :=
  toKnow.injective (le_antisymm h₁ h₂)

end LE

/-- `a ⊓ₖ b` is the meet of `a` and `b` in the knowledge order, their *consensus*. -/
def kInf [Min (Know B)] (x y : B) : B := ofKnow (toKnow x ⊓ toKnow y)

/-- `a ⊔ₖ b` is the join of `a` and `b` in the knowledge order, their *gullibility*. -/
def kSup [Max (Know B)] (x y : B) : B := ofKnow (toKnow x ⊔ toKnow y)

@[inherit_doc] scoped infixl:70 " ⊓ₖ " => kInf
@[inherit_doc] scoped infixl:65 " ⊔ₖ " => kSup

@[simp] theorem toKnow_kInf [Min (Know B)] (x y : B) :
    toKnow (x ⊓ₖ y) = toKnow x ⊓ toKnow y := rfl

@[simp] theorem toKnow_kSup [Max (Know B)] (x y : B) :
    toKnow (x ⊔ₖ y) = toKnow x ⊔ toKnow y := rfl

/-! ### Exchanging the two orders

The knowledge order of `Know B` is the truth order of `B`. -/

instance [LE B] : LE (Know (Know B)) := inferInstanceAs (LE B)
instance [Preorder B] : Preorder (Know (Know B)) := inferInstanceAs (Preorder B)
instance [PartialOrder B] : PartialOrder (Know (Know B)) := inferInstanceAs (PartialOrder B)
instance [Lattice B] : Lattice (Know (Know B)) := inferInstanceAs (Lattice B)
instance [LE B] [BoundedOrder B] : BoundedOrder (Know (Know B)) := inferInstanceAs (BoundedOrder B)

/-! ### Reversing the truth order

The knowledge order of `Bᵒᵈ` is the knowledge order of `B`. -/

instance [LE (Know B)] : LE (Know Bᵒᵈ) := inferInstanceAs (LE (Know B))
instance [Preorder (Know B)] : Preorder (Know Bᵒᵈ) := inferInstanceAs (Preorder (Know B))
instance [PartialOrder (Know B)] : PartialOrder (Know Bᵒᵈ) :=
  inferInstanceAs (PartialOrder (Know B))
instance [SemilatticeInf (Know B)] : SemilatticeInf (Know Bᵒᵈ) :=
  inferInstanceAs (SemilatticeInf (Know B))
instance [Lattice (Know B)] : Lattice (Know Bᵒᵈ) := inferInstanceAs (Lattice (Know B))
instance [LE (Know B)] [OrderBot (Know B)] : OrderBot (Know Bᵒᵈ) :=
  inferInstanceAs (OrderBot (Know B))
instance [LE (Know B)] [BoundedOrder (Know B)] : BoundedOrder (Know Bᵒᵈ) :=
  inferInstanceAs (BoundedOrder (Know B))

/-! ### Function types

The knowledge order of a function type is pointwise. -/

section Pi

variable {ι : Type*} {π : ι → Type*}

instance [∀ i, LE (Know (π i))] : LE (Know (∀ i, π i)) := inferInstanceAs (LE (∀ i, Know (π i)))
instance [∀ i, Preorder (Know (π i))] : Preorder (Know (∀ i, π i)) :=
  inferInstanceAs (Preorder (∀ i, Know (π i)))
instance [∀ i, PartialOrder (Know (π i))] : PartialOrder (Know (∀ i, π i)) :=
  inferInstanceAs (PartialOrder (∀ i, Know (π i)))
instance [∀ i, SemilatticeInf (Know (π i))] : SemilatticeInf (Know (∀ i, π i)) :=
  inferInstanceAs (SemilatticeInf (∀ i, Know (π i)))
instance [∀ i, Lattice (Know (π i))] : Lattice (Know (∀ i, π i)) :=
  inferInstanceAs (Lattice (∀ i, Know (π i)))
instance [∀ i, LE (Know (π i))] [∀ i, OrderBot (Know (π i))] : OrderBot (Know (∀ i, π i)) :=
  inferInstanceAs (OrderBot (∀ i, Know (π i)))
instance [∀ i, LE (Know (π i))] [∀ i, BoundedOrder (Know (π i))] :
    BoundedOrder (Know (∀ i, π i)) :=
  inferInstanceAs (BoundedOrder (∀ i, Know (π i)))

theorem Pi.kLE_def [∀ i, LE (Know (π i))] {f g : ∀ i, π i} : f ≤ₖ g ↔ ∀ i, f i ≤ₖ g i := Iff.rfl

end Pi

end Bilattice
