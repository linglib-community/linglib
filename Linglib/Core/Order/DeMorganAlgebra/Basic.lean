/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Basic

/-!
# De Morgan algebras

This file defines involutive complements. An **involutive complement** on an ordered set is an
operation `ᶜ` that undoes itself, `aᶜᶜ = a`, and reverses the order. A **De Morgan algebra** is a
bounded distributive lattice with one. The complement of a Boolean algebra is involutive. So is
negation on Kleene's three truth values, which leaves the middle value where it is, and that case
shows what is not assumed: `a ⊓ aᶜ` need not be the bottom element. The De Morgan laws hold all the
same, since they follow from the two properties alone. Birkhoff calls the operation an involution,
and Kalman calls a lattice that has one a lattice with involution.

## Main definitions

* `InvolutiveCompl`: the data class of an involutive, order-reversing complement, extending the
  notation class `Compl` and parameterized by the order, as mathlib's `InvolutiveNeg` extends
  `Neg` and `OrderTop` takes `[LE α]`.
* `InvolutiveCompl.complOrderIso`: the involution as an order isomorphism `α ≃o αᵒᵈ`.

## Main results

* `InvolutiveCompl.compl_sup`, `InvolutiveCompl.compl_inf`: the De Morgan laws.
* `InvolutiveCompl.compl_le_compl_iff_le`: `bᶜ ≤ aᶜ ↔ a ≤ b`.
* `InvolutiveCompl.le_compl_comm`, `InvolutiveCompl.compl_le_iff_compl_le`: `a ≤ bᶜ ↔ b ≤ aᶜ` and
  `aᶜ ≤ b ↔ bᶜ ≤ a`.
* `InvolutiveCompl.compl_bot`, `InvolutiveCompl.compl_top`: the complement exchanges the bounds.
* `BooleanAlgebra.toInvolutiveCompl`: a Boolean algebra's complement is involutive.

## Implementation notes

A De Morgan algebra is written `[DistribLattice α] [BoundedOrder α] [InvolutiveCompl α]` and needs
no class of its own. Kleene's law is in `Core/Order/DeMorganAlgebra/Kleene.lean`.

The lemmas are protected in the `InvolutiveCompl` namespace because the root names (`compl_compl`,
`compl_sup`, ...) belong to mathlib's Boolean and Heyting API. Each has the name, statement and
`simp` attribute of the lemma mathlib states for Boolean algebras, so that upstream the Boolean ones
would be generalized to `InvolutiveCompl` by changing their hypothesis, and `complOrderIso` would
generalize mathlib's `OrderIso.compl`.
There is no `OrderDual` instance: its complement would have to agree with the one mathlib's
`OrderDual.instBiheytingAlgebra` gives the dual of a Boolean algebra, the one place a genuine
`Compl` diamond can arise.

## References

* [kalman-1958]
-/

@[expose] public section

open OrderDual

variable {α β : Type*}

/-- An **involutive complement** on an ordered set is an operation that undoes itself, so that the
complement of the complement of an element is that element, and that reverses the order. It need not
satisfy non-contradiction: the meet of an element with its complement may lie above the least
element. -/
class InvolutiveCompl (α : Type*) [LE α] extends Compl α where
  /-- The complement is involutive, `aᶜᶜ = a`. -/
  protected compl_compl (a : α) : aᶜᶜ = a
  /-- The complement reverses the order. -/
  protected compl_le_compl {a b : α} : a ≤ b → bᶜ ≤ aᶜ

namespace InvolutiveCompl

attribute [simp] InvolutiveCompl.compl_compl

section LE

variable [LE α] [InvolutiveCompl α] {a b : α}

protected theorem compl_comp_compl : compl ∘ compl = @id α :=
  funext InvolutiveCompl.compl_compl

protected theorem compl_involutive : Function.Involutive (compl : α → α) :=
  InvolutiveCompl.compl_compl

protected theorem compl_bijective : Function.Bijective (compl : α → α) :=
  InvolutiveCompl.compl_involutive.bijective

protected theorem compl_surjective : Function.Surjective (compl : α → α) :=
  InvolutiveCompl.compl_involutive.surjective

protected theorem compl_injective : Function.Injective (compl : α → α) :=
  InvolutiveCompl.compl_involutive.injective

@[simp] protected theorem compl_inj_iff : aᶜ = bᶜ ↔ a = b :=
  InvolutiveCompl.compl_injective.eq_iff

protected theorem compl_eq_comm : aᶜ = b ↔ bᶜ = a :=
  ⟨fun h ↦ h ▸ InvolutiveCompl.compl_compl a, fun h ↦ h ▸ InvolutiveCompl.compl_compl b⟩

protected theorem eq_compl_comm : a = bᶜ ↔ b = aᶜ :=
  ⟨fun h ↦ h ▸ (InvolutiveCompl.compl_compl b).symm,
    fun h ↦ h ▸ (InvolutiveCompl.compl_compl a).symm⟩

@[simp] protected theorem compl_le_compl_iff_le : bᶜ ≤ aᶜ ↔ a ≤ b :=
  ⟨fun h ↦ by simpa using InvolutiveCompl.compl_le_compl h, InvolutiveCompl.compl_le_compl⟩

protected theorem compl_le_of_compl_le (h : bᶜ ≤ a) : aᶜ ≤ b := by
  simpa using InvolutiveCompl.compl_le_compl h

protected theorem compl_le_iff_compl_le : aᶜ ≤ b ↔ bᶜ ≤ a :=
  ⟨InvolutiveCompl.compl_le_of_compl_le, InvolutiveCompl.compl_le_of_compl_le⟩

protected theorem le_compl_of_le_compl (h : a ≤ bᶜ) : b ≤ aᶜ := by
  simpa using InvolutiveCompl.compl_le_compl h

/-- An element lies below the complement of another exactly when the other lies below its
complement. -/
protected theorem le_compl_comm : a ≤ bᶜ ↔ b ≤ aᶜ :=
  ⟨InvolutiveCompl.le_compl_of_le_compl, InvolutiveCompl.le_compl_of_le_compl⟩

variable (α) in
/-- Taking complements as an order isomorphism to the order dual. -/
def complOrderIso : α ≃o αᵒᵈ where
  toFun := toDual ∘ compl
  invFun := compl ∘ ofDual
  left_inv := InvolutiveCompl.compl_compl
  right_inv a := congrArg toDual (InvolutiveCompl.compl_compl (ofDual a))
  map_rel_iff' := InvolutiveCompl.compl_le_compl_iff_le

@[simp] theorem complOrderIso_apply (a : α) : complOrderIso α a = toDual aᶜ := rfl

@[simp] theorem complOrderIso_symm_apply (a : αᵒᵈ) : (complOrderIso α).symm a = (ofDual a)ᶜ := rfl

end LE

section Preorder

variable [Preorder α] [InvolutiveCompl α] {a b : α}

@[simp] protected theorem compl_lt_compl_iff_lt : bᶜ < aᶜ ↔ a < b :=
  lt_iff_lt_of_le_iff_le' InvolutiveCompl.compl_le_compl_iff_le
    InvolutiveCompl.compl_le_compl_iff_le

variable (α)

protected theorem compl_strictAnti : StrictAnti (compl : α → α) :=
  (complOrderIso α).strictMono

protected theorem compl_antitone : Antitone (compl : α → α) :=
  (complOrderIso α).monotone

end Preorder

/-!
An order isomorphism onto the dual order carries joins to meets and the top to the bottom: these are
the De Morgan laws and the exchange of the bounds.
-/

section Lattice

variable [Lattice α] [InvolutiveCompl α]

@[simp] protected theorem compl_sup (a b : α) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ :=
  (complOrderIso α).map_sup a b

@[simp] protected theorem compl_inf (a b : α) : (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ :=
  (complOrderIso α).map_inf a b

end Lattice

section BoundedOrder

variable [PartialOrder α] [BoundedOrder α] [InvolutiveCompl α] {a : α}

@[simp] protected theorem compl_bot : (⊥ : α)ᶜ = ⊤ := (complOrderIso α).map_bot

@[simp] protected theorem compl_top : (⊤ : α)ᶜ = ⊥ := (complOrderIso α).map_top

@[simp] protected theorem compl_eq_top : aᶜ = ⊤ ↔ a = ⊥ := by
  rw [InvolutiveCompl.compl_eq_comm, InvolutiveCompl.compl_top, eq_comm]

@[simp] protected theorem compl_eq_bot : aᶜ = ⊥ ↔ a = ⊤ := by
  rw [InvolutiveCompl.compl_eq_comm, InvolutiveCompl.compl_bot, eq_comm]

end BoundedOrder

end InvolutiveCompl

/-- The complement of a Boolean algebra is involutive and reverses the order. -/
instance (priority := 100) BooleanAlgebra.toInvolutiveCompl [BooleanAlgebra α] :
    InvolutiveCompl α where
  compl_compl := compl_compl
  compl_le_compl h := compl_le_compl h

/-!
### Products and functions

A pair is complemented in each coordinate and a function at each argument, so products and function
spaces have an involutive complement when their factors do.
-/

instance [LE α] [LE β] [InvolutiveCompl α] [InvolutiveCompl β] : InvolutiveCompl (α × β) where
  compl_compl p := Prod.ext (InvolutiveCompl.compl_compl p.1) (InvolutiveCompl.compl_compl p.2)
  compl_le_compl h := ⟨InvolutiveCompl.compl_le_compl h.1, InvolutiveCompl.compl_le_compl h.2⟩

instance {ι : Type*} {π : ι → Type*} [∀ i, LE (π i)] [∀ i, InvolutiveCompl (π i)] :
    InvolutiveCompl (∀ i, π i) where
  compl_compl f := funext fun i ↦ InvolutiveCompl.compl_compl (f i)
  compl_le_compl h i := InvolutiveCompl.compl_le_compl (h i)
