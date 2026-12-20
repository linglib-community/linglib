/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.InvolutiveCompl

/-!
# De Morgan and Kleene algebras

In classical logic the conjunction of a sentence with its negation has the least value, and their
disjunction the greatest. Kleene's three-valued negation gives up both laws and keeps two others: it
reverses the order of truth, and it cancels when doubled. A **De Morgan algebra** is a bounded
distributive lattice with such a negation, an involutive complement. A **Kleene algebra** adds
Kleene's law, that a contradiction *a* ⊓ *a*ᶜ lies below every excluded middle *b* ⊔ *b*ᶜ. Kalman's
"normal" lattices with involution are the distributive lattices satisfying it, with or without
bounds. Every Boolean algebra is a Kleene algebra, since there a contradiction is the least element,
and so is every chain with an involutive complement, of which Kleene's three truth values are the
standard example that is not Boolean.

Kleene's law says that an element below its own complement lies below every element above its own
complement. An element equal to its complement is both, so a lattice satisfying the law has at most
one such element, its center.

## Main definitions

* `IsKleeneLattice`: the Kleene law, a Prop mixin over `[Lattice α] [InvolutiveCompl α]`.

## Main results

* `isKleeneLattice_iff_forall_le_of_le_compl_of_compl_le`: Kleene's law holds exactly when every
  element below its complement lies below every element above its complement.
* `IsKleeneLattice.eq_of_compl_eq_self`: a lattice satisfying Kleene's law has at most one element
  equal to its complement.
* `BooleanAlgebra.toIsKleeneLattice`: every Boolean algebra is a Kleene algebra.
* `LinearOrder.toIsKleeneLattice`: every chain with an involutive complement satisfies Kleene's law.
* `Prod` and `Pi` instances of `IsKleeneLattice`.

## Implementation notes

A De Morgan algebra is written `[DistribLattice α] [BoundedOrder α] [InvolutiveCompl α]` and needs
no class of its own. "Kleene algebra" here is the lattice notion, not the regular-expression
star-semiring of mathlib's root `KleeneAlgebra`. Kalman's construction of Kleene algebras from
distributive lattices is in `Core/Order/DeMorganAlgebra/Kalman.lean`.

## References

* [kalman-1958]
-/

@[expose] public section

variable {α β : Type*}

/-- A lattice with an involutive complement satisfies **Kleene's law** when the meet of any element
with its complement lies below the join of any element with its complement, so that contradictions
lie below excluded middles. Kalman's "normal" i-lattices are the distributive lattices with an
involution satisfying it, and with bounds they are the Kleene algebras. -/
class IsKleeneLattice (α : Type*) [Lattice α] [InvolutiveCompl α] : Prop where
  /-- The Kleene law. -/
  inf_compl_le_sup_compl (a b : α) : a ⊓ aᶜ ≤ b ⊔ bᶜ

section Lattice

variable [Lattice α] [InvolutiveCompl α]

theorem isKleeneLattice_iff_forall_le_of_le_compl_of_compl_le :
    IsKleeneLattice α ↔ ∀ a b : α, a ≤ aᶜ → bᶜ ≤ b → a ≤ b where
  mp _ a b ha hb := by
    simpa [inf_of_le_left ha, sup_of_le_left hb] using IsKleeneLattice.inf_compl_le_sup_compl a b
  mpr h := ⟨fun a b ↦ h _ _ (by simp [InvolutiveCompl.compl_compl])
    (by simp [InvolutiveCompl.compl_compl, inf_comm])⟩

variable [IsKleeneLattice α] {a b : α}

theorem IsKleeneLattice.le_of_le_compl_of_compl_le (ha : a ≤ aᶜ) (hb : bᶜ ≤ b) : a ≤ b :=
  isKleeneLattice_iff_forall_le_of_le_compl_of_compl_le.1 ‹_› a b ha hb

/-- A lattice satisfying Kleene's law has at most one element equal to its complement. -/
theorem IsKleeneLattice.eq_of_compl_eq_self (ha : aᶜ = a) (hb : bᶜ = b) : a = b :=
  (le_of_le_compl_of_compl_le ha.ge hb.le).antisymm (le_of_le_compl_of_compl_le hb.ge ha.le)

end Lattice

/-- Every Boolean algebra satisfies Kleene's law, since there the meet of an element with its
complement is the least element. -/
instance (priority := 100) BooleanAlgebra.toIsKleeneLattice [BooleanAlgebra α] :
    IsKleeneLattice α :=
  ⟨fun a _ ↦ (BooleanAlgebra.inf_compl_le_bot a).trans _root_.bot_le⟩

/-- Every chain with an involutive complement satisfies Kleene's law. -/
instance (priority := 100) LinearOrder.toIsKleeneLattice [LinearOrder α] [InvolutiveCompl α] :
    IsKleeneLattice α :=
  ⟨fun a b ↦ not_lt.1 fun h ↦ by
    simp only [lt_inf_iff, sup_lt_iff] at h
    exact h.1.1.not_ge (InvolutiveCompl.compl_le_compl_iff_le.1 h.2.2.le)⟩

instance [Lattice α] [Lattice β] [InvolutiveCompl α] [InvolutiveCompl β] [IsKleeneLattice α]
    [IsKleeneLattice β] : IsKleeneLattice (α × β) :=
  ⟨fun a b ↦ ⟨IsKleeneLattice.inf_compl_le_sup_compl a.1 b.1,
    IsKleeneLattice.inf_compl_le_sup_compl a.2 b.2⟩⟩

instance {ι : Type*} {π : ι → Type*} [∀ i, Lattice (π i)] [∀ i, InvolutiveCompl (π i)]
    [∀ i, IsKleeneLattice (π i)] : IsKleeneLattice (∀ i, π i) :=
  ⟨fun f g i ↦ IsKleeneLattice.inf_compl_le_sup_compl (f i) (g i)⟩
