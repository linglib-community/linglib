/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Decidability and class counts of equivalence relations

The kernel of a map into a type with decidable equality is decidable, and on a finite type so are
the order and the equality of decidable equivalence relations. On a finite type a strictly finer
equivalence relation has strictly more classes.

## Main results

* `Setoid.card_quotient_strictAnti`: a strictly finer equivalence relation has more classes.

## Implementation notes

[UPSTREAM] candidate for `Mathlib/Order/Setoid/Basic.lean`.
-/

@[expose] public section

namespace Setoid

variable {α β : Type*}

instance [DecidableEq β] (f : α → β) : DecidableRel (ker f) :=
  fun a b ↦ inferInstanceAs (Decidable (f a = f b))

section Fintype

variable [Fintype α] (r s : Setoid α) [DecidableRel r] [DecidableRel s]

instance : Decidable (r ≤ s) :=
  inferInstanceAs (Decidable (∀ a b, r a b → s a b))

instance : Decidable (r = s) :=
  decidable_of_iff (∀ a b, r a b ↔ s a b) Setoid.ext_iff.symm

end Fintype

/-- On a finite type a strictly finer equivalence relation has strictly more classes. -/
theorem card_quotient_strictAnti [Finite α] :
    StrictAnti fun r : Setoid α ↦ Nat.card (Quotient r) := fun r s h ↦ by
  have hf : (map_of_le h.le).Surjective := Quotient.ind fun a ↦ ⟨⟦a⟧, rfl⟩
  refine (Nat.card_le_card_of_surjective _ hf).lt_of_ne fun he ↦ h.not_ge fun a b hab ↦ ?_
  exact Quotient.exact ((hf.bijective_of_nat_card_le he.ge).1 (Quotient.sound hab))

end Setoid
