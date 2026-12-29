/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Monotone.Monovary
public import Mathlib.Order.Preorder.Chain

/-!
# Monovariance and chains

Two functions vary together on a set when a strict change in one implies a change in the other.
For functions into linear orders, this says that their pairs of values are totally ordered
componentwise. We prove it for the two projections of a product: a set of pairs is a chain in the
product order if and only if its second coordinate monovaries with its first.

## Main results

* `isChain_iff_monovaryOn`: a set of pairs is a chain if and only if its coordinates monovary.

## Implementation notes

`[UPSTREAM]` The statement belongs beside `monovary_comm` in mathlib's
`Mathlib/Order/Monotone/Monovary.lean`. Mathlib has union, insertion, and image lemmas for chains
and none for `MonovaryOn`, so a condition on pairs is best stated as a chain.
-/

public section

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Set (α × β)}

/-- A set of pairs is a chain in the product order if and only if its coordinates monovary. -/
theorem isChain_iff_monovaryOn : IsChain (· ≤ ·) s ↔ MonovaryOn Prod.snd Prod.fst s := by
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb _ ↦ ?_⟩
  · exact (h.le_of_not_gt hb ha fun hba ↦ hba.le.1.not_gt hab).2
  · rcases lt_trichotomy a.1 b.1 with hab | hab | hab
    · exact .inl ⟨hab.le, h ha hb hab⟩
    · exact (le_total a.2 b.2).imp (⟨hab.le, ·⟩) (⟨hab.ge, ·⟩)
    · exact .inr ⟨hab.le, h hb ha hab⟩
