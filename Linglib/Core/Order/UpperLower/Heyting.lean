/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# The Heyting algebra of lower sets

The lower sets of a preorder form a completely distributive lattice under inclusion, and so a
Heyting algebra. An element is in the implication `s ⇨ t` if every element of `s` below it is in
`t`, and in the pseudo-complement `sᶜ` if no element below it is in `s`.

## Main results

* `LowerSet.mem_himp_iff`, `LowerSet.mem_compl_iff_forall`: membership in an implication and in a
  pseudo-complement.
-/

public section

namespace LowerSet

variable {α : Type*} [Preorder α] {s t : LowerSet α} {a : α}

theorem mem_himp_iff : a ∈ s ⇨ t ↔ ∀ b ≤ a, b ∈ s → b ∈ t := by
  rw [← Iic_le, le_himp_iff]
  exact ⟨fun h _ hb hs ↦ h ⟨hb, hs⟩, fun h _ hb ↦ h _ hb.1 hb.2⟩

theorem mem_compl_iff_forall : a ∈ sᶜ ↔ ∀ b ≤ a, b ∉ s := by
  rw [← himp_bot, mem_himp_iff]
  rfl

end LowerSet
