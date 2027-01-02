/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.WithBot
public import Linglib.Core.Data.Part

/-!
# Feature-checking slots

The *checking slot* of a feature dimension on an item is `absent` if the item lacks the dimension,
`unvalued` if it bears the dimension without a value, and `valued v` if it bears the value `v`. A
probe bears an unvalued slot, and a nominal whose case has not been assigned bears an unvalued case
slot.

Slots are ordered by the information they hold: `absent < unvalued < valued v`, and distinct values
are incomparable.

## Main definitions

* `FeatureSlot α`: a checking slot over the values `α`.
* `FeatureSlot.value?`: the value of a slot, if it is valued.
* `FeatureSlot.offer`: the slot an unvalued item has once offered a value or none.

## Implementation notes

The order is that of `WithBot (Part α)`, where the new bottom element is the absent slot and a borne
slot is the partial value it holds.

## References

* [chomsky-2000]
-/

@[expose] public section

/-- A checking slot over the values `α`: absent, borne without a value, or borne with one. -/
inductive FeatureSlot (α : Type*) where
  /-- The slot of an item that lacks the dimension. -/
  | absent
  /-- The slot of an item that bears the dimension without a value. -/
  | unvalued
  /-- The slot of an item that bears the value `v`. -/
  | valued (v : α)
  deriving DecidableEq, Repr

namespace FeatureSlot

variable {α β : Type*} {s s' : FeatureSlot α} {v w : α} {o : Option α}

instance (priority := 100) decidableEqAbsent : (s : FeatureSlot α) → Decidable (s = absent)
  | absent => isTrue rfl
  | unvalued => isFalse nofun
  | valued _ => isFalse nofun

instance (priority := 100) decidableEqUnvalued : (s : FeatureSlot α) → Decidable (s = unvalued)
  | absent => isFalse nofun
  | unvalued => isTrue rfl
  | valued _ => isFalse nofun

/-- The value of a slot, if it is valued. -/
def value? : FeatureSlot α → Option α
  | valued v => some v
  | _ => none

@[simp] theorem value?_absent : (absent : FeatureSlot α).value? = none := rfl
@[simp] theorem value?_unvalued : (unvalued : FeatureSlot α).value? = none := rfl
@[simp] theorem value?_valued (v : α) : (valued v).value? = some v := rfl

/-- The slot an unvalued item has once offered `o`: valued if `o` is a value, unvalued otherwise. -/
def offer (o : Option α) : FeatureSlot α := o.elim unvalued valued

@[simp] theorem offer_none : offer (none : Option α) = unvalued := rfl
@[simp] theorem offer_some (v : α) : offer (some v) = valued v := rfl

@[simp] theorem offer_eq_valued_iff : offer o = valued v ↔ o = some v := by
  cases o <;> simp

@[simp] theorem offer_ne_absent (o : Option α) : offer o ≠ absent := by
  cases o <;> simp

@[simp] theorem value?_offer (o : Option α) : (offer o).value? = o := by
  cases o <;> rfl

/-- The least slot with the value `o`, absent where there is none. -/
def ofOption : Option α → FeatureSlot α
  | none => absent
  | some v => valued v

@[simp] theorem value?_ofOption (o : Option α) : (ofOption o).value? = o := by
  cases o <;> rfl

/-- A slot with its value, if any, sent through `g`. -/
def map (g : α → β) : FeatureSlot α → FeatureSlot β
  | absent => absent
  | unvalued => unvalued
  | valued v => valued (g v)

@[simp] theorem map_absent (g : α → β) : (absent : FeatureSlot α).map g = absent := rfl
@[simp] theorem map_unvalued (g : α → β) : (unvalued : FeatureSlot α).map g = unvalued := rfl
@[simp] theorem map_valued (g : α → β) (v : α) : (valued v).map g = valued (g v) := rfl

@[simp] theorem map_eq_valued_iff {g : α → β} {w : β} :
    s.map g = valued w ↔ ∃ v, s = valued v ∧ g v = w := by
  cases s <;> simp [map]

@[simp] theorem map_eq_unvalued_iff {g : α → β} : s.map g = unvalued ↔ s = unvalued := by
  cases s <;> simp [map]

@[simp] theorem value?_map (g : α → β) (s : FeatureSlot α) :
    (s.map g).value? = s.value?.map g := by
  cases s <;> rfl

@[simp] theorem map_offer (g : α → β) (o : Option α) : (offer o).map g = offer (o.map g) := by
  cases o <;> rfl

@[simp] theorem map_map {γ : Type*} (g : α → β) (h : β → γ) (s : FeatureSlot α) :
    (s.map g).map h = s.map (h ∘ g) := by
  cases s <;> rfl

/-! ### The order of slots -/

/-- A slot as a partial value or the bottom element: bottom when absent, and the partial value
it holds when borne. -/
def toPart : FeatureSlot α → WithBot (Part α)
  | absent => ⊥
  | unvalued => ↑(⊥ : Part α)
  | valued v => ↑(Part.some v)

theorem toPart_injective : Function.Injective (toPart : FeatureSlot α → WithBot (Part α)) := by
  rintro (_ | _ | v) (_ | _ | w) h <;> simp_all [toPart, Part.bot_eq_none]

/-- Slots are ordered by the information they hold: `absent < unvalued < valued v`, and distinct
values are incomparable. -/
instance : PartialOrder (FeatureSlot α) := .lift toPart toPart_injective

theorem le_def : s ≤ s' ↔ s.toPart ≤ s'.toPart := .rfl

instance : OrderBot (FeatureSlot α) where
  bot := absent
  bot_le _ := le_def.2 bot_le

@[simp] theorem bot_eq_absent : (⊥ : FeatureSlot α) = absent := rfl

@[simp] theorem unvalued_le_iff : unvalued ≤ s ↔ s ≠ absent := by
  cases s <;> simp [le_def, toPart]

@[simp] theorem valued_le_iff : valued v ≤ s ↔ s = valued v := by
  cases s <;> simp [le_def, toPart, Part.some_le_iff, Part.bot_eq_none, eq_comm]

theorem unvalued_le_valued (v : α) : unvalued ≤ valued v := by simp

theorem unvalued_le_offer (o : Option α) : unvalued ≤ offer o := by simp

instance [DecidableEq α] : DecidableLE (FeatureSlot α)
  | absent, _ => isTrue bot_le
  | unvalued, _ => decidable_of_iff _ unvalued_le_iff.symm
  | valued _, _ => decidable_of_iff _ valued_le_iff.symm

end FeatureSlot
