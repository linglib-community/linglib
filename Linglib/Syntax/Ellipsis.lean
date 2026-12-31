/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.Set.Function

/-!
# Recoverability of ellipsis

In *She left, but he didn't* the verb phrase of the second clause is silent, and what it would say
is recovered from the first. The silent part of a structure is a set `s` of its positions, and it is
*recoverable* from an antecedent if each position of `s` corresponds to a position of the antecedent
with matching content.

The set, the correspondence, and the match vary independently. Theories of ellipsis differ in which
sets they let be silent, such as the complement of a head or the words of a catena. The
correspondence can relate the silent clause to a clause embedded in the antecedent. The match can be
identity or the absence of a clash.

## Main definitions

* `Ellipsis.Recoverable`: silent positions recoverable from an antecedent.

## Main results

* `Ellipsis.recoverable_update_iff`: a mismatch at one position is tolerated exactly when the
  position is pronounced.

## Implementation notes

The condition is on the content of positions. That the silent phrase have the meaning of its
antecedent is a separate condition and is not stated here.

## References

* [merchant-2001]
* [merchant-2013]
* [ranero-2021]
-/

@[expose] public section

namespace Ellipsis

variable {α α' β β' : Type*} {c : α' → α → Prop} {r : β' → β → Prop} {a : α' → β'} {t : α → β}
  {s s' : Set α}

/-- The silent positions `s` of a structure with content `t` are *recoverable* from an antecedent
with content `a` if each corresponds under `c` to a position of the antecedent whose content
matches under `r`. -/
def Recoverable (c : α' → α → Prop) (r : β' → β → Prop) (a : α' → β') (t : α → β) (s : Set α) :
    Prop :=
  ∀ x ∈ s, ∃ y, c y x ∧ r (a y) (t x)

theorem Recoverable.mono (h : Recoverable c r a t s) (hs : s' ⊆ s) : Recoverable c r a t s' :=
  fun x hx ↦ h x (hs hx)

theorem recoverable_eq_iff {a : α → β'} : Recoverable Eq r a t s ↔ ∀ x ∈ s, r (a x) (t x) := by
  simp [Recoverable]

/-- Where antecedent and target differ at one position, the silent positions are recoverable exactly
when the two contents match there or the position is pronounced. -/
theorem recoverable_update_iff [DecidableEq α] (r : β → β → Prop) [Std.Refl r] (a : α → β) (x : α)
    (v : β) : Recoverable Eq r a (Function.update a x v) s ↔ r (a x) v ∨ x ∉ s :=
  recoverable_eq_iff.trans (Set.forall_mem_rel_update_iff r a x v)

end Ellipsis
