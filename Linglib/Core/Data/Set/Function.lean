/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Function.Basic

/-!
# Functions that agree on a set except at a point

A function and its update at `x` agree on `s` exactly when the value at `x` does not change or `x`
lies outside `s`. The same holds with agreement weakened to any reflexive relation between the
values.

## Main statements

* `Set.forall_mem_rel_update_iff`: the statement for a reflexive relation.
* `Set.eqOn_update_iff`: the statement for equality.

`[UPSTREAM]` candidate for `Mathlib/Data/Set/Function.lean`.
-/

public section

namespace Set

variable {α β : Type*} [DecidableEq α] {s : Set α}

theorem forall_mem_rel_update_iff (r : β → β → Prop) [Std.Refl r] (f : α → β) (a : α) (b : β) :
    (∀ x ∈ s, r (f x) (Function.update f a b x)) ↔ r (f a) b ∨ a ∉ s := by
  rw [Function.forall_update_iff f (p := fun x y ↦ x ∈ s → r (f x) y)]
  simp [Std.Refl.refl, imp_iff_or_not]

theorem eqOn_update_iff (f : α → β) (a : α) (b : β) :
    EqOn f (Function.update f a b) s ↔ f a = b ∨ a ∉ s :=
  forall_mem_rel_update_iff (· = ·) f a b

end Set
