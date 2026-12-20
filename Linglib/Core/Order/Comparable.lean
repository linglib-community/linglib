/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Ordering.Lemmas
public import Mathlib.Order.Comparable

/-!
# Incomparability and three-way comparison under a relation

Under a transitive relation the elements incomparable to a given one are convex, and the
three-way comparison `cmpUsing r` of an element of an irreflexive relation with itself is `eq`.

## Main statements

* `IncompRel.of_rel_of_rel`
* `cmpUsing_self`

## Implementation notes

`[UPSTREAM]` candidates for `Mathlib/Order/Comparable.lean` and
`Mathlib/Data/Ordering/Lemmas.lean`.
-/

public section

variable {α : Type*} {r : α → α → Prop} {a b c d : α}

/-- Under a transitive relation the elements incomparable to a given one are convex: an element
between two of them is one of them. -/
theorem IncompRel.of_rel_of_rel [IsTrans α r] (hb : IncompRel r a b) (hd : IncompRel r a d)
    (hbc : r b c) (hcd : r c d) : IncompRel r a c :=
  ⟨fun h ↦ hd.1 (_root_.trans h hcd), fun h ↦ hb.2 (_root_.trans hbc h)⟩

@[simp] theorem cmpUsing_self [DecidableRel r] [Std.Irrefl r] (a : α) : cmpUsing r a a = .eq :=
  (cmpUsing_eq_eq a a).2 ⟨Std.Irrefl.irrefl a, Std.Irrefl.irrefl a⟩
