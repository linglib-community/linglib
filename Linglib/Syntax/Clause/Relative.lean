/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Order.Interval.Finset.Defs

/-!
# The Accessibility Hierarchy

A relative clause relativizes a position inside it, such as its subject or its direct object. Keenan
and Comrie's Accessibility Hierarchy orders the relativizable positions by how widely languages
relativize them, from the subject, the most accessible, down to the object of comparison. The
positions so ordered form a bounded linear order.

## Main definitions

* `Relativization.Position`: the relativizable positions, linearly ordered by accessibility with
  the subject on top.

## References

* [keenan-comrie-1977]
-/

@[expose] public section

namespace Relativization

/-- The relativizable positions of [keenan-comrie-1977]'s Accessibility Hierarchy,
subject > direct object > indirect object > oblique > genitive > object of comparison. A higher
position is relativizable in more languages and by lighter strategies. -/
inductive Position where
  | subject
  | directObject
  | indirectObject
  | oblique
  | genitive
  /-- The object of comparison, "the person [that I am taller than _]". -/
  | objComparison
  deriving DecidableEq, Repr, Fintype

namespace Position

/-- The rank of a position, higher for the more accessible. -/
def rank : Position → ℕ
  | .subject        => 5
  | .directObject   => 4
  | .indirectObject => 3
  | .oblique        => 2
  | .genitive       => 1
  | .objComparison  => 0

theorem rank_injective : Function.Injective rank := by decide

/-- In the accessibility order `p ≤ q` iff `p` is no more accessible than `q`. -/
instance : LinearOrder Position := LinearOrder.lift' rank rank_injective

/-- The subject is the top of the hierarchy, the object of comparison its bottom. -/
instance : BoundedOrder Position where
  top := .subject
  le_top := by decide
  bot := .objComparison
  bot_le := by decide

@[simp] theorem top_eq_subject : (⊤ : Position) = .subject := rfl

@[simp] theorem bot_eq_objComparison : (⊥ : Position) = .objComparison := rfl

instance : LocallyFiniteOrder Position := Fintype.toLocallyFiniteOrder

end Position

end Relativization
