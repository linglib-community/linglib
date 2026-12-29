/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Algebra.FreeMonoid.Basic`, next to `FreeMonoid.map`.
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Filtering the letters of a free monoid

The *filter* of a free monoid by a predicate `p` is the endomorphism that keeps the letters
satisfying `p` and erases the others. It sends each letter to itself or to `1`. In Pin's
classification of morphisms between free monoids it is therefore length-decreasing, where the map
induced by a function on letters is length-preserving.

## Main definitions

* `FreeMonoid.filter`: the endomorphism keeping the letters that satisfy `p`.

## References

* [pin-mfa]
-/

@[expose] public section

namespace FreeMonoid

theorem toList_pow {α : Type*} (w : FreeMonoid α) (n : ℕ) :
    (w ^ n).toList = (List.replicate n w.toList).flatten := by
  rw [← List.prod_replicate, toList_prod, List.map_replicate]

variable {α : Type*} (p : α → Prop) [DecidablePred p]

/-- The endomorphism of the free monoid keeping the letters that satisfy `p`. -/
def filter : FreeMonoid α →* FreeMonoid α where
  toFun w := ofList (w.toList.filter p)
  map_one' := rfl
  map_mul' x y := congrArg ofList (List.filter_append x.toList y.toList)

@[simp] theorem toList_filter (w : FreeMonoid α) : (filter p w).toList = w.toList.filter p := rfl

@[simp] theorem filter_of (x : α) : filter p (of x) = if p x then of x else 1 := by
  by_cases h : p x <;> simp [filter, h]

end FreeMonoid
