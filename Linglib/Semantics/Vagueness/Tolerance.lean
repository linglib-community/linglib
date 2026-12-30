/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation

/-!
# Tolerance along a relation

Let `R` be a relation of similarity between things, and `P` a set of them. A thing is *strictly*
`P` if everything similar to it is `P`, and *tolerantly* `P` if something similar to it is `P`.
These are the core `R.core P` and the preimage `R.preimage P` of `P` along `R`. A *borderline case*
is tolerantly but not strictly `P`, and `P` is *tolerant* if everything that is `P` is strictly
`P`, that is, if `P ⊆ R.core P`.

Each section assumes more of `R` than the one before. Along any relation, a finite chain of similar
things from a member of `P` to a nonmember passes through a member that is not strictly `P`. If `R`
is reflexive, that member is a borderline case, and strict membership entails membership, which
entails tolerant membership. If `R` is also symmetric, `P` is tolerant exactly when it has no
borderline cases, and whatever is two steps away from something strictly `P` is tolerantly `P`.

Transitivity is assumed nowhere here.

## Main results

* `SetRel.nonempty_sdiff_core_of_reflTransGen`: a chain from a member of `P` to a nonmember passes
  through a member that is not strictly `P`.
* `SetRel.nonempty_preimage_sdiff_core_of_reflTransGen`: along a reflexive relation, such a chain
  passes through a borderline case.
* `SetRel.subset_core_iff_preimage_subset_core`: along a reflexive and symmetric relation, a set is
  tolerant exactly when it has no borderline cases.
* `SetRel.image_image_core_subset_preimage`: along a symmetric relation, two steps from a strict
  case lead to a tolerant case.

## Implementation notes

The strict and tolerant cases are written with mathlib's `SetRel.core` and `SetRel.preimage` and
have no names of their own, so that mathlib's lemmas apply. On predicates the same operators are
necessity and possibility, `□[R]` and `◇[R]`, and by `ModalLogic.box_four_iff` the strict cases are
always strictly strict exactly when `R` is transitive.

Strict and tolerant satisfaction are those of Cobreros and colleagues. With similarity as being
within a margin for error, the strict cases are the clear cases of Williamson's logic of clarity.

## References

* [cobreros-etal-2012]
* [williamson-1994]
-/

public section

open Relation

namespace SetRel

variable {α : Type*} {R : SetRel α α} {P : Set α} {a b : α}

/-! ### Any relation -/

/-- A finite chain of steps from a member of `P` to a nonmember passes through a member that is not
strictly `P`. -/
theorem nonempty_sdiff_core_of_reflTransGen (h : ReflTransGen (· ~[R] ·) a b) (ha : a ∈ P)
    (hb : b ∉ P) : (P \ R.core P).Nonempty := by
  by_contra hP
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hP
  refine hb ?_
  clear hb
  induction h with
  | refl => exact ha
  | tail _ hcd ih => exact hP ih hcd

/-- Whatever is one step from a strict case is a case. -/
theorem image_core_subset : R.image (R.core P) ⊆ P :=
  image_subset_iff.2 subset_rfl

/-! ### Reflexive relations -/

theorem core_subset_self [R.IsRefl] : R.core P ⊆ P :=
  fun _ hx ↦ hx R.rfl

/-- Along a reflexive relation, a finite chain of steps from a member of `P` to a nonmember passes
through a borderline case. -/
theorem nonempty_preimage_sdiff_core_of_reflTransGen [R.IsRefl]
    (h : ReflTransGen (· ~[R] ·) a b) (ha : a ∈ P) (hb : b ∉ P) :
    (R.preimage P \ R.core P).Nonempty :=
  (nonempty_sdiff_core_of_reflTransGen h ha hb).mono
    (Set.sdiff_subset_sdiff_left (self_subset_preimage P))

/-! ### Symmetric relations -/

/-- Along a reflexive and symmetric relation, a set is tolerant exactly when every tolerant case is
strict, that is, when it has no borderline cases. -/
theorem subset_core_iff_preimage_subset_core [R.IsRefl] [R.IsSymm] :
    P ⊆ R.core P ↔ R.preimage P ⊆ R.core P :=
  ⟨fun h ↦ preimage_eq_image.trans_subset (image_subset_iff.2 h) |>.trans h,
    (self_subset_preimage P).trans⟩

/-- Along a symmetric relation, two steps from a strict case lead to a tolerant case. -/
theorem image_image_core_subset_preimage [R.IsSymm] :
    R.image (R.image (R.core P)) ⊆ R.preimage P :=
  (image_mono image_core_subset).trans preimage_eq_image.superset

end SetRel
