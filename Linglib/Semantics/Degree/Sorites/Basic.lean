/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Logic.Relation

/-!
# Soritical arguments

A *soritical argument* for a predicate `P` along a relation `R` has three premises. These are a base
case `a` with `P`, *tolerance*, which says that `P` passes from `x` to `y` whenever `R x y`, and a
counterexample `b` without `P`. Tolerance carries `P` along every finite chain of `R`-steps from
`a`, so the premises are jointly satisfiable by some predicate exactly when no such chain reaches
`b`.

Whether `R` is transitive decides how far this restricts the premises. Let `R` be reflexive. If it
is transitive, a chain of steps is itself a step, and the premises are satisfiable between any two
things that `R` does not relate. If it is not transitive, there are two things that `R` does not
relate and that a chain of two steps joins, and no predicate satisfies the premises between them.

## Main definitions

* `Sorites`: the premises of a soritical argument.

## Main results

* `exists_sorites_iff`: some predicate satisfies the premises from `a` to `b` exactly when `b` is
  not reachable from `a`.
* `Sorites.reflTransGen`: tolerance along a relation is tolerance along its finite chains.
* `Sorites.swap`: the contrapositive argument, for the negated predicate along the converse relation
  from `b` to `a`.
* `Sorites.comap`: the premises pull back along a map that sends steps to steps.
* `forall_exists_sorites_iff_isTrans`: a reflexive relation is transitive exactly when the premises
  are satisfiable between any two things that it does not relate.

## Implementation notes

The conclusion of the argument, that `P` holds of everything reached from `a`, is not a field: it
follows from the base case and tolerance (`Sorites.of_reflTransGen`), and with the counterexample it
is the contradiction of the paradox.

## References

* [van-rooij-2011a]
-/

@[expose] public section

open Relation

/-- The premises of a soritical argument are a base case `a` with `P`, tolerance of `P` along `R`,
and a counterexample `b` without `P`. -/
structure Sorites {α : Type*} (P : α → Prop) (R : α → α → Prop) (a b : α) : Prop where
  /-- The base case has the property. -/
  base : P a
  /-- The property passes along a step. -/
  tolerance : ∀ ⦃x y⦄, P x → R x y → P y
  /-- The counterexample lacks the property. -/
  counter : ¬ P b

namespace Sorites

variable {α β : Type*} {P : α → Prop} {R : α → α → Prop} {a b y : α}

/-- Tolerance along a relation is tolerance along its finite chains. -/
protected theorem reflTransGen (h : Sorites P R a b) : Sorites P (ReflTransGen R) a b where
  base := h.base
  tolerance x y hx hxy := by
    induction hxy with
    | refl => exact hx
    | tail _ hcd ih => exact h.tolerance ih hcd
  counter := h.counter

/-- The conclusion of a soritical argument: whatever is reached from the base case has the
property. -/
theorem of_reflTransGen (h : Sorites P R a b) (hy : ReflTransGen R a y) : P y :=
  h.reflTransGen.tolerance h.base hy

theorem not_reflTransGen (h : Sorites P R a b) : ¬ ReflTransGen R a b :=
  fun hab ↦ h.counter (h.of_reflTransGen hab)

/-- The contrapositive of a soritical argument is one for the negated predicate along the converse
relation, from the counterexample to the base case. -/
protected theorem swap (h : Sorites P R a b) : Sorites (¬ P ·) (Function.swap R) b a :=
  ⟨h.counter, fun _ _ hx hxy hy ↦ hx (h.tolerance hy hxy), not_not_intro h.base⟩

theorem mono {R' : α → α → Prop} (h : Sorites P R a b) (hR : ∀ x y, R' x y → R x y) :
    Sorites P R' a b :=
  ⟨h.base, fun _ _ hx hxy ↦ h.tolerance hx (hR _ _ hxy), h.counter⟩

/-- A soritical argument pulls back along a map that sends steps to steps. -/
theorem comap {S : β → β → Prop} {a b : β} (f : β → α) (h : Sorites P R (f a) (f b))
    (hf : ∀ x y, S x y → R (f x) (f y)) : Sorites (P ∘ f) S a b :=
  ⟨h.base, fun _ _ hx hxy ↦ h.tolerance hx (hf _ _ hxy), h.counter⟩

end Sorites

section Relation

variable {α : Type*} {R : α → α → Prop} {a b : α}

/-- Some predicate satisfies the premises of a soritical argument from `a` to `b` exactly when no
finite chain of steps leads from `a` to `b`. -/
theorem exists_sorites_iff : (∃ P, Sorites P R a b) ↔ ¬ ReflTransGen R a b :=
  ⟨fun ⟨_, h⟩ ↦ h.not_reflTransGen, fun h ↦ ⟨ReflTransGen R a, .refl, fun _ _ ↦ .tail, h⟩⟩

end Relation

/-! ### Transitive relations -/

section Transitive

variable {α : Type*} {R : α → α → Prop} {a b : α}

/-- Along a preorder relation, some predicate satisfies the premises of a soritical argument exactly
when its base case is not related to its counterexample. -/
theorem exists_sorites_iff_not [Std.Refl R] [IsTrans α R] : (∃ P, Sorites P R a b) ↔ ¬ R a b := by
  rw [exists_sorites_iff, reflTransGen_eq_self]

/-- A reflexive relation is transitive exactly when some predicate satisfies the premises of a
soritical argument between any two things that it does not relate. -/
theorem forall_exists_sorites_iff_isTrans [Std.Refl R] :
    (∀ a b, ¬ R a b → ∃ P, Sorites P R a b) ↔ IsTrans α R :=
  ⟨fun h ↦ ⟨fun a _ c hab hbc ↦ Classical.byContradiction fun hac ↦
      exists_sorites_iff.1 (h a c hac) ((ReflTransGen.single hab).tail hbc)⟩,
    fun _ _ _ ↦ exists_sorites_iff_not.2⟩

end Transitive
