/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Comparable
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Soritical arguments

A *soritical argument* for a predicate `P` along a relation `R` has three premises. These are a base
case `a` with `P`, *tolerance*, which says that `P` passes from `x` to `y` whenever `R x y`, and a
counterexample `b` without `P`. Tolerance carries `P` along every finite chain of `R`-steps from
`a`, so the premises are jointly satisfiable by some predicate exactly when no such chain reaches
`b`.

The steps of a soritical argument are often pairs that a comparison does not tell apart. Let `φ` be
a strict order, with `φ a b` read as *`a` noticeably exceeds `b`*, and let two things be
*indistinguishable* if neither exceeds the other. If `φ` is a strict weak order, being
indistinguishable is transitive, no chain of indistinguishable things leads from one thing to
another that it exceeds, and the premises are satisfiable. If `φ` is a semiorder that is not a weak
order, as exceeding by more than a margin of error is, some such chain exists, and van Rooij takes
the paradox to arise there. Strict weak orders are exactly the strict orders on which the premises
are satisfiable between any two things of which one exceeds the other.

## Main definitions

* `Sorites`: the premises of a soritical argument.

## Main results

* `exists_sorites_iff`: some predicate satisfies the premises from `a` to `b` exactly when `b` is
  not reachable from `a`.
* `Sorites.reflTransGen`: tolerance along a relation is tolerance along its finite chains.
* `not_sorites_covBy`: no predicate satisfies the premises along succession in a series with
  finitely many members between any two.
* `Sorites.swap`: the contrapositive argument, for the negated predicate along the converse relation
  from `b` to `a`.
* `Sorites.comap`: the premises pull back along a map that sends steps to steps.
* `Monotone.exists_isLowerSet_sorites_iff`: along steps that a monotone map `f` does not tell apart,
  the premises are satisfiable by a downward closed predicate exactly when `f a < f b`.
* `exists_sorites_incompRel_iff`: on a strict weak order, the premises along indistinguishable
  things are satisfiable exactly between distinguishable ones.
* `forall_exists_sorites_incompRel_iff`: a strict order is a strict weak order exactly when those
  premises are satisfiable between any two things of which one exceeds the other.

## Implementation notes

The conclusion of the argument, that `P` holds of everything reached from `a`, is not a field: it
follows from the base case and tolerance (`Sorites.of_reflTransGen`), and with the counterexample it
is the contradiction of the paradox.

## References

* [dinis-jacinto-2025]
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

variable {α : Type*} {P : α → Prop} {R : α → α → Prop} {a b : α}

theorem sorites_swap_iff : Sorites (¬ P ·) (Function.swap R) b a ↔ Sorites P R a b :=
  ⟨fun h ↦ by simpa using h.swap, Sorites.swap⟩

/-- Some predicate satisfies the premises of a soritical argument from `a` to `b` exactly when no
finite chain of steps leads from `a` to `b`. -/
theorem exists_sorites_iff : (∃ P, Sorites P R a b) ↔ ¬ ReflTransGen R a b :=
  ⟨fun ⟨_, h⟩ ↦ h.not_reflTransGen, fun h ↦ ⟨ReflTransGen R a, .refl, fun _ _ ↦ .tail, h⟩⟩

/-- The premises of a soritical argument from one member of a series to a later one, along
succession in the series, are inconsistent when only finitely many members lie between any two. -/
theorem not_sorites_covBy [PartialOrder α] [LocallyFiniteOrder α] (hab : a ≤ b) :
    ¬ Sorites P (· ⋖ ·) a b :=
  fun h ↦ h.not_reflTransGen (le_iff_reflTransGen_covBy.1 hab)

end Relation

/-! ### Steps that a monotone map does not tell apart -/

/-- Along steps between things of the same value under a monotone map `f` into a linear order, some
downward closed predicate satisfies the premises of a soritical argument from `a` to `b` exactly
when `f a < f b`. -/
theorem Monotone.exists_isLowerSet_sorites_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) {a b : α} :
    (∃ P : α → Prop, IsLowerSet {x | P x} ∧ Sorites P (f · = f ·) a b) ↔ f a < f b := by
  refine ⟨fun ⟨P, hP, h⟩ ↦ lt_of_not_ge fun hba ↦ ?_, fun h ↦ ⟨(f · ≤ f a),
    fun _ _ hyx hx ↦ (hf hyx).trans hx, le_rfl, fun _ _ hx hxy ↦ hxy ▸ hx, h.not_ge⟩⟩
  rcases le_total b a with hle | hle
  · exact h.counter (hP hle h.base)
  · exact h.counter (h.tolerance h.base ((hf hle).antisymm hba))

/-! ### Steps between indistinguishable things -/

section IncompRel

variable {α : Type*} {φ : α → α → Prop} {a b : α}

/-- On a strict weak order, some predicate satisfies the premises of a soritical argument along
indistinguishable things exactly when its base case and its counterexample are distinguishable. -/
theorem exists_sorites_incompRel_iff [IsStrictWeakOrder α φ] :
    (∃ P, Sorites P (IncompRel φ) a b) ↔ ¬ IncompRel φ a b :=
  ⟨fun ⟨_, h⟩ hab ↦ h.counter (h.tolerance h.base hab), fun h ↦
    ⟨IncompRel φ a, .rfl, fun _ _ ↦ IsStrictWeakOrder.incomp_trans _ _ _, h⟩⟩

/-- A strict order is a strict weak order exactly when, between any two things of which one exceeds
the other, some predicate satisfies the premises of a soritical argument along indistinguishable
things. -/
theorem forall_exists_sorites_incompRel_iff [IsStrictOrder α φ] :
    (∀ a b, φ a b → ∃ P, Sorites P (IncompRel φ) a b) ↔ IsStrictWeakOrder α φ := by
  refine ⟨fun h ↦ ⟨fun a b c hab hbc ↦ ?_⟩, fun _ a b hab ↦
    exists_sorites_incompRel_iff.2 fun h ↦ h.1 hab⟩
  have hchain {x y z : α} (hxy : IncompRel φ x y) (hyz : IncompRel φ y z) : ¬ φ x z := fun hxz ↦
    exists_sorites_iff.1 (h x z hxz) ((ReflTransGen.single hxy).tail hyz)
  exact ⟨hchain hab hbc, hchain (.symm hbc) (.symm hab)⟩

end IncompRel
