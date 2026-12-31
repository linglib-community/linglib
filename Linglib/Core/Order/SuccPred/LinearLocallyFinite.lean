/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Locally finite linear orders and their covering relations

A locally finite linear order embeds in the integers, by numbering its elements from a base point.
Mathlib shows that in a locally finite partial order `a ≤ b` exactly when a finite chain of covering
steps leads from `a` to `b`. Here only the interval from `a` to `b` is assumed finite, and in a
linear order such a chain exists exactly when that interval is finite.

## Main results

* `nonempty_orderEmbedding_int`: a locally finite linear order embeds in `ℤ`.
* `Set.Finite.reflTransGen_covBy`: a finite interval of a partial order is crossed by a finite chain
  of covering steps.
* `Set.finite_Icc_iff_reflTransGen_covBy`: in a linear order, an interval is finite exactly when a
  finite chain of covering steps crosses it.

`[UPSTREAM]` candidate for `Mathlib/Order/SuccPred/LinearLocallyFinite.lean` and
`Mathlib/Order/Interval/Finset/Basic.lean`.
-/

public section

open Relation Set

/-- A locally finite linear order embeds in the integers. -/
theorem nonempty_orderEmbedding_int (ι : Type*) [LinearOrder ι] [LocallyFiniteOrder ι] :
    Nonempty (ι ↪o ℤ) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨OrderEmbedding.ofIsEmpty⟩
  | inr hι =>
    let := LinearLocallyFiniteOrder.succOrder ι
    let := LinearLocallyFiniteOrder.predOrder ι
    exact ⟨OrderEmbedding.ofStrictMono (toZ hι.some) toZ_strictMono⟩

variable {α : Type*} {a b : α}

theorem Set.Finite.reflTransGen_covBy [PartialOrder α] (h : (Icc a b).Finite) (hab : a ≤ b) :
    ReflTransGen (· ⋖ ·) a b := by
  have := h.to_subtype
  let := LocallyFiniteOrder.ofFiniteIcc fun x y : Icc a b ↦ (Icc x y).toFinite
  have hr : (range (OrderEmbedding.subtype (· ∈ Icc a b))).OrdConnected := by
    simpa [Icc] using ordConnected_Icc (a := a) (b := b)
  exact (le_iff_reflTransGen_covBy (x := (⟨a, left_mem_Icc.2 hab⟩ : Icc a b))
    (y := ⟨b, right_mem_Icc.2 hab⟩).1 hab).lift Subtype.val fun _ _ ↦ (hr.apply_covBy_apply_iff _).2

/-- In a linear order, the interval from `a` to `b` is finite exactly when a finite chain of
covering steps leads from `a` to `b`. -/
theorem Set.finite_Icc_iff_reflTransGen_covBy [LinearOrder α] (hab : a ≤ b) :
    (Icc a b).Finite ↔ ReflTransGen (· ⋖ ·) a b := by
  refine ⟨fun h ↦ h.reflTransGen_covBy hab, fun h ↦ ?_⟩
  clear hab
  induction h with
  | refl => simp
  | tail _ h ih => exact (ih.union (h.Icc_eq ▸ toFinite _)).subset Icc_subset_Icc_union_Icc
