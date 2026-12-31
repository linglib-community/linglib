/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Cover
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Order.UpperLower.Basic

/-!
# Covers

In a linear order the greatest element strictly below `b` is the one `b` covers, and a lower set has
greatest element `a` exactly when it contains `a` and not the element covering it. When `>` is
well-founded, an order with a non-maximal element has one whose strict successors are all maximal.
An interval of a linear order is finite exactly when a finite chain of covering steps crosses it.

## Main definitions

* `IsBranching`: an element that at least two elements cover.

## Main results

* `isGreatest_Iio_iff_covBy`: the greatest element strictly below `b` is the one that `b` covers.
* `IsLowerSet.isGreatest_iff_of_covBy`: the greatest element of a lower set, by covering.
* `exists_not_isMax_and_forall_gt_isMax`: a non-maximal element all of whose strict successors are
  maximal.
* `Set.finite_Icc_iff_reflTransGen_covBy`: finite intervals of a linear order, by chains of covering
  steps.

`[UPSTREAM]` candidate for `Mathlib/Order/Cover.lean` and `Mathlib/Order/Interval/Finset/Basic.lean`.
-/

public section

variable {α : Type*}

section LinearOrder

variable [LinearOrder α] {s : Set α} {a b : α}

/-- The greatest element strictly below `b` is the one that `b` covers. -/
theorem isGreatest_Iio_iff_covBy : IsGreatest (Set.Iio b) a ↔ a ⋖ b :=
  ⟨fun h ↦ ⟨h.1, fun _ hac hcb ↦ hac.not_ge (h.2 hcb)⟩, fun h ↦ ⟨h.lt, fun _ hc ↦ h.le_of_lt hc⟩⟩

/-- The least element strictly above `a` is the one that covers `a`. -/
theorem isLeast_Ioi_iff_covBy : IsLeast (Set.Ioi a) b ↔ a ⋖ b :=
  ⟨fun h ↦ ⟨h.1, fun _ hac hcb ↦ hcb.not_ge (h.2 hac)⟩, fun h ↦ ⟨h.lt, fun _ hc ↦ h.ge_of_gt hc⟩⟩

/-- A lower set has greatest element `a` exactly when it contains `a` and not the element
covering `a`. -/
theorem IsLowerSet.isGreatest_iff_of_covBy (hs : IsLowerSet s) (h : a ⋖ b) :
    IsGreatest s a ↔ a ∈ s ∧ b ∉ s :=
  ⟨fun hg ↦ ⟨hg.1, fun hb ↦ h.lt.not_ge (hg.2 hb)⟩,
    fun ⟨ha, hb⟩ ↦ ⟨ha, fun _ hc ↦ not_lt.1 fun hac ↦ hb (hs (h.ge_of_gt hac) hc)⟩⟩

end LinearOrder

/-- Two distinct elements covering the same element are incomparable. -/
theorem CovBy.not_le_of_ne [PartialOrder α] {a b c : α} (hab : a ⋖ b) (hac : a ⋖ c)
    (hbc : b ≠ c) : ¬ b ≤ c :=
  fun h ↦ hbc ((hac.eq_or_eq hab.le h).resolve_left hab.ne')

/-- When `>` is well-founded, as on a finite order, an order with a non-maximal element has one
all of whose strict successors are maximal. -/
theorem exists_not_isMax_and_forall_gt_isMax [Preorder α] [WellFoundedGT α] {a : α}
    (ha : ¬ IsMax a) : ∃ b : α, ¬ IsMax b ∧ ∀ c, b < c → IsMax c :=
  let ⟨b, hb, hmax⟩ := (wellFounded_gt (α := α)).has_min {b | ¬ IsMax b} ⟨a, ha⟩
  ⟨b, hb, fun c hbc ↦ of_not_not fun hc ↦ hmax c hc hbc⟩

/-- An element is branching when at least two elements cover it. -/
@[expose] def IsBranching [Preorder α] (a : α) : Prop := {b | a ⋖ b}.Nontrivial

section Interval

open Relation Set

theorem Set.Finite.reflTransGen_covBy [PartialOrder α] {a b : α} (h : (Icc a b).Finite)
    (hab : a ≤ b) : ReflTransGen (· ⋖ ·) a b := by
  have := h.to_subtype
  let := LocallyFiniteOrder.ofFiniteIcc fun x y : Icc a b ↦ (Icc x y).toFinite
  have hr : (range (OrderEmbedding.subtype (· ∈ Icc a b))).OrdConnected := by
    simpa [Icc] using ordConnected_Icc (a := a) (b := b)
  exact (le_iff_reflTransGen_covBy (x := (⟨a, left_mem_Icc.2 hab⟩ : Icc a b))
    (y := ⟨b, right_mem_Icc.2 hab⟩).1 hab).lift Subtype.val fun _ _ ↦ (hr.apply_covBy_apply_iff _).2

/-- In a linear order, the interval from `a` to `b` is finite exactly when a finite chain of
covering steps leads from `a` to `b`. -/
theorem Set.finite_Icc_iff_reflTransGen_covBy [LinearOrder α] {a b : α} (hab : a ≤ b) :
    (Icc a b).Finite ↔ ReflTransGen (· ⋖ ·) a b := by
  refine ⟨fun h ↦ h.reflTransGen_covBy hab, fun h ↦ ?_⟩
  clear hab
  induction h with
  | refl => simp
  | tail _ h ih => exact (ih.union (h.Icc_eq ▸ toFinite _)).subset Icc_subset_Icc_union_Icc

end Interval
