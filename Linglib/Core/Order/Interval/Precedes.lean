/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Ordering.Lemmas
public import Mathlib.Order.Comparable
public import Linglib.Core.Order.Interval.Basic
public import Linglib.Core.Order.IntervalOrder.Basic

/-!
# Precedence of intervals

A nonempty interval `i` precedes `j` when `i` ends strictly before `j` starts. Precedence is a
strict order on the intervals of any preorder and an interval order on those of a linear order.

Two intervals overlap when neither precedes the other, which is mathlib's `IncompRel Precedes`,
and the position of one interval relative to another, before it, after it, or overlapping it, is
`cmpUsing Precedes`. Precedence passes to subintervals and incomparability to larger intervals.
In a linear order two intervals are incomparable exactly when they share a point.

## Main definitions

* `NonemptyInterval.Precedes`: precedence of nonempty intervals.

## Main results

* `NonemptyInterval.isIntervalOrder_precedes`: precedence of intervals in a linear order is an
  interval order.
* `NonemptyInterval.incompRel_precedes_iff_not_disjoint`: intervals of a linear order are
  incomparable in precedence exactly when they share a point.

## Implementation notes

Overlap and position have no definitions of their own. `IncompRel Precedes` brings reflexivity,
symmetry, and decidability from mathlib, and `cmpUsing Precedes` brings `cmpUsing_eq_lt`,
`cmpUsing_eq_gt` and `cmpUsing_eq_eq`, whose right-hand side is `IncompRel Precedes` unfolded.
Incomparability is the weakest of three notions that agree on a linear order: sharing a point
implies `i.fst ≤ j.snd ∧ j.fst ≤ i.snd`, which implies incomparability, in any preorder.

## References

* [fishburn-1970]
-/

@[expose] public section

namespace NonemptyInterval

/-! ### Precedence of intervals -/

section Preorder

variable {α : Type*} [Preorder α] {i i' j j' : NonemptyInterval α}

/-- `i` precedes `j` when `i` ends strictly before `j` starts. -/
def Precedes (i j : NonemptyInterval α) : Prop :=
  i.snd < j.fst

instance [DecidableLT α] : DecidableRel (Precedes (α := α)) := fun i j ↦
  inferInstanceAs (Decidable (i.snd < j.fst))

instance : IsStrictOrder (NonemptyInterval α) Precedes where
  irrefl i h := h.not_ge i.fst_le_snd
  trans _ j _ hij hjk := (hij.trans_le j.fst_le_snd).trans hjk

@[simp] theorem precedes_pure {a b : α} : (pure a).Precedes (pure b) ↔ a < b :=
  .rfl

/-- Precedence passes to subintervals. -/
theorem Precedes.mono (hi : i ≤ i') (hj : j ≤ j') (h : i'.Precedes j') : i.Precedes j :=
  ((le_def.1 hi).2.trans_lt h).trans_le (le_def.1 hj).1

theorem Precedes.mono_left (hi : i ≤ i') (h : i'.Precedes j) : i.Precedes j :=
  h.mono hi le_rfl

theorem Precedes.mono_right (hj : j ≤ j') (h : i.Precedes j') : i.Precedes j :=
  h.mono le_rfl hj

/-- Incomparability in precedence passes to larger intervals. -/
theorem incompRel_precedes_mono (hi : i ≤ i') (hj : j ≤ j') (h : IncompRel Precedes i j) :
    IncompRel Precedes i' j' :=
  ⟨fun hp ↦ h.1 (hp.mono hi hj), fun hp ↦ h.2 (hp.mono hj hi)⟩

theorem incompRel_precedes_mono_left (hi : i ≤ i') (h : IncompRel Precedes i j) :
    IncompRel Precedes i' j :=
  incompRel_precedes_mono hi le_rfl h

/-- An interval neither precedes nor follows an interval containing it. -/
theorem incompRel_precedes_of_le (h : i ≤ j) : IncompRel Precedes i j :=
  incompRel_precedes_mono le_rfl h .rfl

/-- Intervals whose ends each reach the other's start are incomparable in precedence. -/
theorem incompRel_precedes_of_le_of_le (h₁ : i.fst ≤ j.snd) (h₂ : j.fst ≤ i.snd) :
    IncompRel Precedes i j :=
  ⟨h₂.not_gt, h₁.not_gt⟩

/-- An interval containing `i` stands to `j` where `i` does, or overlaps it. -/
theorem cmpUsing_precedes_eq_or_eq_eq_of_le [DecidableLT α] (hle : i ≤ i') :
    cmpUsing Precedes i' j = cmpUsing Precedes i j ∨ cmpUsing Precedes i' j = .eq := by
  cases h : cmpUsing Precedes i' j with
  | lt => exact .inl ((cmpUsing_eq_lt i j).mpr (((cmpUsing_eq_lt i' j).mp h).mono_left hle)).symm
  | eq => exact .inr rfl
  | gt => exact .inl ((cmpUsing_eq_gt i j).2 (((cmpUsing_eq_gt i' j).1 h).mono_right hle)).symm

end Preorder

section LinearOrder

variable {α : Type*} [LinearOrder α] {i j : NonemptyInterval α}

/-- Precedence of intervals in a linear order is an interval order. -/
instance isIntervalOrder_precedes : IsIntervalOrder (NonemptyInterval α) Precedes where
  irrefl := Std.Irrefl.irrefl
  two_plus_two a b c d hab hcd := by
    rcases lt_or_ge a.snd d.fst with h | h
    exacts [.inl h, .inr ((hcd.trans_le h).trans hab)]

theorem incompRel_precedes_iff : IncompRel Precedes i j ↔ i.fst ≤ j.snd ∧ j.fst ≤ i.snd := by
  simp only [IncompRel, Precedes, not_lt, and_comm]

/-- Intervals of a linear order are incomparable in precedence exactly when they share a
point. -/
theorem incompRel_precedes_iff_not_disjoint :
    IncompRel Precedes i j ↔ ¬ Disjoint (i : Set α) j := by
  rw [incompRel_precedes_iff, Set.not_disjoint_iff]
  exact ⟨fun h ↦ ⟨max i.fst j.fst, ⟨le_max_left .., max_le i.fst_le_snd h.2⟩,
      ⟨le_max_right .., max_le h.1 j.fst_le_snd⟩⟩,
    fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁.1.trans h₂.2, h₂.1.trans h₁.2⟩⟩

/-- No part of an interval precedes another exactly when it starts no earlier than the other. -/
theorem forall_le_not_precedes_left_iff : (∀ k ≤ i, ¬ k.Precedes j) ↔ j.fst ≤ i.fst :=
  ⟨fun h ↦ not_lt.1 (h (.pure i.fst) (pure_le_iff.2 i.fst_mem)),
    fun h k hk hlt ↦ (h.trans ((le_def.1 hk).1.trans k.fst_le_snd)).not_gt hlt⟩

/-- No part of an interval follows another exactly when it ends no later than the other. -/
theorem forall_le_not_precedes_right_iff : (∀ k ≤ i, ¬ j.Precedes k) ↔ i.snd ≤ j.snd :=
  ⟨fun h ↦ not_lt.1 (h (.pure i.snd) (pure_le_iff.2 i.snd_mem)),
    fun h k hk hlt ↦ ((k.fst_le_snd.trans (le_def.1 hk).2).trans h).not_gt hlt⟩

@[simp] theorem cmpUsing_precedes_pure (a b : α) :
    cmpUsing Precedes (pure a) (pure b) = compare a b :=
  cmp_eq_compare a b

end LinearOrder

end NonemptyInterval
