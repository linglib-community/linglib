/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Comparable
public import Mathlib.Order.Cover
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.UpperLower.Basic
public import Linglib.Semantics.Degree.Sorites.Basic

/-!
# Soritical arguments on ordered sets

The steps of a soritical argument may come from an order in several ways. They may go from one
member of a series to the next, and the premises are then jointly satisfiable exactly when
infinitely many members lie between the first and the last. They may join things to which a monotone
map gives the same value. This relation is transitive, and a downward closed predicate satisfies the
premises from `a` to `b` exactly when the value of `a` is below that of `b`.

The steps may also join pairs that a comparison does not tell apart. Let `φ` be a strict order, with
`φ a b` read as *`a` noticeably exceeds `b`*, and let two things be *indistinguishable* if neither
exceeds the other. This relation is reflexive and symmetric, and it is transitive exactly when `φ`
is a strict weak order. If `φ` is a semiorder that is not a weak order, as exceeding by more than a
margin of error is, a chain of indistinguishable things joins two things of which one exceeds the
other, and van Rooij takes the paradox to arise there.

## Main results

* `exists_sorites_covBy_iff`: some predicate satisfies the premises along succession in a series
  exactly when infinitely many members lie between the first and the last.
* `Monotone.exists_isLowerSet_sorites_iff`: along steps that a monotone map `f` does not tell apart,
  the premises are satisfiable by a downward closed predicate exactly when `f a < f b`.
* `exists_sorites_incompRel_iff`: on a strict weak order, the premises along indistinguishable
  things are satisfiable exactly between distinguishable ones.
* `forall_exists_sorites_incompRel_iff`: a strict order is a strict weak order exactly when those
  premises are satisfiable between any two things of which one exceeds the other.

## References

* [van-rooij-2011a]
-/

public section

open Relation Set

/-! ### Steps along a series -/

/-- In a series, some predicate satisfies the premises of a soritical argument along succession from
`a` to a later member `b` exactly when infinitely many members lie between them. One such predicate
is being only finitely many members after `a`. -/
theorem exists_sorites_covBy_iff {α : Type*} [LinearOrder α] {a b : α} (hab : a ≤ b) :
    (∃ P, Sorites P (· ⋖ ·) a b) ↔ (Icc a b).Infinite := by
  refine ⟨fun ⟨P, h⟩ hfin ↦ ?_, fun h ↦ ⟨fun x ↦ (Icc a x).Finite, by simp, fun x y hx hxy ↦
    (hx.union (hxy.Icc_eq ▸ toFinite _)).subset Icc_subset_Icc_union_Icc, h⟩⟩
  obtain ⟨m, ⟨hm, hPm⟩, hmax⟩ := (hfin.sep P).exists_maximal ⟨a, left_mem_Icc.2 hab, h.base⟩
  have hmb : m < b := hm.2.lt_of_ne fun he ↦ h.counter (he ▸ hPm)
  obtain ⟨c, hc, hmin⟩ := (hfin.subset (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc_left hm.1))).exists_minimal ⟨b, hmb, le_rfl⟩
  have hmc : m ⋖ c := ⟨hc.1, fun z hz hzc ↦ (hmin ⟨hz, hzc.le.trans hc.2⟩ hzc.le).not_gt hzc⟩
  exact (hmax ⟨⟨hm.1.trans hc.1.le, hc.2⟩, h.tolerance hPm hmc⟩ hc.1.le).not_gt hc.1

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
  have : IsTrans α (IncompRel φ) := ⟨IsStrictWeakOrder.incomp_trans⟩
  exists_sorites_iff_not

/-- A strict order is a strict weak order exactly when, between any two things of which one exceeds
the other, some predicate satisfies the premises of a soritical argument along indistinguishable
things. -/
theorem forall_exists_sorites_incompRel_iff [IsStrictOrder α φ] :
    (∀ a b, φ a b → ∃ P, Sorites P (IncompRel φ) a b) ↔ IsStrictWeakOrder α φ := by
  refine ⟨fun h ↦ ?_, fun _ a b hab ↦ exists_sorites_incompRel_iff.2 fun h ↦ h.1 hab⟩
  have : IsTrans α (IncompRel φ) := forall_exists_sorites_iff_isTrans.1 fun a b hab ↦ by
    by_cases h' : φ a b
    · exact h a b h'
    · obtain ⟨P, hP⟩ := h b a (not_not.1 fun hba ↦ hab ⟨h', hba⟩)
      exact ⟨_, hP.swap.mono fun _ _ ↦ IncompRel.symm⟩
  exact ⟨this.trans⟩

end IncompRel
