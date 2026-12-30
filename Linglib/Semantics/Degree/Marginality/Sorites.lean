/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.UpperLower.Basic
public import Linglib.Core.Algebra.Group.ReflTransGen
public import Linglib.Semantics.Degree.Marginality.Constructions
public import Linglib.Semantics.Vagueness.Order

/-!
# Soritical arguments on marginal scales

On a marginal scale, largely smaller than is a strict weak order whose indistinguishable degrees
are those that differ at most marginally. The premises of a soritical argument along at most
marginal differences are therefore satisfiable by some predicate exactly between degrees that
do not differ at most marginally. A predicate closed downwards, as one true of the degrees below a
standard is, satisfies them exactly when `a` is largely smaller than `b`.

When the steps add a fixed positive amount `d` in a linearly ordered group, a downward closed
predicate is tolerant along them exactly when it is tolerant along the at most marginal
differences of the scale of the archimedean class of `d`.

## Main results

* `MarginalScale.exists_sorites_iff_not_atMostMarginal`: some predicate satisfies the premises
  along at most marginal differences exactly when `a` and `b` do not differ at most marginally.
* `MarginalScale.exists_isLowerSet_sorites_iff`: a downward closed predicate does exactly when `a`
  is largely smaller than `b`.
* `sorites_add_iff_sorites_atMostMarginal`: tolerance along steps of `d` is tolerance in the
  scale of the archimedean class of `d`.

## References

* [dinis-jacinto-2025]
-/

@[expose] public section

open Relation

/-! ### Marginal scales -/

namespace MarginalScale

variable {α : Type*} [LinearOrder α] {ml : MarginalScale α} {a b : α}

/-- Some predicate satisfies the premises of a soritical argument along at most marginal
differences exactly when the base case and the counterexample do not differ at most marginally. -/
theorem exists_sorites_iff_not_atMostMarginal :
    (∃ P, Sorites P ml.AtMostMarginal a b) ↔ ¬ ml.AtMostMarginal a b := by
  have h : ml.AtMostMarginal = IncompRel ml.LargelyLT :=
    funext₂ fun _ _ ↦ propext atMostMarginal_iff_incompRel
  rw [h, exists_sorites_incompRel_iff]

/-- A downward closed predicate satisfies the premises of a soritical argument from `a` to `b`
along at most marginal differences exactly when `a` is largely smaller than `b`. -/
theorem exists_isLowerSet_sorites_iff :
    (∃ P : α → Prop, IsLowerSet {x | P x} ∧ Sorites P ml.AtMostMarginal a b) ↔
      ml.LargelyLT a b := by
  simpa only [toBlock_eq_toBlock, toBlock_lt_toBlock] using
    ml.toBlock_mono.exists_isLowerSet_sorites_iff (a := a) (b := b)

end MarginalScale

/-! ### Steps of a fixed amount in an ordered group -/

section OrderedGroup

open ArchimedeanClass MarginalScale

variable {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] {a b d : M}

/-- A downward closed predicate is tolerant along steps of `d > 0` exactly when it is tolerant
along the at most marginal differences of the scale of the archimedean class of `d`. -/
theorem sorites_add_iff_sorites_atMostMarginal {P : M → Prop} (hd : 0 < d)
    (hP : IsLowerSet {x | P x}) : Sorites P (fun x y ↦ y = x + d) a b ↔
      Sorites P (ofArchimedeanClass (mk d)).AtMostMarginal a b := by
  refine ⟨fun h ↦ ⟨h.base, fun x y hx hxy ↦ ?_, h.counter⟩, fun h ↦ h.mono fun x y hxy ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mk_le_mk.1 (ofArchimedeanClass_atMostMarginal_iff.1 hxy)
    rw [abs_of_pos hd] at hn
    exact hP (sub_le_iff_le_add'.1 ((le_abs_self _).trans hn))
      (h.reflTransGen.tolerance hx (reflTransGen_add_iff.2 ⟨n, rfl⟩))
  · rw [ofArchimedeanClass_atMostMarginal_iff, hxy, add_sub_cancel_left]

end OrderedGroup
