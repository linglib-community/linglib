/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.UpperLower.Basic
public import Linglib.Core.Algebra.Group.ReflTransGen
public import Linglib.Semantics.Degree.Marginality.Constructions
public import Linglib.Semantics.Degree.Sorites

/-!
# Soritical arguments on marginal scales

On a marginal scale, largely smaller than is a strict weak order whose indistinguishable degrees
are those that differ at most marginally. The premises of a soritical argument along at most
marginal differences are therefore satisfiable by some predicate exactly between degrees that
do not differ at most marginally. A predicate closed downwards, as one true of the degrees below a
standard is, satisfies them exactly when `a` is largely smaller than `b`.

When the steps add a fixed positive amount `d` in a linearly ordered group, a downward closed
predicate is tolerant along them exactly when it is tolerant along the at most marginal
differences of the scale of the archimedean class of `d`. The premises are then satisfiable
exactly when `a < b` and `d` is negligible against `b - a`, the class of `d` lying above that of
`b - a`, which never happens in an archimedean group.

## Main results

* `MarginalScale.exists_sorites_iff_not_atMostMarginal`: some predicate satisfies the premises
  along at most marginal differences exactly when `a` and `b` do not differ at most marginally.
* `MarginalScale.exists_isLowerSet_sorites_iff`: a downward closed predicate does exactly when `a`
  is largely smaller than `b`.
* `sorites_add_iff_sorites_atMostMarginal`: tolerance along steps of `d` is tolerance in the
  scale of the archimedean class of `d`.
* `exists_isLowerSet_sorites_add_iff`, `exists_isUpperSet_sorites_sub_iff`: along steps of `d` in
  an ordered group, a monotone predicate satisfies the premises exactly when `d` is negligible
  against the distance from `a` to `b`.
* `not_sorites_add_of_archimedean`: no downward closed predicate does in an archimedean group.

## References

* [dinis-jacinto-2025]
* [itzhaki-2021]
-/

@[expose] public section

open Relation

/-! ### Marginal scales -/

namespace MarginalScale

variable {α : Type*} [LinearOrder α] {ml : MarginalScale α} {a b S : α}

/-- Some predicate satisfies the premises of a soritical argument along at most marginal
differences exactly when the base case and the counterexample do not differ at most marginally. -/
theorem exists_sorites_iff_not_atMostMarginal :
    (∃ P, Sorites P ml.AtMostMarginal a b) ↔ ¬ ml.AtMostMarginal a b := by
  have h : ml.AtMostMarginal = IncompRel ml.LargelyLT :=
    funext₂ fun _ _ ↦ propext atMostMarginal_iff_incompRel
  rw [h, exists_sorites_incompRel_iff]

/-- Lying no further than the block of a standard is tolerant along at most marginal
differences. -/
theorem sorites_toBlock_le (ha : ml.toBlock a ≤ ml.toBlock S) (hb : ml.LargelyLT S b) :
    Sorites (fun x ↦ ml.toBlock x ≤ ml.toBlock S) ml.AtMostMarginal a b :=
  ⟨ha, fun _ _ hx hxy ↦ toBlock_eq_toBlock.2 hxy ▸ hx, (toBlock_lt_toBlock.2 hb).not_ge⟩

/-- A downward closed predicate satisfies the premises of a soritical argument from `a` to `b`
along at most marginal differences exactly when `a` is largely smaller than `b`. -/
theorem exists_isLowerSet_sorites_iff :
    (∃ P : α → Prop, IsLowerSet {x | P x} ∧ Sorites P ml.AtMostMarginal a b) ↔
      ml.LargelyLT a b :=
  ⟨fun ⟨_, hP, h⟩ ↦ largelyLT_iff_lt_and_not_atMostMarginal.2
      ⟨lt_of_not_ge fun hba ↦ h.counter (hP hba h.base),
        fun hab ↦ h.counter (h.tolerance h.base hab)⟩,
    fun h ↦ ⟨fun x ↦ ml.toBlock x ≤ ml.toBlock a,
      (IsLowerSet.Iic (ml.toBlock a)).preimage ml.toBlock_mono,
      sorites_toBlock_le le_rfl h⟩⟩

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

/-- Along steps of `d > 0`, a downward closed predicate satisfies the premises of a soritical
argument from `a` to `b` exactly when `a < b` and `d` is negligible against `b - a`. -/
theorem exists_isLowerSet_sorites_add_iff (hd : 0 < d) :
    (∃ P : M → Prop, IsLowerSet {x | P x} ∧ Sorites P (fun x y ↦ y = x + d) a b) ↔
      a < b ∧ mk (b - a) < mk d := by
  rw [← ofArchimedeanClass_largelyLT_iff, ← exists_isLowerSet_sorites_iff]
  exact exists_congr fun P ↦ and_congr_right (sorites_add_iff_sorites_atMostMarginal hd)

/-- Along steps of `-d < 0`, an upward closed predicate satisfies the premises of a soritical
argument from `a` to `b` exactly when `b < a` and `d` is negligible against `a - b`. -/
theorem exists_isUpperSet_sorites_sub_iff (hd : 0 < d) :
    (∃ P : M → Prop, IsUpperSet {x | P x} ∧ Sorites P (fun x y ↦ y = x - d) a b) ↔
      b < a ∧ mk (a - b) < mk d := by
  have hsw : Function.swap (fun x y : M ↦ y = x - d) = fun x y ↦ y = x + d := by
    ext x y
    exact eq_sub_iff_add_eq.trans eq_comm
  rw [← exists_isLowerSet_sorites_add_iff hd]
  refine ⟨fun ⟨P, hP, h⟩ ↦ ⟨(¬ P ·), fun x y hyx hx hy ↦ hx (hP hyx hy), hsw ▸ h.swap⟩,
    fun ⟨P, hP, h⟩ ↦ ⟨(¬ P ·), fun x y hxy hx hy ↦ hx (hP hxy hy), ?_⟩⟩
  rw [← hsw] at h
  convert h.swap using 1

/-- In an archimedean group no downward closed predicate satisfies the premises of a soritical
argument along steps of a positive amount. -/
theorem not_sorites_add_of_archimedean [Archimedean M] {P : M → Prop} (hd : 0 < d)
    (hP : IsLowerSet {x | P x}) : ¬ Sorites P (fun x y ↦ y = x + d) a b := fun h ↦
  not_ofArchimedeanClass_largelyLT hd.ne' <| exists_isLowerSet_sorites_iff.1
    ⟨P, hP, (sorites_add_iff_sorites_atMostMarginal hd hP).1 h⟩

end OrderedGroup
