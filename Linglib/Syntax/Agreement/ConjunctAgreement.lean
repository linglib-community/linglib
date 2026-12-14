/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.WordOrder.HeadDirection

/-!
# Agreement with conjoined noun phrases

A target whose controller consists of conjoined noun phrases agrees with one of them or with all
of them. The options are agreement with the conjunct at an edge of the coordination and agreement
with all conjuncts, and an option gives the target access to the conjuncts it selects: the first
or the last for agreement at an edge, all of them otherwise. Agreement with the conjunct nearest a
target is agreement at the edge facing it, with the first conjunct when the target precedes the
conjuncts and with the last when it follows them. A head that checks its selectional features
against coordinated arguments has the same options.

The conjuncts an option selects stand together in the coordination and are selected by their
position alone, so that selection commutes with any reading of the conjuncts, and distinct options
select different conjuncts of some coordination.

## Main definitions

* `Agreement.ConjunctAgreement`: agreement with the conjunct at an edge, or with all conjuncts.
* `Agreement.ConjunctAgreement.first`: agreement with the first conjunct.
* `Agreement.ConjunctAgreement.nearest`: agreement with the conjunct nearest a target on a given
  side of the conjuncts.
* `Agreement.ConjunctAgreement.conjuncts`: the conjuncts an option selects.

## Main statements

* `Agreement.ConjunctAgreement.conjuncts_infix`: the conjuncts an option selects stand together.
* `Agreement.ConjunctAgreement.conjuncts_map`: selection commutes with reading the conjuncts.
* `Agreement.ConjunctAgreement.conjuncts_injective`: distinct options select differently.

## Implementation notes

* The side of the conjuncts the target is on is a `HeadDirection`, the target counting as the
  head, so a verb before its conjoined subject is head-initial.
* An option says which conjuncts the target accesses, not how its values are computed from
  theirs: agreement with one conjunct takes that conjunct's values, agreement with all resolves
  them.
* The first conjunct is first in linear order; whether an analysis picks it for its position or
  as the structurally highest conjunct is left to the analysis.
* The options reported are not closed under mirror image. Agreement with the first conjunct is
  reported from either side of the coordination, agreement with the last only from after it,
  where the last is the nearest; a target before the coordination agreeing with its last
  conjunct is not among the options reported, and is produced and accepted less often than its
  mirror image where the two are tested. A study states which options it admits.

## References

* [corbett-2000]
* [corbett-1991]
* [bruening-alkhalaf-2020]
* [willer-gold-etal-2018]
-/

@[expose] public section

namespace Agreement

/-- A target agrees with conjoined noun phrases by agreeing with the conjunct at an edge of the
coordination, the first or the last, or with all of them. -/
inductive ConjunctAgreement where
  /-- Agreement with the conjunct at the edge `e` of the coordination. -/
  | single (e : Edge)
  /-- Agreement with all conjuncts, by resolution. -/
  | all
  deriving DecidableEq, Fintype, Repr

namespace ConjunctAgreement

variable {α β : Type*} {d : HeadDirection} {e : Edge} {cs : List α}

/-- Agreement with the first conjunct. -/
def first : ConjunctAgreement := single .left

/-- Agreement with the conjunct nearest a target on side `d` of the conjuncts. -/
def nearest (d : HeadDirection) : ConjunctAgreement := single d.headEdge

/-- A target before the conjuncts agrees with the nearest conjunct by agreeing with the first. -/
@[simp] theorem nearest_headInitial : nearest .headInitial = first := rfl

/-! ### The conjuncts an option selects -/

/-- `a.conjuncts cs` lists the conjuncts, of the conjuncts `cs` in linear order, whose features a
target accesses when it agrees by the option `a`. -/
def conjuncts : ConjunctAgreement → List α → List α
  | single e, cs => e.takeAt 1 cs
  | all, cs => cs

@[simp] theorem conjuncts_single : (single e).conjuncts cs = e.takeAt 1 cs := rfl

@[simp] theorem conjuncts_all : all.conjuncts cs = cs := rfl

@[simp] theorem conjuncts_first : first.conjuncts cs = cs.take 1 := rfl

@[simp] theorem conjuncts_nearest : (nearest d).conjuncts cs = d.headEdge.takeAt 1 cs := rfl

/-- The conjuncts an option selects stand together in the coordination. -/
theorem conjuncts_infix (a : ConjunctAgreement) (cs : List α) : a.conjuncts cs <:+: cs := by
  cases a
  exacts [Edge.takeAt_infix .., List.infix_rfl]

/-- An option selects conjuncts by their position, so selecting commutes with reading each
conjunct through `f`. -/
theorem conjuncts_map (f : α → β) (a : ConjunctAgreement) (cs : List α) :
    a.conjuncts (cs.map f) = (a.conjuncts cs).map f := by
  cases a
  exacts [Edge.takeAt_map .., rfl]

/-- Distinct options select different conjuncts of some coordination. -/
theorem conjuncts_injective [Nontrivial α] :
    Function.Injective (conjuncts (α := α)) := fun a b h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have := congrFun h [x, y]
  rcases a with (_ | _) | _ <;> rcases b with (_ | _) | _ <;> simp_all [List.rtake]

end ConjunctAgreement

end Agreement
