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
of them: with the conjunct at an edge of the coordination, the first or the last, or with all the
conjuncts, whose values are then resolved. The conjunct nearest a target is the one at the edge
facing it, the first when the target precedes the conjuncts and the last when it follows them. A
head that checks its selectional features against coordinated arguments accesses its conjuncts in
the same ways.

Each of these ways takes the conjuncts it accesses out of the list of conjuncts by their position
alone. The conjuncts taken stand together in the coordination, taking them commutes with any
reading of the conjuncts, and different ways take different conjuncts of some coordination.

## Main definitions

* `Agreement.Conjuncts`: the conjuncts a target agrees with, the one at an edge or all of them.
* `Agreement.Conjuncts.first`: the first conjunct.
* `Agreement.Conjuncts.nearest`: the conjunct nearest a target on a given side of the conjuncts.
* `Agreement.Conjuncts.take`: the conjuncts taken out of a list of conjuncts.

## Main statements

* `Agreement.Conjuncts.take_infix`: the conjuncts taken stand together.
* `Agreement.Conjuncts.map_take`: taking conjuncts commutes with reading them.
* `Agreement.Conjuncts.take_injective`: different ways take different conjuncts.

## Implementation notes

* The side of the conjuncts the target is on is a `HeadDirection`, the target counting as the
  head, so a verb before its conjoined subject is head-initial.
* The type says which conjuncts a target accesses, not how its values are computed from theirs:
  agreement with one conjunct takes that conjunct's values, agreement with all resolves them.
* The first conjunct is first in linear order; whether an analysis picks it for its position or
  as the structurally highest conjunct is left to the analysis.
* The options reported are not closed under mirror image. Agreement with the first conjunct is
  reported from either side of the coordination, agreement with the last only from after it,
  where the last is the nearest; a target before the coordination agreeing with its last
  conjunct is not among the options reported, and is produced and accepted less often than its
  mirror image where the two are tested. A study states which options it admits.

## References

* [corbett-2006]
* [corbett-2000]
* [corbett-1991]
* [bruening-alkhalaf-2020]
* [willer-gold-etal-2018]
-/

@[expose] public section

namespace Agreement

/-- The conjuncts of a coordination that a target agrees with: the conjunct at an edge, the
first or the last, or all of them. -/
inductive Conjuncts where
  /-- The conjunct at the edge `e` of the coordination. -/
  | single (e : Edge)
  /-- All conjuncts, whose values are resolved. -/
  | all
  deriving DecidableEq, Fintype, Repr

namespace Conjuncts

variable {α β : Type*} {a : Conjuncts} {d : HeadDirection} {e : Edge} {cs : List α}

/-- The first conjunct. -/
def first : Conjuncts := single .left

/-- The conjunct nearest a target on side `d` of the conjuncts. -/
def nearest (d : HeadDirection) : Conjuncts := single d.headEdge

/-- A target before the conjuncts is nearest the first. -/
@[simp] theorem nearest_headInitial : nearest .headInitial = first := rfl

/-! ### Taking the conjuncts -/

/-- `a.take cs` lists the conjuncts `a` picks out of the conjuncts `cs`, given in linear order:
those whose features a target accesses. -/
def take : Conjuncts → List α → List α
  | single e, cs => e.takeAt 1 cs
  | all, cs => cs

@[simp] theorem take_single : (single e).take cs = e.takeAt 1 cs := rfl

@[simp] theorem take_all : all.take cs = cs := rfl

@[simp] theorem take_first : first.take cs = cs.take 1 := rfl

@[simp] theorem take_nearest : (nearest d).take cs = d.headEdge.takeAt 1 cs := rfl

/-- The conjuncts taken stand together in the coordination. -/
theorem take_infix (a : Conjuncts) (cs : List α) : a.take cs <:+: cs := by
  cases a
  exacts [Edge.takeAt_infix .., List.infix_rfl]

/-- The conjuncts are taken by their position, so taking them commutes with reading each
conjunct through `f`. -/
@[simp] theorem map_take {f : α → β} : (a.take cs).map f = a.take (cs.map f) := by
  cases a
  exacts [(Edge.takeAt_map ..).symm, rfl]

/-- Different ways of taking conjuncts take different conjuncts of some coordination. -/
theorem take_injective [Nontrivial α] :
    Function.Injective (take : Conjuncts → List α → List α) := fun a b h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have := congrFun h [x, y]
  rcases a with (_ | _) | _ <;> rcases b with (_ | _) | _ <;> simp_all [List.rtake]

end Conjuncts

end Agreement
