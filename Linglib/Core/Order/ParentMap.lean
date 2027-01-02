/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.SuccPred.Tree
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card

/-!
# Rooted trees given by a parent map

A finite rooted tree can be written down by listing the parent of each element. With the root
counted as its own parent, a map `V → V` arises in this way exactly when iterating it leads from
every element to the root, which takes fewer steps than there are elements. Ancestry is then a
partial order: `a ≤ b` when `a` is reached from `b` by passing to parents. The root is the least
element `⊥`, and the parent of any other element is its predecessor `Order.pred`.

## Main definitions

* `ParentMap`: a rooted tree on `V` given by the parent of each element.
* `ParentMap.Node`: the elements of the tree, ordered by ancestry.

## Main results

* `ParentMap.covBy_iff`: `b` covers `a` when `b` is not the root and `a` is its parent.

## Implementation notes

`ParentMap.Node` is a type synonym, since `V` may carry an order of its own: on `Fin n` the order
of the numbers is not the order of the tree. The order and the covering relation are decidable, so
that statements about a particular tree can be checked by `decide`.
-/

@[expose] public section

/-- A rooted tree on `V`, given by the parent of each element; the root is its own parent. -/
structure ParentMap (V : Type*) [Fintype V] where
  /-- The parent of an element. -/
  parent : V → V
  /-- The root. -/
  root : V
  iterate_eq_root : ∀ v, parent^[Fintype.card V] v = root

namespace ParentMap

variable {V : Type*} [Fintype V] (T : ParentMap V)

/-- The elements of the tree, ordered by ancestry: a type synonym, since `V` may have an order. -/
def Node (_ : ParentMap V) : Type _ := V

instance : CoeSort (ParentMap V) (Type _) := ⟨Node⟩

instance : Fintype T := inferInstanceAs (Fintype V)

instance [DecidableEq V] : DecidableEq T := inferInstanceAs (DecidableEq V)

instance {k : ℕ} [OfNat V k] : OfNat T k := inferInstanceAs (OfNat V k)

/-- The elements of the tree as elements of `V`. -/
def equiv : T ≃ V := Equiv.refl V

/-- The parent map on the elements of the tree. -/
def up : T → T := T.parent

/-- The root as an element of the tree. -/
def top : T := T.root

theorem isParentMap : Function.IsParentMap T.up T.top := .of_iterate_eq _ T.iterate_eq_root

instance : PartialOrder T := T.isParentMap.toPartialOrder

instance : OrderBot T := T.isParentMap.toOrderBot

instance : PredOrder T := T.isParentMap.toPredOrder

instance : IsPredArchimedean T := T.isParentMap.isPredArchimedean

theorem covBy_iff {a b : T} : a ⋖ b ↔ b ≠ ⊥ ∧ T.up b = a :=
  Order.covBy_iff_pred_eq_and_ne_bot.trans and_comm

variable [DecidableEq V]

instance : DecidableLE T := T.isParentMap.decidableLE

instance : DecidableLT T := decidableLTOfDecidableLE

instance : DecidableRel (α := T) (· ⋖ ·) := fun a b ↦
  haveI : Decidable (T.up b = a) := inferInstanceAs (Decidable (_ = _))
  decidable_of_iff' _ T.covBy_iff

instance : DecidableRel (SimpleGraph.hasse T).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

end ParentMap

