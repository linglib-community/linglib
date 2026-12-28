/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.SuccPred.Basic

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

theorem up_iterate (v : T) : T.up^[Fintype.card V] v = T.top := T.iterate_eq_root v

theorem up_top : T.up T.top = T.top := by
  have h := T.up_iterate T.top
  calc T.up T.top = T.up (T.up^[Fintype.card V] T.top) := by rw [h]
    _ = T.up^[Fintype.card V] (T.up T.top) := (Function.Commute.self_iterate T.up _).eq _
    _ = T.top := T.up_iterate _

theorem iterate_of_le {k : ℕ} (hk : Fintype.card V ≤ k) (v : T) : T.up^[k] v = T.top := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply, T.up_iterate, Function.iterate_fixed T.up_top]

theorem eq_top_of_iterate {v : T} {k : ℕ} (h : T.up^[k + 1] v = v) : v = T.top := by
  have h' : T.up^[(k + 1) * Fintype.card V] v = v := by
    rw [Function.iterate_mul, Function.iterate_fixed h]
  exact h'.symm.trans (T.iterate_of_le (Nat.le_mul_of_pos_left _ k.succ_pos) v)

instance : PartialOrder T where
  le a b := ∃ k, T.up^[k] b = a
  le_refl _ := ⟨0, rfl⟩
  le_trans := by
    rintro _ _ c ⟨k, rfl⟩ ⟨m, rfl⟩
    exact ⟨k + m, Function.iterate_add_apply ..⟩
  le_antisymm := by
    rintro _ b ⟨k, rfl⟩ ⟨m, hm⟩
    obtain _ | k := k
    · rfl
    rw [← Function.iterate_add_apply] at hm
    rw [T.eq_top_of_iterate hm, Function.iterate_fixed T.up_top]

theorem le_iff {a b : T} : a ≤ b ↔ ∃ k ∈ Finset.range (Fintype.card V + 1), T.up^[k] b = a := by
  refine ⟨fun ⟨k, h⟩ ↦ ?_, fun ⟨k, _, h⟩ ↦ ⟨k, h⟩⟩
  rcases le_or_gt k (Fintype.card V) with hk | hk
  · exact ⟨k, by simpa [Nat.lt_succ_iff] using hk, h⟩
  · exact ⟨_, by simp, (T.up_iterate b).trans ((T.iterate_of_le hk.le b).symm.trans h)⟩

instance : OrderBot T where
  bot := T.top
  bot_le a := ⟨_, T.up_iterate a⟩

theorem up_lt {a : T} (h : a ≠ ⊥) : T.up a < a :=
  lt_of_le_of_ne ⟨1, rfl⟩ fun e ↦ h (T.eq_top_of_iterate (k := 0) e)

instance : PredOrder T where
  pred := T.up
  pred_le _ := ⟨1, rfl⟩
  min_of_le_pred {a} h := by
    by_contra hm
    exact (T.up_lt fun e ↦ hm (by rw [e]; exact isMin_bot)).not_ge h
  le_pred_of_lt {a b} h := by
    obtain ⟨_ | k, hk⟩ := h.le
    exacts [absurd hk.symm h.ne, ⟨k, hk⟩]

theorem covBy_iff {a b : T} : a ⋖ b ↔ b ≠ ⊥ ∧ T.up b = a :=
  ⟨fun h ↦ ⟨h.lt.ne_bot, h.pred_eq⟩,
    fun ⟨h, e⟩ ↦ e ▸ Order.pred_covBy_of_not_isMin (α := T) (by simpa using h)⟩

variable [DecidableEq V]

instance : DecidableLE T := fun a b ↦
  haveI : DecidablePred fun k ↦ T.up^[k] b = a := fun _ ↦ inferInstanceAs (Decidable (_ = _))
  decidable_of_iff' _ T.le_iff

instance : DecidableRel (α := T) (· ⋖ ·) := fun a b ↦
  haveI : Decidable (T.up b = a) := inferInstanceAs (Decidable (_ = _))
  decidable_of_iff' _ T.covBy_iff

instance : DecidableRel (SimpleGraph.hasse T).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

end ParentMap

