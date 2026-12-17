/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.Iterate
public import Mathlib.Order.SuccPred.Archimedean

/-!
# The rooted tree of a parent map

`Mathlib/Order/SuccPred/Tree.lean` represents a rooted tree by its ancestorship order, with the
parent of an element as its predecessor. A finite tree is easier to give by the map `f` that sends
each element to its parent and the root to itself. If iterating `f` leads from every element to the
root, then `a ≤ b ↔ ∃ n, f^[n] b = a` is a partial order with the root as `⊥` and `f` as
`Order.pred`, and the predecessor is archimedean, so that the order is a rooted tree in mathlib's
sense. On a finite type the order is decidable.

## Main definitions

* `Function.IsParentMap f r`: iterating `f` leads from every element to its fixed point `r`.
* `Function.IsParentMap.toPartialOrder`: the ancestorship order of a parent map.

`[UPSTREAM]` candidate for `Mathlib/Order/SuccPred/Tree.lean`.
-/

@[expose] public section

/-- On a finite type, a point reached by iterating a map is reached in fewer steps than the type
has elements. -/
theorem Function.exists_iterate_eq_lt_card {α : Type*} [Fintype α] (f : α → α) {a b : α}
    (h : ∃ n, f^[n] b = a) : ∃ n < Fintype.card α, f^[n] b = a := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  by_contra! hc
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Nat.find h + 1) ↦ f^[i] b) (by simpa using Nat.lt_succ_of_le hc)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hj := j.is_lt
  have hi := Fin.lt_def.1 hlt
  refine Nat.find_min h (m := Nat.find h - j + i) (by omega) ?_
  rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega), Nat.find_spec h]

/-- The map `f` sends each element of a rooted tree to its parent and the root `r` to itself:
`r` is a fixed point, and iterating `f` leads to it from every element. -/
structure Function.IsParentMap {α : Type*} (f : α → α) (r : α) : Prop where
  map_root : f r = r
  exists_iterate_eq : ∀ a, ∃ n, f^[n] a = r

namespace Function.IsParentMap

variable {α : Type*} {f : α → α} {r a b : α}

/-- A map some iterate of which is constant is a parent map. -/
theorem of_iterate_eq (k : ℕ) (h : ∀ a, f^[k] a = r) : IsParentMap f r where
  map_root := calc
    f r = f (f^[k] r) := by rw [h]
    _ = f^[k] (f r) := (iterate_succ_apply' f k r).symm.trans (iterate_succ_apply f k r)
    _ = r := h _
  exists_iterate_eq a := ⟨k, h a⟩

variable (t : IsParentMap f r)
include t

/-- The root is the only element that returns to itself. -/
theorem eq_root_of_iterate_eq {n : ℕ} (hn : n ≠ 0) (h : f^[n] a = a) : a = r := by
  obtain ⟨m, hm⟩ := t.exists_iterate_eq a
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h₁ : f^[(k + 1) * m] a = a := by
    rw [iterate_mul]
    exact iterate_fixed h m
  rw [← h₁, Nat.succ_mul, iterate_add_apply, hm, iterate_fixed t.map_root]

/-- The ancestorship order of a parent map: `a ≤ b` when iterating the map from `b` reaches
`a`. -/
@[reducible] def toPartialOrder : PartialOrder α where
  le a b := ∃ n, f^[n] b = a
  le_refl _ := ⟨0, rfl⟩
  le_trans _ _ _ := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by rw [iterate_add_apply, hn, hm]⟩
  le_antisymm a b := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ by
    obtain rfl | hm0 := Nat.eq_zero_or_pos m
    · exact hm.symm
    · have ha : a = r := t.eq_root_of_iterate_eq (n := m + n) (by omega)
        (by rw [iterate_add_apply, hn, hm])
      rw [ha, ← hn, ha, iterate_fixed t.map_root]

/-- The root is the least element. -/
@[reducible] def toOrderBot : @OrderBot α t.toPartialOrder.toLE :=
  letI := t.toPartialOrder
  { bot := r
    bot_le := t.exists_iterate_eq }

/-- The parent is the predecessor. -/
@[reducible] def toPredOrder : @PredOrder α t.toPartialOrder.toPreorder :=
  letI := t.toPartialOrder
  { pred := f
    pred_le := fun _ ↦ ⟨1, rfl⟩
    min_of_le_pred := fun {a} ⟨n, hn⟩ b _ ↦ by
      rw [t.eq_root_of_iterate_eq (n := n + 1) (by omega) hn]
      exact t.exists_iterate_eq b
    le_pred_of_lt := fun {a b} h ↦ by
      obtain ⟨⟨n, hn⟩, hba⟩ := lt_iff_le_not_ge.1 h
      cases n with
      | zero => exact absurd ⟨0, hn.symm⟩ hba
      | succ n => exact ⟨n, hn⟩ }

theorem isPredArchimedean :
    @IsPredArchimedean α t.toPartialOrder.toPreorder t.toPredOrder :=
  letI := t.toPartialOrder
  letI := t.toPredOrder
  ⟨fun h ↦ h⟩

/-- On a finite type the ancestorship order is decided by walking from an element to the root. -/
@[reducible] def decidableLE [Fintype α] [DecidableEq α] :
    @DecidableLE α t.toPartialOrder.toLE :=
  fun a b ↦ decidable_of_iff (a ∈ List.iterate f b (Fintype.card α))
    ⟨fun h ↦ let ⟨n, _, hn⟩ := List.mem_iterate.1 h; ⟨n, hn.symm⟩,
      fun h ↦ List.mem_iterate.2 <|
        (exists_iterate_eq_lt_card f h).imp fun _ hn ↦ ⟨hn.1, hn.2.symm⟩⟩

end Function.IsParentMap

/-! ### Covering in a rooted tree -/

/-- In an order with a least element and predecessors, the elements covered are the predecessors of
those other than `⊥`. -/
theorem Order.covBy_iff_pred_eq_and_ne_bot {α : Type*} [PartialOrder α] [OrderBot α] [PredOrder α]
    {a b : α} : a ⋖ b ↔ Order.pred b = a ∧ b ≠ ⊥ :=
  ⟨fun h ↦ ⟨h.pred_eq, h.lt.ne_bot⟩, fun ⟨h, hb⟩ ↦ h ▸ Order.pred_covBy_of_not_isMin (by simpa)⟩

theorem Order.pred_covBy_of_ne_bot {α : Type*} [PartialOrder α] [OrderBot α] [PredOrder α] {b : α}
    (hb : b ≠ ⊥) : Order.pred b ⋖ b :=
  covBy_iff_pred_eq_and_ne_bot.2 ⟨rfl, hb⟩
