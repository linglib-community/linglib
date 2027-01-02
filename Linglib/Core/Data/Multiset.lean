/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Order.Group.Multiset

/-!
# Sums of multisets with one or two elements

If two multisets add up to one element, or to two, each of them is one of the evident parts.

[UPSTREAM] candidate for `Mathlib/Algebra/Order/Group/Multiset.lean`.
-/

public section

namespace Multiset

variable {α : Type*}

theorem add_eq_singleton {s t : Multiset α} {a : α} (h : s + t = {a}) :
    s = 0 ∧ t = {a} ∨ s = {a} ∧ t = 0 := by
  have hc := congrArg card h
  rw [card_add, card_singleton] at hc
  obtain h0 | h0 : s.card = 0 ∨ t.card = 0 := by omega
  all_goals obtain rfl := card_eq_zero.1 h0; simp_all

theorem add_eq_pair {s t : Multiset α} {a b : α} (h : s + t = {a, b}) :
    s = 0 ∧ t = {a, b} ∨ s = {a, b} ∧ t = 0 ∨ s = {a} ∧ t = {b} ∨ s = {b} ∧ t = {a} := by
  have hc := congrArg card h
  rw [card_add, card_pair] at hc
  obtain h0 | h1 | h0 : s.card = 0 ∨ s.card = 1 ∨ t.card = 0 := by omega
  · obtain rfl := card_eq_zero.1 h0
    exact .inl ⟨rfl, by simpa using h⟩
  · obtain ⟨c, rfl⟩ := card_eq_one.1 h1
    obtain ⟨d, rfl⟩ := card_eq_one.1 (show t.card = 1 by omega)
    rcases cons_eq_cons.1 (show c ::ₘ {d} = a ::ₘ {b} from h) with
      ⟨rfl, hd⟩ | ⟨_, u, h₁, h₂⟩
    · exact .inr (.inr (.inl ⟨rfl, hd⟩))
    · obtain rfl : u = 0 := by simpa using congrArg card h₁
      obtain rfl := singleton_inj.1 h₁
      obtain rfl := singleton_inj.1 h₂
      exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  · obtain rfl := card_eq_zero.1 h0
    exact .inr (.inl ⟨by simpa using h, rfl⟩)

end Multiset
