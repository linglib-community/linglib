/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Relation

/-!
# Chains of steps of a fixed amount

`[UPSTREAM]` candidate. In an additive monoid, a chain of steps that each add `d` leads from `a` to
`b` exactly when `b` is `a` plus a multiple of `d`.

## Main results

* `Relation.reflTransGen_of_forall_exists_eq_add`: steps of `d` in the values of an injective map
  lead from one point to another when every intermediate value is attained.
* `Relation.reflTransGen_add_iff`: the points reached from `a` by steps of `d` are the `a + n • d`.
-/

public section

namespace Relation

variable {α M : Type*} [AddMonoid M]

/-- A chain of steps of `d` along a map `s` leads from `a` to `b` when `s` is injective and
every intermediate value `s a + m • d` is the value of something. -/
theorem reflTransGen_of_forall_exists_eq_add {s : α → M} {d : M} {a b : α}
    (hs : Function.Injective s) {n : ℕ} (h : ∀ m < n, ∃ x, s x = s a + m • d)
    (hb : s b = s a + n • d) :
    ReflTransGen (fun x y ↦ s y = s x + d) a b := by
  induction n generalizing b with
  | zero =>
    obtain rfl : b = a := hs (by simpa using hb)
    exact .refl
  | succ n ih =>
    obtain ⟨x, hx⟩ := h n n.lt_succ_self
    exact (ih (fun m hm ↦ h m (Nat.lt_succ_of_lt hm)) hx).tail
      (by rw [hb, hx, succ_nsmul, add_assoc])

theorem reflTransGen_add_iff {a b d : M} :
    ReflTransGen (fun x y ↦ y = x + d) a b ↔ ∃ n : ℕ, b = a + n • d := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦
    reflTransGen_of_forall_exists_eq_add Function.injective_id (fun _ _ ↦ ⟨_, rfl⟩) hn⟩
  induction h with
  | refl => exact ⟨0, by simp⟩
  | tail _ hcd ih =>
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, by rw [hcd, succ_nsmul, add_assoc]⟩

end Relation
