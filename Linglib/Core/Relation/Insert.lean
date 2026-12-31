/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellFounded

/-!
# Sets built by insertion under a precedence relation

Let `r b c` mean that `b` must be in a set before `c` can be inserted. If `r` has no infinite
ascending chain, the finite sets reached from the empty set by such insertions are the finite sets
closed under `r`, those that contain every `b` with `r b c` for each of their members `c`. These are
the feasible sets of a poset antimatroid when `r` is a strict order.

## Main statements

* `Relation.reflTransGen_insert_iff`: the sets reached by insertion are the closed ones.
-/

public section

namespace Relation

variable {α : Type*} {r : α → α → Prop} {s : Set α}

theorem reflTransGen_insert_iff (hr : WellFounded (Function.swap r)) (hs : s.Finite) :
    ReflTransGen (fun s t ↦ ∃ c, (∀ b, r b c → b ∈ s) ∧ insert c s = t) ∅ s ↔
      ∀ c ∈ s, ∀ b, r b c → b ∈ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · clear hs
    induction h with
    | refl => simp
    | tail _ h ih =>
      obtain ⟨c, hc, rfl⟩ := h
      rintro d (rfl | hd) b hb
      · exact .inr (hc b hb)
      · exact .inr (ih d hd b hb)
  · induction hn : s.ncard generalizing s with
    | zero => exact (Set.ncard_eq_zero hs).1 hn ▸ .refl
    | succ n ih =>
      obtain ⟨m, hm, hmin⟩ := hr.has_min s (Set.nonempty_of_ncard_ne_zero (by omega))
      refine .tail (ih (s := s \ {m}) hs.sdiff (fun c hc b hb ↦ ⟨h c hc.1 b hb, ?_⟩) ?_)
        ⟨m, fun b hb ↦ ⟨h m hm b hb, ?_⟩, Set.insert_sdiff_self_of_mem hm⟩
      · rintro rfl
        exact hmin c hc.1 hb
      · rw [Set.ncard_sdiff_singleton_of_mem hm, hn, Nat.add_sub_cancel]
      · rintro rfl
        exact hmin _ hm hb

end Relation
