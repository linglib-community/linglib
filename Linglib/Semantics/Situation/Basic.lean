/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Max
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Situations

A *situation* is a part of a world. Situations are ordered by parthood, and the worlds are the
maximal situations. A *proposition* is a set of situations, true in the situations that belong to
it. It is *persistent* if it is true in every situation of which a situation in which it is true is
part, that is, if it is an upper set.

The classical logical relations between propositions depend only on the worlds in which they are
true. A set of propositions *implies* `q` if `q` is true in every world in which all of them are
true, and is *consistent* if some world makes all of them true.

## Main definitions

* `Situation.worlds`: the maximal situations.
* `Situation.Follows`, `Situation.IsConsistent`, `Situation.IsCompatible`: logical consequence,
  consistency, and compatibility.

## Main results

* `Situation.mem_worlds_coe`: the worlds of the possible states of a state space are the maximal
  possible states.

## Implementation notes

The situations are any preorder, and a persistent proposition is an `IsUpperSet`. That every
situation is part of a world, or of exactly one, is not assumed here; the sum of two situations of a
world is the join of the order where it has one. A state space of truthmaker semantics also has
impossible states. Its possible states form a lower set, and they are the situations. The
propositions that they inexactly verify are the persistent ones.

Whether events are situations is left open. Kratzer takes an event of a kind to be a situation that
exemplifies a proposition, and Ramchand and Svenonius take events to be a sort of their own, whose
members are parts of situations. The event domains of `Semantics/Events/Basic.lean` have no worlds.

## References

* [kratzer-1989]
* [kratzer-2012]
* [elbourne-2005]
* [kratzer-2023]
* [ramchand-svenonius-2014]
-/

@[expose] public section

namespace Situation

open Set

variable {S : Type*} [Preorder S] {A B : Set (Set S)} {p q : Set S} {w : S}

variable (S) in
/-- The worlds, the maximal situations. -/
def worlds : Set S := {s | IsMax s}

@[simp] theorem mem_worlds {s : S} : s ∈ worlds S ↔ IsMax s := Iff.rfl

/-- Where the situations are the possible states of a state space, the worlds are the maximal
possible states. -/
theorem mem_worlds_coe {P : LowerSet S} {w : P} : w ∈ worlds P ↔ Maximal (· ∈ P) (w : S) :=
  ⟨fun h ↦ ⟨w.2, fun s hs hle ↦ h (b := ⟨s, hs⟩) hle⟩, fun h s hle ↦ h.2 s.2 hle⟩

theorem isCofinal_worlds_coe {P : LowerSet S} :
    IsCofinal (worlds P) ↔ ∀ s ∈ P, ∃ w, s ≤ w ∧ Maximal (· ∈ P) w :=
  ⟨fun h s hs ↦ let ⟨w, hw, hle⟩ := h ⟨s, hs⟩; ⟨w, hle, mem_worlds_coe.1 hw⟩,
    fun h s ↦ let ⟨w, hle, hw⟩ := h s s.2; ⟨⟨w, hw.1⟩, mem_worlds_coe.2 hw, hle⟩⟩

/-- `A` logically implies `q` when `q` is true in every world in which all of `A` is. -/
def Follows (A : Set (Set S)) (q : Set S) : Prop := worlds S ∩ ⋂₀ A ⊆ q

/-- `A` is consistent when all of it is true in some world. -/
def IsConsistent (A : Set (Set S)) : Prop := (worlds S ∩ ⋂₀ A).Nonempty

/-- `p` is compatible with `A` when adding it to `A` preserves consistency. -/
def IsCompatible (p : Set S) (A : Set (Set S)) : Prop := IsConsistent (insert p A)

theorem Follows.mono (h : Follows B q) (hBA : B ⊆ A) : Follows A q :=
  (inter_subset_inter_right _ (sInter_subset_sInter hBA)).trans h

theorem isCompatible_iff_not_follows_compl : IsCompatible p A ↔ ¬ Follows A pᶜ := by
  simp only [IsCompatible, IsConsistent, Follows, sInter_insert, not_subset, Set.Nonempty,
    mem_inter_iff, mem_compl_iff, not_not]
  exact ⟨fun ⟨s, hw, hp, hA⟩ ↦ ⟨s, ⟨hw, hA⟩, hp⟩, fun ⟨s, ⟨hw, hA⟩, hp⟩ ↦ ⟨s, hw, hp, hA⟩⟩

end Situation
