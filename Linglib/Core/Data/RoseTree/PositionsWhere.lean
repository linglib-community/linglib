/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.Vertices
public import Mathlib.Order.Minimal

/-!
# Positions satisfying a predicate

A predicate on trees picks out the positions of a rose tree whose subtree satisfies it, for example
the nodes with a given label or the branching nodes. The topmost of these positions are the minimal
ones under the prefix order, and the bottommost are the maximal ones. For a decidable predicate it
is decidable whether a position is topmost or bottommost.

## Main definitions

* `RoseTree.positionsWhere`: the positions whose subtree satisfies a predicate.

## Main results

* `RoseTree.minimal_mem_positionsWhere_iff`, `RoseTree.maximal_mem_positionsWhere_iff`: the topmost
  and the bottommost positions satisfying a predicate, by a search of finitely many addresses.
-/

@[expose] public section

namespace RoseTree

variable {α : Type*} {P Q : RoseTree α → Prop} {t : RoseTree α} {p : GornAddress}

/-- The positions of `t` whose subtree satisfies `P`. -/
def positionsWhere (P : RoseTree α → Prop) (t : RoseTree α) : Set GornAddress :=
  {p | ∃ s ∈ t[p]?, P s}

theorem mem_positionsWhere : p ∈ positionsWhere P t ↔ ∃ s ∈ t[p]?, P s := Iff.rfl

instance [DecidablePred P] (t : RoseTree α) : DecidablePred (· ∈ positionsWhere P t) := fun _ ↦
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

theorem positionsWhere_subset_validPaths (P : RoseTree α → Prop) (t : RoseTree α) :
    positionsWhere P t ⊆ t.validPaths := by
  rintro p ⟨s, hs, -⟩
  exact (getElem?_eq_some_iff.mp hs).1

theorem positionsWhere_mono (h : ∀ s, P s → Q s) (t : RoseTree α) :
    positionsWhere P t ⊆ positionsWhere Q t :=
  fun _ ⟨s, hs, hP⟩ ↦ ⟨s, hs, h s hP⟩

theorem positionsWhere_or (P Q : RoseTree α → Prop) (t : RoseTree α) :
    positionsWhere (fun s ↦ P s ∨ Q s) t = positionsWhere P t ∪ positionsWhere Q t := by
  ext p
  simp only [positionsWhere, Set.mem_ofPred_eq, Set.mem_union, and_or_left, exists_or]

theorem positionsWhere_and (P Q : RoseTree α → Prop) (t : RoseTree α) :
    positionsWhere (fun s ↦ P s ∧ Q s) t = positionsWhere P t ∩ positionsWhere Q t := by
  ext p
  simp only [positionsWhere, Set.mem_ofPred_eq, Set.mem_inter_iff, Option.mem_def]
  grind

theorem positionsWhere_map {β : Type*} (f : α → β) (P : RoseTree β → Prop) (t : RoseTree α) :
    positionsWhere P (t.map f) = positionsWhere (fun s ↦ P (s.map f)) t := by
  ext p
  simp [positionsWhere, getElem?_map, Option.mem_def]

theorem minimal_mem_positionsWhere_iff :
    Minimal (· ∈ positionsWhere P t) p ↔
      p ∈ positionsWhere P t ∧ ∀ q ∈ p.inits, q ≠ p → q ∉ positionsWhere P t := by
  rw [minimal_iff_forall_lt]
  exact and_congr_right fun _ ↦
    ⟨fun h q hq hne ↦ h (lt_of_le_of_ne (GornAddress.mem_inits.1 hq) hne),
      fun h q hq ↦ h q (GornAddress.mem_inits.2 hq.le) hq.ne⟩

instance [DecidablePred P] : Decidable (Minimal (· ∈ positionsWhere P t) p) :=
  decidable_of_iff _ minimal_mem_positionsWhere_iff.symm

theorem maximal_mem_positionsWhere_iff :
    Maximal (· ∈ positionsWhere P t) p ↔
      p ∈ positionsWhere P t ∧ ∀ q ∈ t.vertices, p < q → q ∉ positionsWhere P t := by
  rw [maximal_iff_forall_gt]
  refine and_congr_right fun _ ↦ ⟨fun h q _ hpq ↦ h hpq, fun h q hpq hq ↦ ?_⟩
  refine h q (mem_vertices.mpr ?_) hpq hq
  obtain ⟨s, hs, -⟩ := hq
  rw [Option.mem_def.mp hs]
  rfl

instance [DecidablePred P] : Decidable (Maximal (· ∈ positionsWhere P t) p) :=
  decidable_of_iff _ maximal_mem_positionsWhere_iff.symm

end RoseTree
