/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Range

/-!
# Strings with correspondence indices

Correspondent segments are written with matching subscripted indices: /p₁a₂t₃/ and [p₁a₂t₃],
a coalesced segment bearing the indices of both its sources. Here a segment carries the indices
it bears, and a string indexed by position is the string whose segments each bear the index of
their own position.

## Main definitions

* `Correspondence.Segment`: a segment with the indices it bears.
* `Correspondence.indexed l`: the string `l` indexed by position.

## Implementation notes

A correspondence index is a natural number and has nothing to do with the position of a segment
in its string, except in a string indexed by position.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
-/

@[expose] public section

namespace OptimalityTheory.Correspondence

variable {α : Type*}

/-- A segment with the correspondence indices it bears. -/
structure Segment (α : Type*) where
  seg : α
  indices : List ℕ
  deriving DecidableEq, Repr

/-- The segment `a` bearing the index `k`. -/
def Segment.ofIndex (a : α) (k : ℕ) : Segment α := ⟨a, [k]⟩

@[simp] theorem Segment.seg_ofIndex (a : α) (k : ℕ) : (Segment.ofIndex a k).seg = a := rfl

@[simp] theorem Segment.indices_ofIndex (a : α) (k : ℕ) : (Segment.ofIndex a k).indices = [k] := rfl

/-- The string `l` with each segment indexed by its position. -/
def indexed (l : List α) : List (Segment α) :=
  l.zipIdx.map fun x ↦ .ofIndex x.1 x.2

@[simp] theorem map_seg_indexed (l : List α) : (indexed l).map (·.seg) = l := by
  rw [indexed, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 l]
  rfl

@[simp] theorem length_indexed (l : List α) : (indexed l).length = l.length := by
  simp [indexed]

theorem getElem?_indexed (l : List α) (k : ℕ) :
    (indexed l)[k]? = l[k]?.map (Segment.ofIndex · k) := by
  simp [indexed, Function.comp_def]

@[simp] theorem getElem_indexed (l : List α) (k : ℕ) (h : k < (indexed l).length) :
    (indexed l)[k] = .ofIndex (l[k]'(by simpa using h)) k := by
  simp [indexed]

theorem mem_indexed {l : List α} {x : Segment α} :
    x ∈ indexed l ↔ ∃ k, ∃ h : k < l.length, Segment.ofIndex l[k] k = x := by
  simp [List.mem_iff_getElem]

theorem length_indices_of_mem_indexed {l : List α} {x : Segment α} (h : x ∈ indexed l) :
    x.indices.length = 1 := by
  obtain ⟨_, _, rfl⟩ := mem_indexed.1 h
  rfl

@[simp] theorem flatMap_indices_indexed (l : List α) :
    (indexed l).flatMap (·.indices) = List.range l.length := by
  rw [indexed, List.flatMap_map, List.range_eq_range', ← List.zipIdx_map_snd 0 l]
  exact List.flatMap_singleton' _ ▸ List.flatMap_map .. |>.symm

end OptimalityTheory.Correspondence
