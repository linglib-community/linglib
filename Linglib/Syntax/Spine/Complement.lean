/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Spine.Basic
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Data.List.DropRight

/-!
# The complements of the heads of a spine

Where equality of heads is decidable, a head of a spine can be addressed by its value. The height
of a head is the position of its first occurrence. A head divides a spine into its complement, the
spine below its first occurrence, and its shell, the heads above its last.

These operations read a value of the type of heads as one head of the spine. They are meant for
a spine on which no head recurs, as the categories of one extended projection do not.

## Main definitions

* `Spine.height`: the position of the first occurrence of a head.
* `Spine.below`, `Spine.above`: the spine below the first occurrence of a head, its complement,
  and the heads above the last, the shell over it.

## Main results

* `Spine.mem_take_iff`: a head is among the lowest `n` exactly when it is projected below height
  `n`.
* `Spine.below_eq_take_height`: the complement of a head is the truncation at its height.
* `Spine.below_le_below`: the complement of a head is a truncation of the complement of every head
  above it.
* `Spine.notMem_iff_le_below`: a truncation of a spine lacks a head exactly when it is a truncation
  of that head's complement.
* `Spine.mem_below_iff`: on a spine whose heads rise along an asymmetric relation, the complement
  of a head consists of the heads related to it from below.

## References

* [grimshaw-2000]
* [keine-2020]
-/

@[expose] public section

namespace Spine

variable {H : Type*} [DecidableEq H] {s t : Spine H} {c d : H} {l : List H}

/-! ### The height of a head -/

/-- The height of a head, the position of its first occurrence, and the length of the spine for
a head it does not project. -/
def height (s : Spine H) (c : H) : ℕ := s.heads.idxOf c

theorem height_lt_length_iff : s.height c < s.heads.length ↔ c ∈ s := List.idxOf_lt_length_iff

/-- A head is among the lowest `n` exactly when the spine projects it below height `n`. -/
theorem mem_take_iff {n : ℕ} : c ∈ s.take n ↔ c ∈ s ∧ s.height c < n :=
  ⟨fun h ↦ have hc := List.mem_of_mem_take h; ⟨hc, (List.mem_take_iff_idxOf_lt hc).1 h⟩,
    fun ⟨h, h'⟩ ↦ (List.mem_take_iff_idxOf_lt h).2 h'⟩

/-- A truncation projects every head lower than one it projects. -/
theorem mem_take_of_height_lt {n : ℕ} (hc : c ∈ s.take n) (hd : d ∈ s)
    (h : s.height d < s.height c) : d ∈ s.take n :=
  mem_take_iff.2 ⟨hd, h.trans (mem_take_iff.1 hc).2⟩

/-! ### Complements of a head -/

/-- The complement of the first occurrence of `c`, the spine of the heads strictly below it: on the
spine `[a, b, c]` the complement of `c` is `[a, b]`. A spine that does not project `c` is its own
complement. -/
def below (s : Spine H) (c : H) : Spine H := ⟨s.heads.takeWhile (· != c)⟩

@[simp] theorem heads_below (s : Spine H) (c : H) :
    (s.below c).heads = s.heads.takeWhile (· != c) :=
  rfl

/-- The complement of a head is the truncation of the spine at its height. -/
theorem below_eq_take_height (s : Spine H) (c : H) : s.below c = s.take (s.height c) := by
  have h : (fun a : H ↦ !(a != c)) = (· == c) := funext fun a ↦ by simp [bne]
  simp [below, take, height, List.takeWhile_eq_take_findIdx_not, List.idxOf, h]

/-- The heads strictly above the last occurrence of `c`, so that `s.above .C` is the shell over the
CP of `s` and `[]` for a bare CP. -/
def above (s : Spine H) (c : H) : List H := s.heads.rtakeWhile (· != c)

theorem notMem_below_self (s : Spine H) (c : H) : c ∉ s.below c := fun h ↦ by
  simpa using List.mem_takeWhile_imp h

theorem below_le (s : Spine H) (c : H) : s.below c ≤ s := List.takeWhile_prefix _

/-- A truncation of a spine lacks a head exactly when it is a truncation of that head's
complement. -/
theorem notMem_iff_le_below (h : t ≤ s) : c ∉ t ↔ t ≤ s.below c := by
  refine ⟨fun hc ↦ ?_, fun ht hc ↦ s.notMem_below_self c (mem_of_le ht hc)⟩
  obtain ⟨r, hr⟩ := h
  have ht : ∀ x ∈ t.heads, (x != c) = true := fun x hx ↦ bne_iff_ne.2 fun hxc ↦ hc (hxc ▸ hx)
  rw [le_def, heads_below, ← hr, List.takeWhile_append_of_pos ht]
  exact List.prefix_append _ _

/-- A truncation of a spine that projects a head contains the complement of that head. -/
theorem below_le_of_mem (h : t ≤ s) (hc : c ∈ t) : s.below c ≤ t :=
  (List.prefix_or_prefix_of_prefix (s.below_le c) h).resolve_right fun h' ↦
    (notMem_iff_le_below h).2 h' hc

/-- The complement of a head is a truncation of the complement of every head above it. -/
theorem below_le_below (h : c ∈ s.below d) : s.below c ≤ s.below d :=
  below_le_of_mem (s.below_le d) h

/-! ### Spines whose heads are in order -/

/-- On a spine whose heads rise along an asymmetric relation, the complement of a head consists of
the heads of the spine related to it from below. -/
theorem mem_below_iff {r : H → H → Prop} [Std.Asymm r] (hs : s.heads.Pairwise r) (hc : c ∈ s) :
    d ∈ s.below c ↔ d ∈ s ∧ r d c := by
  obtain ⟨l₁, l₂, h, hl⟩ := List.eq_append_cons_of_mem hc
  have hb : (s.below c).heads = l₁ := by
    rw [heads_below, h,
      List.takeWhile_append_of_pos fun x hx ↦ bne_iff_ne.2 fun (e : x = c) ↦ hl (e ▸ hx)]
    simp
  rw [h, List.pairwise_append, List.pairwise_cons] at hs
  simp only [mem_def, hb, h, List.mem_append, List.mem_cons]
  refine ⟨fun hd ↦ ⟨.inl hd, hs.2.2 d hd c List.mem_cons_self⟩, ?_⟩
  rintro ⟨hd | rfl | hd, hr⟩
  · exact hd
  · exact absurd hr (Std.Irrefl.irrefl _)
  · exact absurd hr (Std.Asymm.asymm _ _ (hs.2.1.1 d hd))

/-! ### Shells of a head -/

theorem above_append (s : Spine H) (h : c ∉ l) : (s.append l).above c = s.above c ++ l := by
  induction l using List.reverseRecOn with
  | nil => simp [above]
  | append_singleton l x ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at h
    rw [above, heads_append, ← List.append_assoc,
      List.rtakeWhile_concat_pos (· != c) _ x (bne_iff_ne.2 (Ne.symm h.2)), ← List.append_assoc]
    exact congrArg (· ++ [x]) (ih h.1)

end Spine
