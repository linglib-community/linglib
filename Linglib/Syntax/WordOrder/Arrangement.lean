/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Cover
import Mathlib.Order.WellFounded
public import Mathlib.Logic.Function.Basic

/-!
# Linear arrangements

A linear arrangement puts the elements of a finite type in order, each element at one of `n`
ranks. The words of a sentence stand in a linear arrangement, as do the constituents of a clause.
Any injection of the elements into a linear order gives one.

## Main definitions

* `WordOrder.Arrangement`: a linear arrangement of a finite type over ranks.
* `Arrangement.Precedes`, `Arrangement.Adjacent`, `Arrangement.mirror`: precedence, adjacency, and
  the reversed arrangement.
* `Arrangement.IsInitial`, `Arrangement.IsFinal`, `Arrangement.IsMedial`: first, last, or neither.
* `Arrangement.ofInjective`: the arrangement by the values of an injection into a linear order.
* `Arrangement.restrict`: the arrangement of some of the elements, in the order they stand in.
* `Arrangement.ofList`: the arrangement of the elements of a duplicate-free list.

## Implementation notes

The rank count is a parameter rather than `Fintype.card α`, so that numerals and `decide` reduce;
the ends are defined by rank for the same reason.

## References

* [kuhlmann-nivre-2006]
-/

@[expose] public section

namespace WordOrder

/-- A linear arrangement of the elements of `α` over `n` ranks, each element sent to its
rank. -/
abbrev Arrangement (α : Type*) (n : ℕ) := α ≃ Fin n

namespace Arrangement

variable {α : Type*} {n : ℕ} (a : Arrangement α n) (x y : α)

/-- `x` precedes `y`. -/
def Precedes : Prop := a x < a y

instance : Decidable (a.Precedes x y) := inferInstanceAs (Decidable (_ < _))

/-- `x` and `y` stand next to each other, one rank covering the other. -/
def Adjacent : Prop := a x ⋖ a y ∨ a y ⋖ a x

/-- The mirror image, every rank reversed. -/
def mirror : Arrangement α n := a.trans Fin.revPerm

/-- `x` stands first. -/
def IsInitial : Prop := (a x : ℕ) = 0

/-- `x` stands last. -/
def IsFinal : Prop := (a x : ℕ) + 1 = n

/-- `x` stands neither first nor last. -/
def IsMedial : Prop := ¬ a.IsInitial x ∧ ¬ a.IsFinal x

instance : Decidable (a.IsInitial x) := inferInstanceAs (Decidable (_ = _))

instance : Decidable (a.IsFinal x) := inferInstanceAs (Decidable (_ = _))

instance : Decidable (a.IsMedial x) := inferInstanceAs (Decidable (_ ∧ _))

variable {a x y}

theorem Precedes.trans {z : α} (h₁ : a.Precedes x y) (h₂ : a.Precedes y z) : a.Precedes x z :=
  lt_trans h₁ h₂

theorem Precedes.asymm (h : a.Precedes x y) : ¬ a.Precedes y x := lt_asymm h

/-! ### The mirror image -/

@[simp] theorem mirror_apply : a.mirror x = (a x).rev := rfl

@[simp] theorem mirror_mirror (a : Arrangement α n) : a.mirror.mirror = a := by
  ext c; simp [mirror]

theorem mirror_involutive : Function.Involutive (mirror (α := α) (n := n)) := mirror_mirror

theorem precedes_mirror : a.mirror.Precedes x y ↔ a.Precedes y x := by
  simp [mirror, Precedes]

/-! ### Adjacency -/

private theorem fin_covBy_iff {i j : Fin n} : i ⋖ j ↔ (i : ℕ) + 1 = j := by
  refine ⟨fun ⟨hlt, h⟩ ↦ ?_, fun h ↦ ⟨Fin.lt_def.2 (by omega), fun c hc hcj ↦ ?_⟩⟩
  · by_contra hne
    have : (i : ℕ) < j := hlt
    exact h (c := ⟨i + 1, by omega⟩) (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp; omega))
  · simp only [Fin.lt_def] at hc hcj
    omega

theorem adjacent_iff_val : a.Adjacent x y ↔ (a x : ℕ) + 1 = a y ∨ (a y : ℕ) + 1 = a x := by
  simp only [Adjacent, fin_covBy_iff]

instance : Decidable (a.Adjacent x y) := decidable_of_iff _ adjacent_iff_val.symm

theorem adjacent_comm : a.Adjacent x y ↔ a.Adjacent y x := or_comm

theorem Adjacent.ne (h : a.Adjacent x y) : x ≠ y := by
  rintro rfl
  simp [adjacent_iff_val] at h

@[simp] theorem adjacent_mirror : a.mirror.Adjacent x y ↔ a.Adjacent x y := by
  have := (a x).isLt
  have := (a y).isLt
  simp only [adjacent_iff_val, mirror_apply, Fin.val_rev]
  omega

/-! ### Ends -/

theorem isInitial_iff_val : a.IsInitial x ↔ (a x : ℕ) = 0 := Iff.rfl

theorem isFinal_iff_val : a.IsFinal x ↔ (a x : ℕ) + 1 = n := Iff.rfl

theorem isInitial_iff : a.IsInitial x ↔ ∀ y, y ≠ x → a.Precedes x y := by
  rw [isInitial_iff_val]
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · have := a.injective.ne hy
    simp only [Precedes, Fin.lt_def, h]
    exact Nat.pos_of_ne_zero fun h0 ↦ this (Fin.ext (h0.trans h.symm))
  · by_contra hx
    have := h (a.symm ⟨0, (a x).pos⟩) fun h0 ↦ hx (by rw [← h0]; simp)
    simp [Precedes, Fin.lt_def] at this

theorem isFinal_iff : a.IsFinal x ↔ ∀ y, y ≠ x → a.Precedes y x := by
  rw [isFinal_iff_val]
  have hx := (a x).isLt
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · have hne : (a y : ℕ) ≠ a x := fun h' ↦ a.injective.ne hy (Fin.ext h')
    have := (a y).isLt
    simp only [Precedes, Fin.lt_def]
    omega
  · by_contra hn
    have := h (a.symm ⟨n - 1, by omega⟩) fun h0 ↦ hn (by rw [← h0]; simp; omega)
    simp only [Precedes, Fin.lt_def, Equiv.apply_symm_apply] at this
    omega

theorem isInitial_mirror : a.mirror.IsInitial x ↔ a.IsFinal x := by
  have := (a x).isLt
  simp only [IsInitial, IsFinal, mirror_apply, Fin.val_rev]
  omega

theorem isFinal_mirror : a.mirror.IsFinal x ↔ a.IsInitial x := by
  simpa using (isInitial_mirror (a := a.mirror) (x := x)).symm

theorem isMedial_mirror : a.mirror.IsMedial x ↔ a.IsMedial x := by
  simp only [IsMedial, isInitial_mirror, isFinal_mirror, and_comm]

/-- Of three elements over three ranks, two are adjacent exactly when the third is not
medial. -/
theorem adjacent_iff_not_isMedial {a : Arrangement α 3} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : a.Adjacent x y ↔ ¬ a.IsMedial z := by
  have := a.injective.ne hxy
  have := a.injective.ne hxz
  have := a.injective.ne hyz
  have := (a x).isLt
  have := (a y).isLt
  have := (a z).isLt
  simp only [adjacent_iff_val, IsMedial, IsInitial, IsFinal, ne_eq, Fin.ext_iff] at *
  omega

/-! ### The elements before and after an element -/

section Fintype

variable [Fintype α] (a x)

/-- The elements after `x`. -/
def after : Finset α := {c | a.Precedes x c}

/-- The elements before `x`. -/
def before : Finset α := {c | a.Precedes c x}

variable {a x}

@[simp] theorem mem_after {c : α} : c ∈ a.after x ↔ a.Precedes x c := by simp [after]

@[simp] theorem mem_before {c : α} : c ∈ a.before x ↔ a.Precedes c x := by simp [before]

theorem notMem_after_self : x ∉ a.after x := by simp [Precedes]

theorem before_eq_after_mirror : a.before x = a.mirror.after x := by
  ext c
  simp [precedes_mirror]

end Fintype

/-! ### Arrangements from an order -/

/-- Two arrangements that order their elements alike are equal. -/
theorem ext_of_lt {a b : Arrangement α n} (h : ∀ x y, a x < a y → b x < b y) : a = b := by
  have hm : StrictMono (a.symm.trans b) := fun i j hij ↦ h _ _ (by simpa using hij)
  have := (StrictMono.range_inj_of_wellFoundedLT hm strictMono_id).1
    ((a.symm.trans b).surjective.range_eq.trans Set.range_id.symm)
  exact Equiv.ext fun x ↦ by simpa using (congrFun this (a x)).symm

section OfInjective

variable {β : Type*} [LinearOrder β] [Fintype α] {f : α → β}

/-- The arrangement of the elements in the order of their values under an injection. -/
noncomputable def ofInjective (f : α → β) (hf : Function.Injective f)
    (hn : Fintype.card α = n) : Arrangement α n :=
  let _ : LinearOrder α := LinearOrder.lift' f hf
  (Fintype.orderIsoFinOfCardEq α hn).symm.toEquiv

@[simp] theorem ofInjective_lt_iff (hf : Function.Injective f) (hn : Fintype.card α = n) {x y : α} :
    ofInjective f hf hn x < ofInjective f hf hn y ↔ f x < f y :=
  let _ : LinearOrder α := LinearOrder.lift' f hf
  (Fintype.orderIsoFinOfCardEq α hn).symm.lt_iff_lt

end OfInjective

/-- The arrangement of the elements of `s` in the order in which they stand in `a`. -/
noncomputable def restrict (a : Arrangement α n) (s : Finset α) : Arrangement s s.card :=
  ofInjective (fun x : s ↦ a x) (a.injective.comp Subtype.val_injective) (Fintype.card_coe s)

@[simp] theorem restrict_lt_iff (a : Arrangement α n) (s : Finset α) {x y : s} :
    a.restrict s x < a.restrict s y ↔ a x < a y :=
  ofInjective_lt_iff _ _

/-! ### Lists -/

/-- The elements in their order. -/
def toList (a : Arrangement α n) : List α := (List.finRange n).map a.symm

@[simp] theorem length_toList (a : Arrangement α n) : a.toList.length = n := by simp [toList]

theorem toList_nodup (a : Arrangement α n) : a.toList.Nodup :=
  (List.nodup_finRange n).map a.symm.injective

theorem mem_toList (a : Arrangement α n) (x : α) : x ∈ a.toList := by
  simpa [toList] using ⟨a x, by simp⟩

section ofList

variable [DecidableEq α] {l : List α}

/-- The arrangement of the elements of a duplicate-free list, in the order of the list. -/
def ofList (l : List α) (hl : l.Nodup) : Arrangement {x // x ∈ l} l.length :=
  (hl.getEquiv l).symm

@[simp] theorem coe_ofList_apply (hl : l.Nodup) (x : {x // x ∈ l}) :
    (ofList l hl x : ℕ) = l.idxOf x.1 := rfl

theorem ofList_precedes_iff (hl : l.Nodup) {x y : {x // x ∈ l}} :
    (ofList l hl).Precedes x y ↔ l.idxOf x.1 < l.idxOf y.1 := Iff.rfl

/-- The arrangement read from a list lists the same elements in the same order. -/
theorem map_val_toList_ofList (hl : l.Nodup) : (ofList l hl).toList.map Subtype.val = l := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp [toList, ofList, List.Nodup.getEquiv]

end ofList

end Arrangement

end WordOrder
