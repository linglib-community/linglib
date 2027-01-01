/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Star.Free
public import Mathlib.Data.Option.NAry
public import Linglib.Syntax.Minimalist.Head
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Basic

/-!
# The word order a projection relation gives

A projection relation `P` says which of two merged objects projects, and putting the daughter that
projects on the left at every Merge gives a syntactic object a planar form. Marcolli, Chomsky, and
Berwick call this the harmonic head-initial order. The head of the object is then its first word.
Its mirror image, with the daughter that projects on the right, is the harmonic head-final order,
whose string is the reverse and whose last word is the head. An object has such an order exactly
when one of the two daughters of every Merge in it projects.

Every planar form of an object in which no item is repeated is the harmonic head-initial order of
some projection relation, the one under which every left daughter projects over its sister.

## Main definitions

* `Minimalist.linearize`: the harmonic head-initial planar form of an object.
* `Minimalist.PlanarSyntacticObject.mirror`: the planar object with the daughters of every Merge
  exchanged.
* `Minimalist.PlanarSyntacticObject.IsLeftSister`: one object is the left sister of another
  somewhere in a planar object.

## Main results

* `Minimalist.toSyntacticObject_of_mem_linearize`: the linearization is a planar form of the object.
* `Minimalist.isSome_linearize_iff`: an object has a linearization exactly when a daughter of every
  Merge in it projects.
* `Minimalist.headLeaf_eq_head_yield`, `Minimalist.headLeaf_eq_getLast?_yield_mirror`: the
  head is the first word in the head-initial order and the last in the head-final order.
* `Minimalist.exists_mem_linearize_iff`: when no item is repeated, the linearizations of an object
  under all projection relations are its planar forms.

## Implementation notes

* The linearization is partial. An object can have a head and no linearization, since the head
  depends only on the Merges above it and the order on all of them.
* The daughter that projects precedes at every Merge, so a specifier follows its head as a
  complement does.
* Marcolli, Chomsky, and Berwick identify the head functions on one tree with its planar
  embeddings. A projection relation is on objects, so it orders two merged objects in the same way
  wherever they are merged, and the identification here assumes that no item is repeated.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open SyntacticObject

variable {α : Type*}

/-! ### The mirror image -/

namespace PlanarSyntacticObject

/-- The planar object with the daughters of every Merge exchanged. -/
def mirror : PlanarSyntacticObject α → PlanarSyntacticObject α
  | .of a => .of a
  | .mul l r => mirror r * mirror l

@[simp] theorem mirror_of (a : α) : mirror (FreeMagma.of a) = FreeMagma.of a := rfl

@[simp] theorem mirror_mul (l r : PlanarSyntacticObject α) :
    mirror (l * r) = mirror r * mirror l := rfl

@[simp] theorem mirror_mirror (p : PlanarSyntacticObject α) : p.mirror.mirror = p := by
  induction p using FreeMagma.recOnMul <;> simp [*]

/-- The mirror image as an isomorphism with the opposite magma. -/
def mirrorEquiv : PlanarSyntacticObject α ≃* (PlanarSyntacticObject α)ᵐᵒᵖ where
  toFun p := .op p.mirror
  invFun p := p.unop.mirror
  left_inv := mirror_mirror
  right_inv p := congrArg MulOpposite.op (mirror_mirror p.unop)
  map_mul' _ _ := rfl

@[simp] theorem mirrorEquiv_apply (p : PlanarSyntacticObject α) :
    mirrorEquiv p = .op p.mirror := rfl

@[simp] theorem toSyntacticObject_mirror (p : PlanarSyntacticObject α) :
    p.mirror.toSyntacticObject = p.toSyntacticObject := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 l r hl hr => simp [hl, hr, mul_comm]

/-- The string of the mirror image is the reversed string. -/
theorem toFreeMonoid_yield_mirror (p : PlanarSyntacticObject α) :
    (yield p.mirror).toFreeMonoid = star (yield p).toFreeMonoid := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 l r hl hr => simp only [mirror_mul, map_mul, star_mul, hl, hr]

end PlanarSyntacticObject

open PlanarSyntacticObject

/-! ### The linearization -/

variable (P : SyntacticObject α → SyntacticObject α → Prop) [DecidableRel P] [Std.Asymm P]

/-- The harmonic head-initial planar form of an object, where `P x y` says that `x` projects over
`y`: at every Merge the daughter that projects is on the left, and there is no such form where
neither daughter of some Merge projects. -/
def linearize : SyntacticObject α → Option (PlanarSyntacticObject α) :=
  FreeCommMagma.elim (fun a ↦ some (.of a))
    (fun l r a b ↦
      if P l r then Option.map₂ (· * ·) a b else if P r l then Option.map₂ (· * ·) b a else none)
    fun l r a b ↦ by
      by_cases h : P l r
      · simp [h, Std.Asymm.asymm _ _ h]
      · simp [h]

@[simp] theorem linearize_of (a : α) :
    linearize P (FreeCommMagma.of a) = some (FreeMagma.of a) := rfl

theorem linearize_mul (l r : SyntacticObject α) :
    linearize P (l * r) =
      if P l r then Option.map₂ (· * ·) (linearize P l) (linearize P r)
      else if P r l then Option.map₂ (· * ·) (linearize P r) (linearize P l) else none :=
  FreeCommMagma.elim_mul _ _ _ l r

variable {P} {x : SyntacticObject α} {p : PlanarSyntacticObject α}

theorem mem_linearize_mul {l r : SyntacticObject α} :
    p ∈ linearize P (l * r) ↔
      P l r ∧ (∃ a ∈ linearize P l, ∃ b ∈ linearize P r, a * b = p) ∨
        P r l ∧ ∃ b ∈ linearize P r, ∃ a ∈ linearize P l, b * a = p := by
  rw [linearize_mul]
  by_cases h : P l r
  · simp [h, Std.Asymm.asymm _ _ h, Option.map₂_eq_some_iff]
  · by_cases h' : P r l <;> simp [h, h', Option.map₂_eq_some_iff]

/-- The linearization of an object is a planar form of it. -/
theorem toSyntacticObject_of_mem_linearize (hp : p ∈ linearize P x) : p.toSyntacticObject = x := by
  induction x using FreeCommMagma.inductionOn generalizing p with
  | of a => obtain rfl := Option.some.inj hp; rfl
  | mul l r hl hr =>
    rcases mem_linearize_mul.1 hp with ⟨-, a, ha, b, hb, rfl⟩ | ⟨-, b, hb, a, ha, rfl⟩
    · rw [toSyntacticObject_mul, hl ha, hr hb]
    · rw [toSyntacticObject_mul, hl ha, hr hb, mul_comm]

/-- An object has a linearization exactly when a daughter of every Merge in it projects. -/
theorem isSome_linearize_iff :
    (linearize P x).isSome ↔ ∀ l r, l * r ≤ x → P l r ∨ P r l := by
  induction x using FreeCommMagma.inductionOn with
  | of a => simpa using fun l r h ↦ (FreeCommMagma.of_ne_mul a l r h.symm).elim
  | mul l r hl hr =>
    have key : (linearize P (l * r)).isSome ↔
        (P l r ∨ P r l) ∧ (linearize P l).isSome ∧ (linearize P r).isSome := by
      simp only [Option.isSome_iff_exists, ← Option.mem_def, mem_linearize_mul]
      grind
    rw [key, hl, hr]
    refine ⟨fun ⟨h, h₁, h₂⟩ a b hab ↦ ?_, fun h ↦ ⟨h l r le_rfl, fun a b hab ↦ h a b
      (hab.trans (left_lt_mul l r).le), fun a b hab ↦ h a b (hab.trans (right_lt_mul l r).le)⟩⟩
    rcases le_mul_iff.1 hab with e | e | e
    · rcases FreeCommMagma.mul_eq_mul_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.symm]
    · exact h₁ a b e
    · exact h₂ a b e

/-- The head of an object is the first word of its harmonic head-initial order. -/
theorem headLeaf_eq_head_yield (hp : p ∈ linearize P x) :
    headLeaf P x = some (yield p).head := by
  induction x using FreeCommMagma.inductionOn generalizing p with
  | of a => obtain rfl := Option.some.inj hp; rfl
  | mul l r hl hr =>
    rw [headLeaf_mul]
    rcases mem_linearize_mul.1 hp with ⟨h, a, ha, b, -, rfl⟩ | ⟨h, b, hb, a, -, rfl⟩
    · rw [ite_eq_left h, hl ha, map_mul, FreeSemigroup.head_mul]
    · rw [ite_eq_right (Std.Asymm.asymm _ _ h), ite_eq_left h, hr hb, map_mul,
        FreeSemigroup.head_mul]

/-- The head of an object is the last word of its harmonic head-final order. -/
theorem headLeaf_eq_getLast?_yield_mirror (hp : p ∈ linearize P x) :
    headLeaf P x = (yield p.mirror).toFreeMonoid.toList.getLast? := by
  rw [toFreeMonoid_yield_mirror, headLeaf_eq_head_yield hp]
  obtain ⟨a, as⟩ := yield p
  rw [FreeSemigroup.toFreeMonoid_mk_eq_cons]
  exact (List.getLast?_reverse (l := a :: as)).symm

/-! ### Every planar form is a linearization -/

namespace PlanarSyntacticObject

/-- `IsLeftSister p x y` says that `p` has a Merge with `x` as its left daughter and `y` as its
right daughter. -/
inductive IsLeftSister : PlanarSyntacticObject α → SyntacticObject α → SyntacticObject α → Prop
  /-- The daughters of the object itself. -/
  | mul (l r : PlanarSyntacticObject α) :
    IsLeftSister (l * r) l.toSyntacticObject r.toSyntacticObject
  /-- Sisters in the left daughter. -/
  | left {l : PlanarSyntacticObject α} {x y : SyntacticObject α} (r : PlanarSyntacticObject α)
    (h : IsLeftSister l x y) : IsLeftSister (l * r) x y
  /-- Sisters in the right daughter. -/
  | right {r : PlanarSyntacticObject α} {x y : SyntacticObject α} (l : PlanarSyntacticObject α)
    (h : IsLeftSister r x y) : IsLeftSister (l * r) x y

namespace IsLeftSister

variable {y : SyntacticObject α}

theorem mul_le (h : IsLeftSister p x y) : x * y ≤ p.toSyntacticObject := by
  induction h with
  | mul l r => exact (toSyntacticObject_mul l r).ge
  | left r _ ih => exact toSyntacticObject_mul _ r ▸ ih.trans (left_lt_mul _ _).le
  | right l _ ih => exact toSyntacticObject_mul l _ ▸ ih.trans (right_lt_mul _ _).le

private theorem not_le_of_nodup {l r : SyntacticObject α} (h : (l * r).leaves.Nodup)
    (hl : x ≤ l) : ¬ x ≤ r := fun hr ↦ by
  rw [leaves_mul, Multiset.nodup_add] at h
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (card_leaves_pos x)
  exact Multiset.disjoint_left.1 h.2.2 (Multiset.mem_of_le (leaves_mono hl) ha)
    (Multiset.mem_of_le (leaves_mono hr) ha)

/-- When no item is repeated, two objects are sisters in one order only. -/
theorem asymm (hp : p.toSyntacticObject.leaves.Nodup) (h : IsLeftSister p x y) :
    ¬ IsLeftSister p y x := by
  induction h with
  | mul l r =>
    rw [toSyntacticObject_mul] at hp
    intro h
    generalize hx : l.toSyntacticObject = x at h hp
    generalize hy : r.toSyntacticObject = y at h hp
    cases h with
    | mul => exact not_le_of_nodup hp hx.le le_rfl
    | left _ h => exact ((right_lt_mul y x).trans_le h.mul_le).ne hx.symm
    | right _ h => exact ((left_lt_mul y x).trans_le h.mul_le).ne hy.symm
  | left r h ih =>
    rw [toSyntacticObject_mul] at hp
    intro h'
    cases h' with
    | mul => exact ((right_lt_mul _ _).trans_le h.mul_le).false
    | left _ h' => exact ih (Multiset.nodup_add.1 (leaves_mul _ _ ▸ hp)).1 h'
    | right _ h' => exact not_le_of_nodup hp h.mul_le ((mul_comm _ _).trans_le h'.mul_le)
  | right l h ih =>
    rw [toSyntacticObject_mul] at hp
    intro h'
    cases h' with
    | mul => exact ((left_lt_mul _ _).trans_le h.mul_le).false
    | left _ h' => exact not_le_of_nodup hp h'.mul_le ((mul_comm _ _).trans_le h.mul_le)
    | right _ h' => exact ih (Multiset.nodup_add.1 (leaves_mul _ _ ▸ hp)).2.1 h'

end IsLeftSister

end PlanarSyntacticObject

/-- A planar object is the linearization of its syntactic object when every left daughter in it
projects over its sister. -/
theorem mem_linearize_of_isLeftSister (h : ∀ x y, IsLeftSister p x y → P x y) :
    p ∈ linearize P p.toSyntacticObject := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 l r hl hr =>
    exact mem_linearize_mul.2 <| .inl ⟨h _ _ (.mul l r), l, hl fun x y h' ↦ h x y (.left r h'), r,
      hr fun x y h' ↦ h x y (.right l h'), rfl⟩

/-- When no item of an object is repeated, its linearizations under all projection relations are its
planar forms. -/
theorem exists_mem_linearize_iff (hx : x.leaves.Nodup) :
    (∃ (P : SyntacticObject α → SyntacticObject α → Prop) (_ : DecidableRel P) (_ : Std.Asymm P),
      p ∈ linearize P x) ↔ p.toSyntacticObject = x := by
  refine ⟨fun ⟨_, _, _, h⟩ ↦ toSyntacticObject_of_mem_linearize h, ?_⟩
  rintro rfl
  have : Std.Asymm (IsLeftSister p) := ⟨fun _ _ h ↦ h.asymm hx⟩
  exact ⟨IsLeftSister p, Classical.decRel _, this,
    @mem_linearize_of_isLeftSister _ _ (Classical.decRel _) _ _ fun _ _ h ↦ h⟩

end Minimalist
