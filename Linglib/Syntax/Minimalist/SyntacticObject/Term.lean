/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Order.Cover
public import Linglib.Syntax.Minimalist.SyntacticObject.Basic

/-!
# Terms of syntactic objects

The terms of a syntactic object are the object itself and the terms of its daughters, one for each
vertex of its tree. Syntactic objects are ordered by `x ≤ y` when `x` is a term of `y`, so that
`x < y` says that `x` is an accessible term of `y`, one other than `y` itself. The order is
well-founded, since an accessible term has fewer leaves.

The terms of a Merge below it are the terms of its two daughters. A daughter is therefore covered
by the Merge, with no term strictly between, unless it is also an accessible term of its sister,
as a daughter that has moved out of its sister is.

## Main definitions

* `Minimalist.SyntacticObject.terms`: the terms of an object, with multiplicity.
* `Minimalist.SyntacticObject.leaves`: the leaves of an object, with multiplicity.
* `Minimalist.SyntacticObject.leavesHom`: the leaves as a homomorphism of magmas.
* `Minimalist.SyntacticObject.mapOrderEmbedding`: relabelling of leaves as an order embedding.
* `Minimalist.SyntacticObject.IsRemnant`: what is left of an object when a term is removed.

## Main results

* `Minimalist.SyntacticObject.lt_mul`: the accessible terms of a Merge are the terms of its
  daughters.
* `Minimalist.SyntacticObject.covBy_mul_left`: a daughter is covered by the Merge exactly when it
  is not an accessible term of its sister.
* `Minimalist.SyntacticObject.card_terms_add_one`: an object with `n` leaves has `2 n - 1` terms.
* `Minimalist.SyntacticObject.count_terms_mul_left`: merging an object with another adds one
  occurrence of it.
* `Minimalist.SyntacticObject.exists_isRemnant_iff`: the accessible terms are those that can be
  removed.

## Implementation notes

Syntactic objects are values and not occurrences, and a term at two vertices is one object of
multiplicity two in `terms`. Relations between vertices, such as c-command, are stated on the
positions of `PlanarSyntacticObject/Position.lean`. An object that occurs twice can leave two
remnants, so the remnant is a relation and not a function.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

namespace SyntacticObject

variable {α β : Type*} {x y z l r : SyntacticObject α}

/-! ### Terms and leaves -/

/-- The terms of an object, one per vertex of its tree: the object itself and the terms of its
daughters. -/
def terms : SyntacticObject α → Multiset (SyntacticObject α) :=
  FreeCommMagma.elim (fun x ↦ {FreeCommMagma.of x}) (fun l r a b ↦ (l * r) ::ₘ (a + b))
    fun l r a b ↦ by rw [mul_comm, add_comm]

@[simp] theorem terms_of (a : α) :
    terms (FreeCommMagma.of a : SyntacticObject α) = {FreeCommMagma.of a} := rfl

@[simp] theorem terms_mul (l r : SyntacticObject α) :
    (l * r).terms = (l * r) ::ₘ (l.terms + r.terms) :=
  FreeCommMagma.elim_mul _ _ _ l r

/-- The leaves of an object, with multiplicity. -/
def leaves : SyntacticObject α → Multiset α :=
  FreeCommMagma.elim (fun a ↦ {a}) (fun _ _ a b ↦ a + b) fun _ _ a b ↦ add_comm a b

@[simp] theorem leaves_of (a : α) : leaves (FreeCommMagma.of a : SyntacticObject α) = {a} := rfl

@[simp] theorem leaves_mul (l r : SyntacticObject α) : (l * r).leaves = l.leaves + r.leaves :=
  FreeCommMagma.elim_mul _ _ _ l r

/-- The leaves as a homomorphism of magmas, from Merge to the sum of multisets. -/
def leavesHom : SyntacticObject α →ₙ* Multiplicative (Multiset α) where
  toFun x := .ofAdd x.leaves
  map_mul' := leaves_mul

@[simp] theorem leavesHom_apply (x : SyntacticObject α) : leavesHom x = .ofAdd x.leaves := rfl

theorem card_leaves_pos (x : SyntacticObject α) : 0 < x.leaves.card := by
  induction x using FreeCommMagma.inductionOn with
  | of a => simp
  | mul l r ihl _ => rw [leaves_mul, Multiset.card_add]; omega

theorem card_leaves_eq_one_iff : x.leaves.card = 1 ↔ ∃ a, x = FreeCommMagma.of a := by
  refine ⟨fun h ↦ ?_, by rintro ⟨a, rfl⟩; simp⟩
  induction x using FreeCommMagma.inductionOn with
  | of a => exact ⟨a, rfl⟩
  | mul l r _ _ =>
    have := card_leaves_pos l
    have := card_leaves_pos r
    rw [leaves_mul, Multiset.card_add] at h
    omega

/-- A binary tree with `n` leaves has `2 n - 1` vertices. -/
theorem card_terms_add_one (x : SyntacticObject α) :
    x.terms.card + 1 = 2 * x.leaves.card := by
  induction x using FreeCommMagma.inductionOn with
  | of a => simp
  | mul l r ihl ihr =>
    simp only [terms_mul, leaves_mul, Multiset.card_cons, Multiset.card_add]
    omega

theorem self_mem_terms (x : SyntacticObject α) : x ∈ x.terms := by
  induction x using FreeCommMagma.inductionOn <;> simp

theorem terms_le_terms (h : x ∈ y.terms) : x.terms ≤ y.terms := by
  induction y using FreeCommMagma.inductionOn with
  | of a => rw [terms_of, Multiset.mem_singleton] at h; rw [h]
  | mul l r ihl ihr =>
    rw [terms_mul, Multiset.mem_cons, Multiset.mem_add] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · rw [terms_mul]
      exact ((ihl h).trans (Multiset.le_add_right _ _)).trans (Multiset.le_cons_self _ _)
    · rw [terms_mul]
      exact ((ihr h).trans (Multiset.le_add_left _ _)).trans (Multiset.le_cons_self _ _)

/-! ### The order of terms -/

private theorem eq_or_card_leaves_lt (h : x ∈ y.terms) :
    x = y ∨ x.leaves.card < y.leaves.card := by
  have hx := card_terms_add_one x
  induction y using FreeCommMagma.inductionOn with
  | of a => exact .inl (by simpa using h)
  | mul l r _ _ =>
    rw [terms_mul, Multiset.mem_cons, Multiset.mem_add] at h
    refine h.imp_right fun h ↦ ?_
    have := card_leaves_pos l
    have := card_leaves_pos r
    have := card_terms_add_one l
    have := card_terms_add_one r
    rw [leaves_mul, Multiset.card_add]
    rcases h with h | h <;> have := Multiset.card_le_card (terms_le_terms h) <;> omega

/-- `x ≤ y` when `x` is a term of `y`. -/
instance : PartialOrder (SyntacticObject α) where
  le x y := x ∈ y.terms
  le_refl := self_mem_terms
  le_trans _ _ _ hxy hyz := Multiset.mem_of_le (terms_le_terms hyz) hxy
  le_antisymm _ _ hxy hyx := by
    exact (eq_or_card_leaves_lt hxy).resolve_right fun h ↦
      (eq_or_card_leaves_lt hyx).elim (fun e ↦ (e ▸ h).false) h.asymm

@[simp] theorem mem_terms : x ∈ y.terms ↔ x ≤ y := .rfl

instance [DecidableEq α] : DecidableLE (SyntacticObject α) := fun x y ↦
  inferInstanceAs (Decidable (x ∈ y.terms))

instance [DecidableEq α] : DecidableLT (SyntacticObject α) := decidableLTOfDecidableLE

@[simp] theorem le_of_iff {a : α} :
    x ≤ (FreeCommMagma.of a : SyntacticObject α) ↔ x = FreeCommMagma.of a :=
  Multiset.mem_singleton

theorem le_mul_iff : x ≤ l * r ↔ x = l * r ∨ x ≤ l ∨ x ≤ r := by
  rw [← mem_terms, terms_mul, Multiset.mem_cons, Multiset.mem_add, mem_terms, mem_terms]

theorem terms_mono : Monotone (terms : SyntacticObject α → _) := fun _ _ ↦ terms_le_terms

theorem card_leaves_strictMono : StrictMono fun x : SyntacticObject α ↦ x.leaves.card :=
  fun _ _ h ↦ (eq_or_card_leaves_lt h.le).resolve_left h.ne

instance : WellFoundedLT (SyntacticObject α) := card_leaves_strictMono.wellFoundedLT

theorem left_lt_mul (l r : SyntacticObject α) : l < l * r :=
  lt_of_le_of_ne (le_mul_iff.2 (.inr (.inl le_rfl))) fun h ↦ by
    have hcard := congrArg (·.leaves.card) h
    have := card_leaves_pos r
    simp only [leaves_mul, Multiset.card_add] at hcard
    omega

theorem right_lt_mul (l r : SyntacticObject α) : r < l * r := mul_comm l r ▸ left_lt_mul r l

/-- The accessible terms of a Merge are the terms of its daughters. -/
theorem lt_mul : x < l * r ↔ x ≤ l ∨ x ≤ r :=
  ⟨fun h ↦ (le_mul_iff.1 h.le).resolve_left h.ne,
    Or.rec (·.trans_lt (left_lt_mul l r)) (·.trans_lt (right_lt_mul l r))⟩

@[simp] theorem not_lt_of {a : α} : ¬ x < (FreeCommMagma.of a : SyntacticObject α) :=
  fun h ↦ h.ne (le_of_iff.1 h.le)

/-- A daughter is covered by the Merge exactly when it is not an accessible term of its sister. -/
theorem covBy_mul_left : l ⋖ l * r ↔ ¬ l < r := by
  refine ⟨fun h hlr ↦ h.2 hlr (right_lt_mul l r), fun h ↦ ⟨left_lt_mul l r, fun z hz hz' ↦ ?_⟩⟩
  exact (lt_mul.1 hz').elim hz.not_ge fun hr ↦ h (hz.trans_le hr)

theorem leaves_mono : Monotone (leaves : SyntacticObject α → _) := fun x y h ↦ by
  induction y using FreeCommMagma.inductionOn with
  | of a => rw [le_of_iff.1 h]
  | mul l r ihl ihr =>
    rcases le_mul_iff.1 h with rfl | h | h
    · exact le_rfl
    · exact (ihl h).trans (leaves_mul l r ▸ Multiset.le_add_right _ _)
    · exact (ihr h).trans (leaves_mul l r ▸ Multiset.le_add_left _ _)

/-! ### Occurrences -/

/-- An object occurs once among its own terms. -/
theorem count_self_terms [DecidableEq α] (x : SyntacticObject α) : x.terms.count x = 1 := by
  induction x using FreeCommMagma.inductionOn with
  | of a => simp
  | mul l r _ _ =>
    rw [terms_mul, Multiset.count_cons_self, Multiset.count_add,
      Multiset.count_eq_zero.2 (left_lt_mul l r).not_ge,
      Multiset.count_eq_zero.2 (right_lt_mul l r).not_ge]

/-- Merging an object with another adds one occurrence of it. When a term of an object merges with
that object, its earlier occurrences stay in place, and the new one is a copy. -/
theorem count_terms_mul_left [DecidableEq α] (x y : SyntacticObject α) :
    (x * y).terms.count x = y.terms.count x + 1 := by
  rw [terms_mul, Multiset.count_cons_of_ne (left_lt_mul x y).ne, Multiset.count_add,
    count_self_terms, add_comm]

/-! ### Remnants -/

/-- `IsRemnant x T R` says that `R` is what is left of `T` when one occurrence of its accessible
term `x` is removed and the sister of that occurrence takes the place of their mother. -/
inductive IsRemnant (x : SyntacticObject α) : SyntacticObject α → SyntacticObject α → Prop
  /-- Removing a daughter leaves its sister. -/
  | sister (y : SyntacticObject α) : IsRemnant x (x * y) y
  /-- Removing a term of a daughter leaves the other daughter in place. -/
  | mul {T R : SyntacticObject α} (y : SyntacticObject α) (h : IsRemnant x T R) :
    IsRemnant x (T * y) (R * y)

namespace IsRemnant

variable {T R : SyntacticObject α}

theorem lt (h : IsRemnant x T R) : x < T := by
  induction h with
  | sister y => exact left_lt_mul _ _
  | mul y _ ih => exact ih.trans (left_lt_mul _ _)

theorem leaves_eq (h : IsRemnant x T R) : T.leaves = x.leaves + R.leaves := by
  induction h with
  | sister y => exact leaves_mul _ _
  | mul y _ ih => rw [leaves_mul, leaves_mul, ih, add_assoc]

/-- The terms of an object are as many as those of the term removed and of the remnant, and one
more for their mother. -/
theorem card_terms (h : IsRemnant x T R) :
    T.terms.card = x.terms.card + R.terms.card + 1 := by
  have := congrArg Multiset.card h.leaves_eq
  have := card_terms_add_one x
  have := card_terms_add_one T
  have := card_terms_add_one R
  rw [Multiset.card_add] at *
  omega

end IsRemnant

/-- The accessible terms of an object are those whose removal leaves a remnant. -/
theorem exists_isRemnant_iff {T : SyntacticObject α} : (∃ R, IsRemnant x T R) ↔ x < T := by
  refine ⟨fun ⟨_, h⟩ ↦ h.lt, fun h ↦ ?_⟩
  induction T using FreeCommMagma.inductionOn with
  | of a => exact absurd h not_lt_of
  | mul l r hl hr =>
    rcases lt_mul.1 h with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact ⟨_, .sister _⟩
      · exact (hl h).imp' (· * r) fun _ h ↦ .mul r h
    · rw [mul_comm]
      rcases h.eq_or_lt with rfl | h
      · exact ⟨_, .sister _⟩
      · exact (hr h).imp' (· * l) fun _ h ↦ .mul l h

/-! ### Relabelling -/

theorem terms_map (f : α → β) (x : SyntacticObject α) :
    terms (FreeCommMagma.map f x) = x.terms.map (FreeCommMagma.map f) := by
  induction x using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul l r ihl ihr => simp [ihl, ihr]

/-- An injective relabelling of leaves preserves and reflects being a term. -/
theorem map_le_map_iff {f : α → β} (hf : Function.Injective f) :
    (FreeCommMagma.map f x : SyntacticObject β) ≤ FreeCommMagma.map f y ↔ x ≤ y := by
  rw [← mem_terms, terms_map, Multiset.mem_map_of_injective (FreeCommMagma.map_injective hf),
    mem_terms]

/-- Relabelling the leaves along an embedding is an embedding of the order of terms. -/
def mapOrderEmbedding (f : α ↪ β) : SyntacticObject α ↪o SyntacticObject β :=
  .ofMapLEIff (FreeCommMagma.map f) fun _ _ ↦ map_le_map_iff f.injective

@[simp] theorem coe_mapOrderEmbedding (f : α ↪ β) :
    ⇑(mapOrderEmbedding f) = FreeCommMagma.map f := rfl

end SyntacticObject

end Minimalist
