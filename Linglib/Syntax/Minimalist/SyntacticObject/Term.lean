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

## Main results

* `Minimalist.SyntacticObject.lt_mul`: the accessible terms of a Merge are the terms of its
  daughters.
* `Minimalist.SyntacticObject.covBy_mul_left`: a daughter is covered by the Merge exactly when it
  is not an accessible term of its sister.
* `Minimalist.SyntacticObject.card_terms_add_one`: an object with `n` leaves has `2 n - 1` terms.
* `Minimalist.SyntacticObject.nodup_terms_iff`: no term is at two vertices exactly when no leaf is.
* `Minimalist.SyntacticObject.count_terms_mul_left`: merging an object with another adds one
  occurrence of it.

## Implementation notes

Syntactic objects are values and not occurrences, and a term at two vertices is one object of
multiplicity two in `terms`. Relations between vertices, such as c-command, are stated on the
positions of `PlanarSyntacticObject/Position.lean`.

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

theorem mem_leaves_iff {a : α} : a ∈ x.leaves ↔ (leaf a : SyntacticObject α) ≤ x := by
  induction x using FreeCommMagma.inductionOn with
  | of b => simp [FreeCommMagma.of_injective.eq_iff]
  | mul l r hl hr => simp [hl, hr, le_mul_iff, FreeCommMagma.of_ne_mul]

theorem exists_mem_leaves (x : SyntacticObject α) : ∃ a, a ∈ x.leaves :=
  Multiset.card_pos_iff_exists_mem.1 x.card_leaves_pos

theorem not_disjoint_leaves (hy : x ≤ y) (hz : x ≤ z) : ¬ Disjoint y.leaves z.leaves := fun h ↦
  let ⟨_, ha⟩ := x.exists_mem_leaves
  Multiset.disjoint_left.1 h (Multiset.mem_of_le (leaves_mono hy) ha)
    (Multiset.mem_of_le (leaves_mono hz) ha)

/-! ### Occurrences -/

private theorem map_leaf_leaves_le_terms (x : SyntacticObject α) : x.leaves.map leaf ≤ x.terms := by
  induction x using FreeCommMagma.inductionOn with
  | of a => simp
  | mul l r hl hr =>
    rw [leaves_mul, terms_mul, Multiset.map_add]
    exact (add_le_add hl hr).trans (Multiset.le_cons_self _ _)

/-- No term of an object is at two vertices exactly when no leaf is. -/
theorem nodup_terms_iff : x.terms.Nodup ↔ x.leaves.Nodup := by
  refine ⟨fun h ↦ (Multiset.nodup_of_le x.map_leaf_leaves_le_terms h).of_map _, fun h ↦ ?_⟩
  induction x using FreeCommMagma.inductionOn with
  | of a => simp
  | mul l r hl hr =>
    rw [leaves_mul, Multiset.nodup_add] at h
    rw [terms_mul, Multiset.nodup_cons, Multiset.nodup_add, Multiset.mem_add]
    exact ⟨fun h' ↦ h'.elim (left_lt_mul l r).not_ge (right_lt_mul l r).not_ge, hl h.1, hr h.2.1,
      Multiset.disjoint_left.2 fun hz hz' ↦ not_disjoint_leaves hz hz' h.2.2⟩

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
