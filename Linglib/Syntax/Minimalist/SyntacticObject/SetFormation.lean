/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Sym.Basic
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.ZFC.Ordinal
public import Linglib.Syntax.Minimalist.SyntacticObject.Term

/-!
# Merge as set formation

Merge is often defined as the formation of a set: the Merge of $A$ and $B$ is $\{A, B\}$, and the
syntactic objects are sets built up from the lexical items. Here the syntactic objects are the
elements of the free commutative magma on the items, that is, binary trees with no order on
daughters. An interpretation of each item by a set extends to every syntactic object, with Merge
interpreted by the formation of a pair.

Distinct objects are interpreted by distinct sets exactly when distinct items are and no item is
interpreted by a pair of objects. The Merge of $A$ with itself is then the singleton $\{A\}$. If in
addition no item contains an object, where containment is the transitive closure of membership,
then the objects a set contains are the accessible terms of the object it interprets. Every type of
items has an interpretation with these properties.

The correspondence depends on Merge being binary. A set does not record how often a member is
repeated. An unordered pair is determined by the set of its members, but an unordered triple is not:
$\{a, a, b\}$ and $\{a, b, b\}$ are the same set.

## Main definitions

* `Minimalist.SyntacticObject.toZFSet`: the interpretation of syntactic objects by sets that
  extends an interpretation of the items.

## Main results

* `Minimalist.SyntacticObject.toZFSet_injective_iff`: when distinct objects have distinct sets.
* `Minimalist.SyntacticObject.transGen_mem_iff`: containment among the sets is the order of
  accessible terms.
* `Minimalist.SyntacticObject.exists_toZFSet`: every type of items has an interpretation
  with the properties these two assume.
* `Sym.injective_toFinset_iff`: an unordered `n`-tuple is determined by the set of its members
  exactly when `n ≤ 2`.

## Implementation notes

* The sets are those of `ZFSet`, which has no urelements, so an item is interpreted by a set,
  and the conditions on the interpretation keep that set apart from the objects.
* Collins and Stabler leave the Merge of an object with itself undefined, so that no singleton is
  formed. It is defined here, as in the free commutative magma.

## References

* [marcolli-chomsky-berwick-2025]
* [collins-stabler-2016]
-/

@[expose] public section

universe u

namespace Minimalist

namespace SyntacticObject

open Function Relation

variable {α : Type*} {f : α → ZFSet.{u}} {x y : SyntacticObject α}

/-- Sets with the formation of the set `{x, y}` as product. -/
abbrev setFormation : CommMagma ZFSet.{u} where
  mul x y := {x, y}
  mul_comm x y := ZFSet.ext fun z ↦ by simp only [HMul.hMul, ZFSet.mem_pair, or_comm]

/-- The set of a syntactic object, where `f` gives the sets of the items: the Merge of two objects
is the set whose members are the two. -/
noncomputable def toZFSet (f : α → ZFSet.{u}) : SyntacticObject α → ZFSet.{u} :=
  letI := setFormation; FreeCommMagma.lift f

@[simp] theorem toZFSet_of (a : α) : toZFSet f (FreeCommMagma.of a) = f a := rfl

@[simp] theorem toZFSet_mul (x y : SyntacticObject α) :
    toZFSet f (x * y) = {toZFSet f x, toZFSet f y} :=
  let _ := setFormation; map_mul (FreeCommMagma.lift f) x y

/-- The Merge of an object with itself is a singleton. -/
theorem toZFSet_mul_self (x : SyntacticObject α) : toZFSet f (x * x) = {toZFSet f x} := by
  rw [toZFSet_mul, ZFSet.pair_eq_singleton]

/-- Distinct objects are distinct sets exactly when distinct items are and no item is a pair of
objects. -/
theorem toZFSet_injective_iff :
    Injective (toZFSet f) ↔ Injective f ∧ ∀ a x y, f a ≠ {toZFSet f x, toZFSet f y} := by
  let _ := setFormation.{u}
  refine FreeCommMagma.lift_injective_iff fun p q h ↦ ?_
  induction p, q using Sym2.inductionOn₂ with | _ a b c d
  have h : ({a, b} : ZFSet) = {c, d} := h
  have h' : ({a, b} : Set ZFSet) = {c, d} := by simpa using congrArg SetLike.coe h
  exact Sym2.eq_iff.2 (Set.pair_eq_pair_iff.1 h')

/-! ### Containment -/

theorem transGen_mem_of_lt (h : x < y) : TransGen (· ∈ ·) (toZFSet f x) (toZFSet f y) := by
  induction y using FreeCommMagma.inductionOn with
  | of a => exact absurd h not_lt_of
  | mul l r hl hr =>
    rw [toZFSet_mul]
    rcases lt_mul.1 h with h | h <;> rcases h.eq_or_lt with rfl | h
    · exact .single (by simp)
    · exact (hl h).tail (by simp)
    · exact .single (by simp)
    · exact (hr h).tail (by simp)

/-- Where no item contains an object and distinct items are distinct sets, the set of an object
contains the set of another exactly when the second is an accessible term of the first. -/
theorem transGen_mem_iff (hf : Injective f)
    (h : ∀ a x, ¬ TransGen (· ∈ ·) (toZFSet f x) (f a)) :
    TransGen (· ∈ ·) (toZFSet f x) (toZFSet f y) ↔ x < y := by
  have hinj : Injective (toZFSet f) := toZFSet_injective_iff.2
    ⟨hf, fun a x y e ↦ h a x (.single (by simp [e]))⟩
  refine ⟨fun hxy ↦ ?_, transGen_mem_of_lt⟩
  induction y using FreeCommMagma.inductionOn with
  | of a => exact absurd hxy (h a x)
  | mul l r hl hr =>
    rw [toZFSet_mul] at hxy
    obtain ⟨z, hz, hzy⟩ := TransGen.tail'_iff.1 hxy
    rw [lt_mul]
    refine (ZFSet.mem_pair.1 hzy).imp ?_ ?_ <;> rintro rfl
    · exact (reflTransGen_iff_eq_or_transGen.1 hz).elim (fun e ↦ (hinj e.symm).le) (hl · |>.le)
    · exact (reflTransGen_iff_eq_or_transGen.1 hz).elim (fun e ↦ (hinj e.symm).le) (hr · |>.le)

/-- Any items can be interpreted by distinct sets none of which contains an object. -/
theorem exists_toZFSet (α : Type u) :
    ∃ f : α → ZFSet.{u}, Injective f ∧ ∀ a x, ¬ TransGen (· ∈ ·) (toZFSet f x) (f a) := by
  let o := Ordinal.type (WellOrderingRel (α := α))
  let g : α → Ordinal.{u} := Ordinal.typein WellOrderingRel
  have hg a : g a < o := Ordinal.typein_lt_type _ a
  let f : α → ZFSet.{u} := fun a ↦ {o.toZFSet, (g a).toZFSet}
  have hrank a : (f a).rank = Order.succ o := by
    simp [f, Ordinal.rank_toZFSet, (hg a).le]
  have hle (x : SyntacticObject α) : Order.succ o ≤ (toZFSet f x).rank := by
    induction x using FreeCommMagma.inductionOn with
    | of a => exact (hrank a).ge
    | mul l r hl _ =>
      rw [toZFSet_mul]
      exact hl.trans (ZFSet.rank_lt_of_mem (by simp)).le
  have hlt {s t : ZFSet.{u}} (h : TransGen (· ∈ ·) s t) : s.rank < t.rank := by
    induction h with
    | single h => exact ZFSet.rank_lt_of_mem h
    | tail _ h ih => exact ih.trans (ZFSet.rank_lt_of_mem h)
  refine ⟨f, fun a b h ↦ Ordinal.typein_injective WellOrderingRel ?_,
    fun a x h ↦ ((hlt h).trans_eq (hrank a)).not_ge (hle x)⟩
  have h : (g a).toZFSet ∈ f b := h ▸ by simp [f]
  exact Ordinal.toZFSet_injective <| (ZFSet.mem_pair.1 h).resolve_left fun e ↦
    (hg a).ne (Ordinal.toZFSet_injective e)

end SyntacticObject

end Minimalist

/-! ### Arity -/

/-- An unordered `n`-tuple is determined by the set of its members exactly when `n` is at most
two. -/
theorem Sym.injective_toFinset_iff {α : Type*} [DecidableEq α] [Nontrivial α] {n : ℕ} :
    Function.Injective (fun s : Sym α n ↦ (s : Multiset α).toFinset) ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun hn ⟨s, hs⟩ ⟨t, ht⟩ h ↦ Subtype.ext ?_⟩
  · by_contra! hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have := @h ⟨a ::ₘ a ::ₘ .replicate (k + 1) b, by simp; omega⟩
      ⟨a ::ₘ .replicate (k + 2) b, by simp; omega⟩ (by ext; simp)
    simpa [Multiset.count_replicate, hab, hab.symm] using congrArg (Multiset.count a ·.1) this
  · change s.toFinset = t.toFinset at h
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact (Multiset.card_eq_zero.1 hs).trans (Multiset.card_eq_zero.1 ht).symm
    · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hs
      obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 ht
      simpa using h
    · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hs
      obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.1 ht
      have h' := congrArg ((↑) : Finset α → Set α) h
      simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
        Finset.coe_insert, Finset.coe_singleton, Set.pair_eq_pair_iff] at h'
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Multiset.pair_comm _ _]
