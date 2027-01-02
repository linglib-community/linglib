/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Linglib.Core.Data.RoseTree.Get
public import Linglib.Syntax.Minimalist.SyntacticObject.Term
public import Linglib.Syntax.ConstituentStructure
public import Linglib.Syntax.Tree.Basic

/-!
# Planar syntactic objects

A planar syntactic object is a syntactic object with an order on the daughters of each Merge.
Marcolli, Chomsky, and Berwick define the planar syntactic objects as the free nonassociative
magma on the same leaves, and here `PlanarSyntacticObject α` is the free magma on `α`. Four maps
go out of it. Forgetting the order is a homomorphism onto the syntactic objects, the yield is a
homomorphism to nonempty strings that takes Merge to concatenation, the constituency tree has the
items as its terminals and an unlabelled binary node for each Merge, and the constituent structure,
which interpretation reads, has the items as its words and a plain binary node for each Merge.

Where there is an item, no homomorphism goes back from syntactic objects to planar ones. A
linearization, which chooses a planar form of each syntactic object, can make the string of a Merge
the concatenation of the strings of its daughters only where there is at most one item.

## Main definitions

* `Minimalist.PlanarSyntacticObject`: the planar syntactic objects on some leaves.
* `Minimalist.PlanarSyntacticObject.toSyntacticObject`: forgetting the order.
* `Minimalist.PlanarSyntacticObject.yield`: the items of a planar object, in order.
* `Minimalist.PlanarSyntacticObject.toTree`: the constituency tree of a planar object.
* `Minimalist.PlanarSyntacticObject.subAt?`: the planar object at an address.
* `Minimalist.PlanarSyntacticObject.toConstituentStructure`: the constituent structure that
  interpretation reads.

## Main results

* `Minimalist.PlanarSyntacticObject.isEmpty_mulHom`: no homomorphism of magmas goes from syntactic
  objects to planar ones.
* `Minimalist.PlanarSyntacticObject.coe_toList_yield`: the items of the yield, without their
  order, are the leaves of the syntactic object.
* `Minimalist.PlanarSyntacticObject.exists_yield_mul_iff`: some linearization has strings that
  concatenate under Merge exactly when there is at most one item.

## Implementation notes

* The tree has categories in `Unit` and no traces or binders: a copy of a term is the term again
  at another vertex, and the category of a vertex is given by a head function and not by the
  object.
* There is no map back from trees: a function on the trees of objects is written on the objects,
  by recursion on the free magma.
* A syntactic object has no tree of its own. Its terms and their containment are defined on the
  free commutative magma, and positions belong to a planar object.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open PhraseStructure

/-- The planar syntactic objects on the leaves `α`, the free magma on them. -/
abbrev PlanarSyntacticObject (α : Type*) :=
  FreeMagma α

variable {α : Type*}

namespace PlanarSyntacticObject

/-- A leaf, the object of one item. -/
abbrev leaf (a : α) : PlanarSyntacticObject α := FreeMagma.of a

instance : Coe α (PlanarSyntacticObject α) := ⟨leaf⟩

instance : Singleton (PlanarSyntacticObject α) (PlanarSyntacticObject α) := ⟨id⟩

instance : Insert (PlanarSyntacticObject α) (PlanarSyntacticObject α) := ⟨(· * ·)⟩

@[simp] theorem insert_def (l r : PlanarSyntacticObject α) :
    (insert l r : PlanarSyntacticObject α) = l * r := rfl

/-! ### Forgetting the order -/

/-- Forgetting the order is the quotient map to the syntactic object. -/
@[coe] def toSyntacticObject (p : PlanarSyntacticObject α) : SyntacticObject α :=
  FreeMagma.toFreeCommMagma p

instance : Coe (PlanarSyntacticObject α) (SyntacticObject α) := ⟨toSyntacticObject⟩

@[simp] theorem toSyntacticObject_of (a : α) :
    toSyntacticObject (FreeMagma.of a : PlanarSyntacticObject α) = FreeCommMagma.of a := rfl

@[simp] theorem toSyntacticObject_mul (l r : PlanarSyntacticObject α) :
    toSyntacticObject (l * r) = toSyntacticObject l * toSyntacticObject r :=
  map_mul FreeMagma.toFreeCommMagma l r

theorem toSyntacticObject_surjective :
    Function.Surjective (toSyntacticObject : PlanarSyntacticObject α → SyntacticObject α) :=
  FreeMagma.toFreeCommMagma_surjective

/-- No magma homomorphism maps syntactic objects to planar ones, so no choice of an order of
daughters commutes with Merge. -/
theorem isEmpty_mulHom [Nonempty α] : IsEmpty (SyntacticObject α →ₙ* PlanarSyntacticObject α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨fun φ ↦ ?_⟩
  let x : SyntacticObject α := FreeCommMagma.of a
  have h : φ x * (φ x * φ x) = φ x * φ x * φ x := by
    simpa only [map_mul] using congrArg φ (mul_comm x (x * x))
  injection h with h _
  have hlen : (φ x).length = (φ x).length + (φ x).length := congrArg FreeMagma.length h
  have := (φ x).length_pos
  omega

/-! ### The yield -/

/-- The items of a planar object, left to right: the homomorphism to nonempty strings that takes an
item to itself and Merge to concatenation. -/
abbrev yield : PlanarSyntacticObject α →ₙ* FreeSemigroup α := FreeMagma.toFreeSemigroup

/-- The items of the yield, without their order, are the leaves of the syntactic object. -/
theorem coe_toList_yield (p : PlanarSyntacticObject α) :
    ((yield p).toFreeMonoid.toList : Multiset α) = p.toSyntacticObject.leaves := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 l r hl hr =>
    rw [map_mul, map_mul, FreeMonoid.toList_mul, ← Multiset.coe_add, hl, hr, toSyntacticObject_mul,
      SyntacticObject.leaves_mul]

theorem length_eq_card_leaves (p : PlanarSyntacticObject α) :
    p.length = p.toSyntacticObject.leaves.card := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 l r hl hr =>
    rw [toSyntacticObject_mul, SyntacticObject.leaves_mul, Multiset.card_add, ← hl, ← hr]; rfl

/-- Some linearization has strings that concatenate under Merge exactly when there is at most one
item. -/
theorem exists_yield_mul_iff :
    (∃ σ : SyntacticObject α → PlanarSyntacticObject α,
        Function.LeftInverse toSyntacticObject σ ∧
          ∀ x y, yield (σ (x * y)) = yield (σ x) * yield (σ y)) ↔ Subsingleton α := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨fun a b ↦ ?_⟩
    have hleaf (c : α) : yield (σ (FreeCommMagma.of c)) = FreeSemigroup.of c := by
      have := coe_toList_yield (σ (FreeCommMagma.of c))
      rw [hσ, SyntacticObject.leaves_of, Multiset.coe_eq_singleton] at this
      exact FreeSemigroup.toFreeMonoid_injective (FreeMonoid.ext this)
    have hab := h (.of a) (.of b)
    rw [mul_comm, h, hleaf, hleaf] at hab
    exact (congrArg FreeSemigroup.head hab).symm
  · intro _
    refine ⟨Function.surjInv toSyntacticObject_surjective, Function.surjInv_eq _, fun x y ↦ ?_⟩
    refine FreeSemigroup.ext (Subsingleton.elim _ _)
      (List.ext_getElem ?_ fun _ _ _ ↦ Subsingleton.elim _ _)
    refine Nat.succ_injective (show FreeSemigroup.length _ = FreeSemigroup.length _ from ?_)
    simp [FreeSemigroup.length_mul, length_eq_card_leaves, Function.surjInv_eq]

/-! ### The constituency tree -/

/-- The constituency tree of a planar object: an item is a terminal and a Merge a binary node. -/
def toTree : PlanarSyntacticObject α → Tree Unit α
  | .of a => .word a
  | .mul l r => .bin (toTree l) (toTree r)

@[simp] theorem toTree_of (a : α) : toTree (FreeMagma.of a : PlanarSyntacticObject α) = .word a :=
  rfl

@[simp] theorem toTree_mul (l r : PlanarSyntacticObject α) :
    (l * r).toTree = .bin l.toTree r.toTree := rfl

theorem toTree_injective : Function.Injective (toTree : PlanarSyntacticObject α → _) := by
  intro p
  induction p using FreeMagma.recOnMul with
  | ih1 x =>
    intro q h
    cases q with
    | of y => exact congrArg FreeMagma.of (by simpa [toTree] using h)
    | mul l r => simp [toTree] at h
  | ih2 l r hl hr =>
    intro q h
    cases q with
    | of y => simp [toTree] at h
    | mul l' r' =>
      obtain ⟨h₁, h₂⟩ : toTree l = toTree l' ∧ toTree r = toTree r' := by simpa [toTree] using h
      rw [hl h₁, hr h₂]; rfl

/-- The words of the tree, in order, are the yield. -/
@[simp] theorem yield_toTree (p : PlanarSyntacticObject α) :
    p.toTree.yield = (yield p).toFreeMonoid.toList := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => rfl
  | ih2 l r hl hr => simp [hl, hr]

/-- A vertex of the tree of a planar object has no daughters or two. -/
theorem length_children_toTree (p : PlanarSyntacticObject α) :
    p.toTree.children.length = 0 ∨ p.toTree.children.length = 2 := by
  cases p
  · exact .inl rfl
  · exact .inr rfl

/-- The planar object at an address of a planar object. -/
def subAt? (p : PlanarSyntacticObject α) (q : GornAddress) : Option (PlanarSyntacticObject α) :=
  go p q.toList
where
  /-- The planar object reached by following a list of daughter indices. -/
  go : PlanarSyntacticObject α → List ℕ → Option (PlanarSyntacticObject α)
  | p, [] => some p
  | .mul l _, 0 :: q => go l q
  | .mul _ r, 1 :: q => go r q
  | _, _ => none

/-- The subtree at an address is the tree of the planar object there. -/
theorem getElem?_toTree (p : PlanarSyntacticObject α) (q : GornAddress) :
    p.toTree[q]? = (p.subAt? q).map toTree := by
  obtain ⟨q⟩ := q
  induction p generalizing q with
  | of a => rcases q with _ | ⟨_ | _ | n, q⟩ <;> rfl
  | mul l r ihl ihr =>
    rcases q with _ | ⟨_ | _ | n, q⟩
    · rfl
    · exact (ihl q).trans rfl
    · exact (ihr q).trans rfl
    · rfl

/-! ### The constituent structure -/

/-- The constituent structure of a planar object: an item is a word and a Merge a plain binary
node. -/
def toConstituentStructure {ι : Type} :
    PlanarSyntacticObject α → ConstituentStructure (Interpreter.Node ι) (α ⊕ ι)
  | .of a => .word a
  | .mul l r => .bin (toConstituentStructure l) (toConstituentStructure r)

end PlanarSyntacticObject

end Minimalist
